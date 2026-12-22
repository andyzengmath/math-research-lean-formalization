module

public import Submersion.Factorization.Compatibility.Tests

/-!
# Axial and transverse scalar components of a moving unit vector

The transverse test is the normalized velocity. Lean's total division
makes it the zero vector at a stationary point.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Factorization.Compatibility

open Lift

variable {p : ℕ} {δ x : ℝ} {n : Fin p → ℝ → ℝ}

structure Motion (δ : ℝ) (n : Fin p → ℝ → ℝ) : Prop where
  smooth : ∀ i, ContDiffOn ℝ ∞ (n i) (Ioo 0 δ)
  unit : ∀ t ∈ Ioo 0 δ, ∑ i, n i t ^ 2 = 1

def speed (n : Fin p → ℝ → ℝ) (x : ℝ) := ‖deriv (vector n) x‖

def axis (n : Fin p → ℝ → ℝ) (x : ℝ) (i : Fin p) := n i x

def tangent (n : Fin p → ℝ → ℝ) (x : ℝ) (i : Fin p) := deriv (n i) x / speed n x

theorem speed_nonneg (n : Fin p → ℝ → ℝ) (x : ℝ) : 0 ≤ speed n x := norm_nonneg _

theorem Motion.speed_sq (u : Motion δ n) (hx : x ∈ Ioo 0 δ) :
    speed n x ^ 2 = ∑ i, deriv (n i) x ^ 2 := by
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin p ↦ ℝ)).symm.toContinuousLinearMap
  have d : HasDerivAt (fun y i ↦ n i y) (fun i ↦ deriv (n i) x) x :=
    hasDerivAt_pi.mpr fun i ↦ dh (u.smooth _) hx
  have e : deriv (vector n) x = vector (fun i ↦ deriv (n i)) x :=
    (L.hasFDerivAt.comp_hasDerivAt x d).deriv
  rw [speed, e, EuclideanSpace.norm_sq_eq]
  simp [vector, Real.norm_eq_abs]

theorem Motion.axis_bound (u : Motion δ n) (hx : x ∈ Ioo 0 δ) :
    ∑ i, axis n x i ^ 2 ≤ 1 := (u.unit x hx).le

theorem Motion.tangent_bound (u : Motion δ n) (hx : x ∈ Ioo 0 δ) :
    ∑ i, tangent n x i ^ 2 ≤ 1 := by
  simp only [tangent, div_pow, ← Finset.sum_div, ← u.speed_sq hx]
  exact div_self_le_one _

theorem Motion.regular (u : Motion δ n) (hx : x ∈ Ioo 0 δ) (a : Fin p → ℝ) :
    ContDiffAt ℝ ∞ (component n a) x :=
  ContDiffAt.sum fun i _ ↦ contDiffAt_const.mul
    ((u.smooth i).contDiffAt (isOpen_Ioo.mem_nhds hx))

theorem Motion.slope (u : Motion δ n) (hx : x ∈ Ioo 0 δ) (a : Fin p → ℝ) :
    deriv (component n a) x = ∑ i, a i * deriv (n i) x :=
  (HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
    (dh (u.smooth i) hx).const_mul (a i)).deriv

theorem Motion.axis_jet (u : Motion δ n) (hx : x ∈ Ioo 0 δ) :
    component n (axis n x) x = 1 ∧ deriv (component n (axis n x)) x = 0 := by
  refine ⟨by simpa [component, axis, sq] using u.unit _ hx, ?_⟩
  rw [u.slope hx]
  exact unit_deriv u.smooth u.unit hx

theorem Motion.tangent_jet (u : Motion δ n) (hx : x ∈ Ioo 0 δ) :
    component n (tangent n x) x = 0 ∧
      deriv (component n (tangent n x)) x = speed n x := by
  rw [u.slope hx]
  unfold component tangent
  simp only [div_mul_eq_mul_div, ← Finset.sum_div]
  constructor
  · simp_rw [mul_comm (deriv _ x)]
    rw [unit_deriv u.smooth u.unit hx, zero_div]
  · simp_rw [← sq]
    rw [← u.speed_sq hx]
    by_cases h : speed n x = 0
    · simp [h]
    rw [sq, mul_div_cancel_right₀ _ h]

end Submersion.Factorization.Compatibility
