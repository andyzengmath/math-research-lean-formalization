module

public import Submersion.Factorization.Compatibility.Polar

/-!
# Second derivative in the two axial directions

This test also detects unbounded acceleration for a prescribed pair of
angular speeds, even when the matrix and its velocity are rapidly small.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Factorization.Compatibility

open Lift

variable {p q : ℕ} {δ x : ℝ} {F : Fin p → Fin q → ℝ → ℝ}
  {n : Fin p → ℝ → ℝ} {m : Fin q → ℝ → ℝ} {h : ℝ → ℝ}

theorem Motion.axial_second (u : Motion δ n) (hx : x ∈ Ioo 0 δ) :
    iteratedDeriv 2 (component n (axis n x)) x = -(speed n x)^2 := by
  have near (i) := (u.smooth i).contDiffAt (isOpen_Ioo.mem_nhds hx)
  have s (i) := (u.smooth i).deriv_of_isOpen isOpen_Ioo (show ∞ + 1 ≤ ∞ by simp)
  have t : HasDerivAt (fun _ : ℝ ↦ (0:ℝ))
      (∑ i, (deriv (n i) x * deriv (n i) x + n i x * deriv (deriv (n i)) x)) x := by
    apply (HasDerivAt.fun_sum (u := Finset.univ)
      fun i _ ↦ (dh (u.smooth i) hx).fun_mul (dh (s i) hx)).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
    exact (unit_deriv u.smooth u.unit ht).symm
  have val := t.unique (hasDerivAt_const x (0 : ℝ))
  rw [Finset.sum_add_distrib] at val
  unfold component
  rw [u.speed_sq hx, iteratedDeriv_fun_sum
    (f := fun i y ↦ axis n x i * n i y)
    (fun i _ ↦ contDiffAt_const.mul ((near i).of_le (by simp)))]
  rw [eq_neg_iff_add_eq_zero, add_comm]
  have mul (i : Fin p) := iteratedDeriv_const_mul (axis n x i)
    ((near i).of_le (by simp : (↑(2:ℕ) : WithTop ℕ∞) ≤ ∞))
  simp only [mul, show (2 : ℕ) = 1+1 by rfl, iteratedDeriv_succ, iteratedDeriv_zero]
  simpa only [axis, Nat.reduceAdd, ← sq] using val

theorem Form.acceleration (d : Form F δ h n m) (hx : x ∈ Ioo 0 δ) :
    iteratedDeriv 2 (test F (axis n x) (axis m x)) x =
      iteratedDeriv 2 h x - h x * (speed n x ^ 2 + speed m x ^ 2) := by
  have a := d.left.axis_jet hx
  have b := d.right.axis_jet hx
  have e : test F (axis n x) (axis m x) =ᶠ[𝓝 x]
      fun t ↦ h t * component n (axis n x) t * component m (axis m x) t :=
    (isOpen_Ioo.eventually_mem hx).mono fun _ ht ↦ test_value (d.split _ ht) _ _
  rw [e.iteratedDeriv_eq, second (d.radial.contDiffAt (isOpen_Ioo.mem_nhds hx))
      (d.left.regular hx _) (d.right.regular hx _), a.1, a.2, b.1, b.2,
    d.left.axial_second hx, d.right.axial_second hx]
  ring

end Submersion.Factorization.Compatibility
