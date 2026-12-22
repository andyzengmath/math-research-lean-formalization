module

public import Submersion.Factorization.Denominator
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Rapid decay and jets at a point

The coefficient one in `Rapid` is harmless because the exponent is arbitrary.
An estimate with a fixed multiplicative constant at order N+1 implies the
coefficient-one estimate at order N after shrinking the neighborhood.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric Asymptotics
open scoped ContDiff

namespace Submersion.Factorization

variable {V : Type} [NormedAddCommGroup V]

def Rapid (f : ℝ → V) : Prop :=
  ∀ n : ℕ, ∀ᶠ x in 𝓝 (0 : ℝ), ‖f x‖ ≤ ‖x‖ ^ n

theorem rapid_iff {f : ℝ → V} :
    Rapid f ↔ ∀ n : ℕ, f =O[𝓝 (0 : ℝ)] (fun x ↦ x ^ n) := by
  constructor
  · intro h n
    exact IsBigO.of_bound 1 (by simpa [norm_pow] using h n)
  · intro h n
    have ho := (h (n + 1)).trans_isLittleO (isLittleO_pow_pow (Nat.lt_succ_self n))
    simpa [norm_pow] using ho.def zero_lt_one

theorem Rapid.zero {f : ℝ → V} (h : Rapid f) : f 0 = 0 := by
  simpa using (h 1).self_of_nhds

variable [NormedSpace ℝ V]

theorem Rapid.hasDerivAt {f : ℝ → V} (h : Rapid f) : HasDerivAt f 0 0 := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  simpa only [zero_add, h.zero, sub_zero, smul_zero] using
    (rapid_iff.mp h 2).trans_isLittleO (isLittleO_pow_id (by decide : 1 < 2))

theorem smooth_jet {I : Set ℝ} (op : IsOpen I) {f : ℝ → V} (h : ContDiffOn ℝ ∞ f I)
    (j : ℕ) : ContDiffOn ℝ ∞ (iteratedDeriv j f) I := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    rw [iteratedDeriv_succ]
    exact ih.deriv_of_isOpen op (by simp)

/-- A common neighborhood for each derivative and power follows by applying the
mean value inequality on the closed ball of radius `‖x‖`. -/
theorem rapid_jet {I : Set ℝ} (op : IsOpen I) (h0 : 0 ∈ I)
    {f : ℝ → V} (h : ContDiffOn ℝ ∞ f I) (flat : FlatAt f 0) (j : ℕ) :
    Rapid (iteratedDeriv j f) := by
  intro n
  induction n generalizing j with
  | zero =>
    have c := ((smooth_jet op h j).contDiffAt (op.mem_nhds h0)).continuousAt.norm
    exact (c.eventually (gt_mem_nhds (by simp [flat j] : ‖iteratedDeriv j f 0‖ < 1))).mono
      fun _ hx ↦ by simpa using hx.le
  | succ n ih =>
    obtain ⟨ε, he, sub⟩ := nhds_basis_closedBall.mem_iff.mp
      ((ih (j + 1)).and (op.eventually_mem h0))
    filter_upwards [closedBall_mem_nhds (0 : ℝ) he] with x hx
    have le : ‖x‖ ≤ ε := by simpa [mem_closedBall] using hx
    have on (y : ℝ) (hy : y ∈ closedBall (0 : ℝ) ‖x‖) :=
      sub (closedBall_subset_closedBall le hy)
    have bound (y : ℝ) (hy : y ∈ closedBall (0 : ℝ) ‖x‖) :
        ‖deriv (iteratedDeriv j f) y‖ ≤ ‖x‖ ^ n := by
      rw [← iteratedDeriv_succ]
      exact (on y hy).1.trans (pow_le_pow_left₀ (norm_nonneg _) (by
        simpa [mem_closedBall] using hy) n)
    have est := (convex_closedBall (0 : ℝ) ‖x‖).norm_image_sub_le_of_norm_deriv_le
      (fun y hy ↦ ((smooth_jet op h j).contDiffAt (op.mem_nhds (on y hy).2)).differentiableAt
        (by simp)) bound (mem_closedBall_self (norm_nonneg _))
      (show x ∈ closedBall (0 : ℝ) ‖x‖ by simp [mem_closedBall])
    simpa only [flat j, sub_zero, pow_succ] using est

/-- Rapid derivatives on the punctured interval suffice for the claimed finite
regularity of the zero extension. The original domain can be asymmetric. -/
theorem extend_order {I : Set ℝ} (op : IsOpen I) {f : ℝ → V} {m : ℕ}
    (smooth : ContDiffOn ℝ ∞ f (I \ {0}))
    (h : ∀ j ≤ m, Rapid (iteratedDeriv j f)) : ContDiffOn ℝ m f I := by
  have dif : DifferentiableOn ℝ f I := by
    intro x hx
    by_cases z : x = 0
    · subst x
      have hr : Rapid f := by simpa using h 0 (Nat.zero_le _)
      exact hr.hasDerivAt.differentiableAt.differentiableWithinAt
    · have hmem : I \ {0} ∈ 𝓝 x :=
        (op.sdiff isClosed_singleton).mem_nhds ⟨hx, z⟩
      exact ((smooth.contDiffAt hmem).differentiableAt (by simp)).differentiableWithinAt
  induction m generalizing f with
  | zero => simpa using dif.continuousOn
  | succ m ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen op]
    refine ⟨dif, by simp, ?_⟩
    have hd := smooth.deriv_of_isOpen (op.sdiff isClosed_singleton)
      (show ∞ + 1 ≤ ∞ by simp)
    have jets (j) (hj : j ≤ m) : Rapid (iteratedDeriv j (deriv f)) := by
      rw [← iteratedDeriv_succ']
      exact h _ (Nat.succ_le_succ hj)
    apply ih hd jets
    intro x hx
    by_cases z : x = 0
    · subst x
      have hr : Rapid (deriv f) := by simpa using jets 0 (Nat.zero_le _)
      exact hr.hasDerivAt.differentiableAt.differentiableWithinAt
    · exact ((hd.contDiffAt ((op.sdiff isClosed_singleton).mem_nhds ⟨hx, z⟩)).differentiableAt
        (by simp)).differentiableWithinAt

end Submersion.Factorization
