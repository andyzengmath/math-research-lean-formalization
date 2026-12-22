module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Vanishing of all joint Fréchet jets

The parameter condition is imposed at every point over the closed
base set. The proof treats the base and parameter as one normed space.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric
open scoped ContDiff

namespace Submersion.Division

variable {D V E P : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup P] [NormedSpace ℝ P]

def FlatAlong (S : Set D) (f : D → V) : Prop :=
  ∀ x ∈ S, ∀ j : ℕ, iteratedFDeriv ℝ j f x = 0

def over (P : Type) (C : Set E) : Set (E × P) := Prod.fst ⁻¹' C

variable {S : Set D} {C : Set E} {f : D → V} {r : D → ℝ}

theorem FlatAlong.zero (h : FlatAlong S f) {x} (hx : x ∈ S) : f x = 0 := by
  rw [← norm_eq_zero, ← norm_iteratedFDeriv_zero (𝕜 := ℝ), h x hx 0, norm_zero]

theorem FlatAlong.fderiv (h : FlatAlong S f) : FlatAlong S (_root_.fderiv ℝ f) := by
  intro x hx j
  rw [← norm_eq_zero, norm_iteratedFDeriv_fderiv, h x hx, norm_zero]

theorem FlatAlong.smul (h : FlatAlong S r) (sr : ContDiff ℝ ∞ r) (sf : ContDiff ℝ ∞ f) :
    FlatAlong S (fun x ↦ r x • f x) := by
  intro x hx j
  apply norm_le_zero_iff.mp
  have b := norm_iteratedFDeriv_smul_le sr sf x (n := j) (by simp)
  simpa only [h x hx, norm_zero, mul_zero, zero_mul, Finset.sum_const_zero] using b

theorem FlatAlong.comp_fst {g : E → V} (h : FlatAlong C g) (sg : ContDiff ℝ ∞ g) :
    FlatAlong (over P C) (fun x ↦ g x.1) := by
  intro x hx j
  let L := ContinuousLinearMap.fst ℝ E P
  change iteratedFDeriv ℝ j (g ∘ L) x = 0
  rw [L.iteratedFDeriv_comp_right sg x (by simp), h (L x) hx]
  ext
  rfl

theorem flat_of_local {x : D} (eq : f =ᶠ[𝓝 x] (fun _ ↦ 0)) (j : ℕ) :
    iteratedFDeriv ℝ j f x = 0 := by
  rw [(eq.iteratedFDeriv ℝ j).eq_of_nhds]
  by_cases h : j = 0
  · subst j
    rw [← norm_eq_zero, norm_iteratedFDeriv_zero, norm_zero]
  rw [iteratedFDeriv_const_of_ne h]
  rfl

/-- Each order of vanishing is uniform in the closed-set point and in the
parameter, as long as the evaluation point is in a fixed bounded set. -/
theorem compact_decay [FiniteDimensional ℝ D] (sf : ContDiff ℝ ∞ f) (flat : FlatAlong S f)
    (j N : ℕ) (R : ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ x y : D, y ∈ S → ‖x‖ ≤ R → dist x y ≤ 1 →
      ‖iteratedFDeriv ℝ j f x‖ ≤ A * dist x y ^ N := by
  induction N generalizing j R with
  | zero =>
    obtain ⟨B, b⟩ := (isCompact_closedBall (0:D) R).exists_bound_of_continuousOn
      (sf.continuous_iteratedFDeriv (m := j) (by simp)).continuousOn
    refine ⟨max B 0, le_max_right _ _, fun x _ _ hx _ ↦ ?_⟩
    rw [pow_zero, mul_one]
    exact (b x (by rwa [mem_closedBall, dist_zero_right])).trans (le_max_left _ _)
  | succ N ih =>
    obtain ⟨A, p, b⟩ := ih (j+1) (R+2)
    refine ⟨A, p, ?_⟩
    intro x y hy hx d
    have bound (z) (hz : z ∈ closedBall y (dist x y)) :
        ‖fderiv ℝ (iteratedFDeriv ℝ j f) z‖ ≤ A * dist x y ^ N := by
      have le := mem_closedBall.mp hz
      have rz : ‖z‖ ≤ R+2 := by
        rw [← dist_zero_right]
        rw [← dist_zero_right] at hx
        linarith only [dist_triangle z y 0, dist_triangle y x 0, dist_comm x y, hx, d, le]
      rw [norm_fderiv_iteratedFDeriv]
      exact (b z y hy rz (le.trans d)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg le _) p)
    have est := (convex_closedBall y (dist x y)).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ sf.differentiable_iteratedFDeriv (by simp) z) bound
      (mem_closedBall_self dist_nonneg) (show x ∈ closedBall y (dist x y) from mem_closedBall.mpr
        le_rfl)
    simpa only [flat y hy j, sub_zero, ← dist_eq_norm, pow_succ, mul_assoc] using est

end Submersion.Division
