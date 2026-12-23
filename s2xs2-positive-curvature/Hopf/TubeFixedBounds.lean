import Hopf.TubeBounds

/-!
# Uniform base derivative estimates on a fixed closed tube
-/

noncomputable section
open Filter Set
open scoped ContDiff Topology

namespace Hopf.Tube

variable {B V : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Joint smoothness on a compact set bounds the sum of the base derivative norms there. -/
theorem exists_bound_sum_base_derivatives {S : Set (B × ℝ)} (hS : IsCompact S)
    {e : B × ℝ → V} (hs : ∀ p ∈ S, ContDiffAt ℝ ∞ e p) (k : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ p ∈ S, (∑ j ∈ Finset.range (k + 1),
      ‖iteratedFDeriv ℝ j (fun y ↦ e (y, p.2)) p.1‖) ≤ D := by
  let M (p : B × ℝ) := ∑ j ∈ Finset.range (k + 1),
    ‖iteratedFDeriv ℝ j (fun y ↦ e (y, p.2)) p.1‖
  have hc : ContinuousOn M S := by
    intro p hp
    apply ContinuousAt.continuousWithinAt
    exact tendsto_finsetSum _ fun j _ ↦
      (contDiffAt_iteratedFDeriv_slice (hs p hp) j).continuousAt.norm
  obtain ⟨D, hD⟩ := hS.bddAbove_image hc
  exact ⟨max D 1, zero_lt_one.trans_le (le_max_right _ _), fun p hp ↦
    (hD (mem_image_of_mem M hp)).trans (le_max_left _ _)⟩

/-- Smoothness up to the open radius `r` extends the compact base derivative estimate
to the fixed closed radius `r / 2` for every derivative order. -/
theorem fixed_base_bounds {K : Set B} (hk : IsCompact K) {e : B × ℝ → V}
    (n : ℕ) {r : ℝ} (hr : 0 < r)
    (hs : ∀ x ∈ K, ∀ t : ℝ, |t| < r → ContDiffAt ℝ ∞ e (x, t))
    (h : ∀ x ∈ K, ∃ R : B × ℝ → V,
      SmoothNear R (x, 0) ∧ e =ᶠ[𝓝 (x, 0)] fun q ↦ q.2 ^ n • R q) :
    ∀ k : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ x ∈ K, ∀ t : ℝ, |t| ≤ r / 2 → ∀ j ≤ k,
      ‖iteratedFDeriv ℝ j (fun y ↦ e (y, t)) x‖ ≤ C * |t| ^ n := by
  intro k
  obtain ⟨δ, C, hδ, hC, hnear⟩ := exists_uniform_iteratedFDeriv_bound hk n k h
  let I := Icc (-(r / 2)) (r / 2)
  have hsI (p : B × ℝ) (hp : p ∈ K ×ˢ I) : ContDiffAt ℝ ∞ e p :=
    hs p.1 hp.1 p.2 ((abs_le.mpr hp.2).trans_lt (by linarith))
  obtain ⟨D, hD, hsum⟩ := exists_bound_sum_base_derivatives (hk.prod isCompact_Icc) hsI k
  refine ⟨max C (D / δ ^ n), hC.trans_le (le_max_left _ _), ?_⟩
  intro x hx t ht j hj
  by_cases hsmall : |t| < δ
  · exact (hnear x hx t hsmall j hj).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · have hb := hsum (x, t) ⟨hx, abs_le.mp ht⟩
    calc
      ‖iteratedFDeriv ℝ j (fun y ↦ e (y, t)) x‖ ≤ _ :=
        Finset.single_le_sum (f := fun i ↦ ‖iteratedFDeriv ℝ i (fun y ↦ e (y, t)) x‖)
          (fun _ _ ↦ norm_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
      _ ≤ D := hb
      _ = (D / δ ^ n) * δ ^ n := (div_mul_cancel₀ _ (pow_ne_zero _ hδ.ne')).symm
      _ ≤ (D / δ ^ n) * |t| ^ n := by
        gcongr
        exact le_of_not_gt hsmall
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end Hopf.Tube
