module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

/-!
# A one-sided smoothing of the positive part

The cutoff agrees with zero on the nonpositive half-line and with
the identity above the transition interval. Rescaling that interval
preserves a common Lipschitz bound.
-/

open Filter Set
open scoped ContDiff NNReal Topology

noncomputable section

namespace GlobalResolutions.Kernel.Igusa

def cutoff (n : ℕ) (u : ℝ) : ℝ :=
  u * Real.smoothTransition (((n : ℝ) + 1) * u)

theorem contDiff_cutoff (n : ℕ) : ContDiff ℝ ∞ (cutoff n) := by
  unfold cutoff
  fun_prop

theorem cutoff_of_nonpos (n : ℕ) {u : ℝ} (hu : u ≤ 0) : cutoff n u = 0 := by
  rw [cutoff, Real.smoothTransition.zero_of_nonpos
    (mul_nonpos_of_nonneg_of_nonpos (add_nonneg (Nat.cast_nonneg n) zero_le_one) hu), mul_zero]

theorem cutoff_nonneg (n : ℕ) (u : ℝ) : 0 ≤ cutoff n u := by
  rcases le_total u 0 with hu | hu
  · exact (cutoff_of_nonpos n hu).ge
  · exact mul_nonneg hu (Real.smoothTransition.nonneg _)

theorem cutoff_le (n : ℕ) {u : ℝ} (hu : 0 ≤ u) : cutoff n u ≤ u :=
  mul_le_of_le_one_right hu (Real.smoothTransition.le_one _)

theorem cutoff_of_one_le {n : ℕ} {u : ℝ} (hu : 1 ≤ ((n : ℝ) + 1) * u) :
    cutoff n u = u := by
  rw [cutoff, Real.smoothTransition.one_of_one_le hu, mul_one]

private theorem lipschitz_cutoff_zero : ∃ C : ℝ≥0, LipschitzWith C (cutoff 0) := by
  have hc := (contDiff_cutoff 0).continuous_deriv (by simp)
  obtain ⟨v, _, hv⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1)) hc.nnNorm.continuousOn
  refine ⟨max 1 ‖deriv (cutoff 0) v‖₊, lipschitzWith_of_nnNorm_deriv_le
    ((contDiff_cutoff 0).differentiable (by simp)) fun u => ?_⟩
  rcases lt_or_ge u 0 with hu | hu
  · have he : cutoff 0 =ᶠ[𝓝 u] (fun _ => 0) := by
      filter_upwards [gt_mem_nhds hu] with w hw
      exact cutoff_of_nonpos 0 hw.le
    rw [he.deriv_eq, deriv_const, nnNorm_zero]
    exact zero_le
  rcases le_or_gt u 1 with h | h
  · exact (hv ⟨hu, h⟩).trans (le_max_right _ _)
  · have he : cutoff 0 =ᶠ[𝓝 u] id := by
      filter_upwards [lt_mem_nhds h] with w hw
      exact cutoff_of_one_le (by simpa using hw.le)
    rw [he.deriv_eq, deriv_id, nnNorm_one]
    exact le_max_left _ _

/-- One Lipschitz constant works for every width of the transition interval. -/
theorem lipschitz_cutoff : ∃ C : ℝ≥0, ∀ n : ℕ, LipschitzWith C (cutoff n) := by
  obtain ⟨C, hC⟩ := lipschitz_cutoff_zero
  refine ⟨C, fun n => LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  let a : ℝ := n + 1
  have ha : 0 < a := add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one
  have scale (u : ℝ) : cutoff 0 (a • u) = a • cutoff n u := by
    simp [cutoff, a, smul_eq_mul, mul_assoc]
  have h := hC.dist_le_mul (a • x) (a • y)
  rw [scale, scale, dist_smul₀, dist_smul₀, mul_left_comm (C : ℝ)] at h
  exact (mul_le_mul_iff_right₀ (norm_pos_iff.mpr ha.ne')).mp h

end GlobalResolutions.Kernel.Igusa
