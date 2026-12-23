import Hopf.Analysis

/-!
# Simultaneous rescaling of time and displacement in a real normed space
-/

namespace Hopf.Ambient.Deformation

/-- A common radius rescales time linearly and a displacement quadratically. -/
theorem dilate_displacement {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {t δ ρ : ℝ} {w : X} (hd : 0 < δ)
    (ht : |t| < δ) (hw : ‖w‖ < δ^2) (ha : 0 ≤ ρ) (hb : ρ ≤ 1) :
    ∃ (h k : ℝ) (b : X), |h| < δ ∧ |k| ≤ 1 ∧ ‖b‖ ≤ 1 ∧ t = h*k ∧
      w = h^2 • b ∧ h^4 * (ρ + ‖b‖^2) ≤ 2 * (‖w‖^2 + t^4 * ρ) := by
  let h := max |t| (Real.sqrt ‖w‖)
  have ht_le : |t| ≤ h := le_max_left _ _
  have hs_le : Real.sqrt ‖w‖ ≤ h := le_max_right _ _
  obtain ⟨hh, hw_le⟩ := Real.sqrt_le_iff.mp hs_le
  have hh_lt : |h| < δ := by
    rw [abs_of_nonneg hh]
    exact max_lt ht ((Real.sqrt_lt' hd).mpr hw)
  rcases eq_or_lt_of_le hh with hzero | hpos
  · have ht0 : t = 0 := abs_eq_zero.mp (le_antisymm (ht_le.trans_eq hzero.symm) (abs_nonneg _))
    have hw0 : w = 0 := norm_le_zero_iff.mp (by simpa [← hzero] using hw_le)
    exact ⟨0, 0, 0, by simpa using hd, by simp, by simp, by simp [ht0], by simp [hw0],
      by simp [ht0, hw0]⟩
  let b := (h ^ 2)⁻¹ • w
  have heq : w = h ^ 2 • b := (smul_inv_smul₀ (pow_ne_zero _ hpos.ne') w).symm
  have hnorm : ‖w‖ = h ^ 2 * ‖b‖ := by
    calc
      ‖w‖ = ‖h ^ 2 • b‖ := congrArg (fun v : X ↦ ‖v‖) heq
      _ = _ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  refine ⟨h, t / h, b, hh_lt, ?_, ?_, (mul_div_cancel₀ _ hpos.ne').symm, heq, ?_⟩
  · rw [abs_div, abs_of_nonneg hh]
    exact (div_le_one hpos).mpr ht_le
  · apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hpos)).mp
    rwa [mul_one, ← hnorm]
  · have he : h ^ 4 * ‖b‖ ^ 2 = ‖w‖ ^ 2 := by rw [hnorm]; ring
    rw [mul_add, he]
    have htρ : 0 ≤ t ^ 4 * ρ := mul_nonneg (by positivity) ha
    rcases le_total (Real.sqrt ‖w‖) |t| with hr | hr
    · have h4 : h ^ 4 = t ^ 4 := by
        rw [show h = |t| from max_eq_left hr, pow_abs, abs_of_nonneg (by positivity)]
      rw [h4]
      linarith only [sq_nonneg ‖w‖, htρ]
    · have h4 : h ^ 4 = ‖w‖ ^ 2 := by
        calc
          h ^ 4 = (h ^ 2) ^ 2 := by ring
          _ = _ := by rw [show h = Real.sqrt ‖w‖ from max_eq_right hr, Real.sq_sqrt (norm_nonneg w)]
      rw [h4]
      linarith only [mul_le_mul_of_nonneg_left hb (sq_nonneg ‖w‖), htρ]

end Hopf.Ambient.Deformation
