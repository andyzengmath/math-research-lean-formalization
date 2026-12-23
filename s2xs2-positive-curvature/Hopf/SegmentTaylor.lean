import Hopf.Analysis

/-! # Mean value formulas along a segment in a real normed space -/

namespace Hopf.Ambient.Deformation

open Set
open scoped ContDiff

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

private theorem segment_hasDerivAt {f : X → ℝ} (u : ℝ) (w : X) (s : ℝ)
    (hs : ContDiffAt ℝ ∞ f ((s*u) • w)) :
    HasDerivAt (fun t ↦ f ((t*u) • w)) (u * fderiv ℝ f ((s*u) • w) w) s := by
  have ht : HasDerivAt (fun t ↦ t*u) u s := by
    simpa using (hasDerivAt_id' s).mul_const u
  have h := (hs.differentiableAt (by simp)).hasFDerivAt
  simpa only [Function.comp_def, map_smul, smul_eq_mul] using
    h.comp_hasDerivAt s (ht.smul_const w)

/-- The first directional derivative at an intermediate point gives the increment of `f`. -/
theorem segment_first {f : X → ℝ} (u : ℝ) (w : X)
    (hs : ∀ s ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ f ((s*u) • w)) :
    ∃ r ∈ Icc (0 : ℝ) 1, f (u • w) = f 0 + u * fderiv ℝ f ((r*u) • w) w := by
  have h (s : ℝ) (hmem : s ∈ Icc (0 : ℝ) 1) := segment_hasDerivAt u w s (hs s hmem)
  obtain ⟨r, hr, he⟩ := exists_hasDerivAt_eq_slope _ _ zero_lt_one
    (fun s hmem ↦ (h s hmem).continuousAt.continuousWithinAt)
    (fun s hmem ↦ h s (Ioo_subset_Icc_self hmem))
  simp only [one_mul, zero_mul, zero_smul, sub_zero, div_one] at he
  exact ⟨r, Ioo_subset_Icc_self hr, by linarith only [he]⟩

/-- If the value and derivative vanish at zero, an intermediate Hessian gives the exact
quadratic term along the segment. -/
theorem segment_second {f : X → ℝ} (u : ℝ) (w : X)
    (hs : ∀ s ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ f ((s*u) • w))
    (hf : f 0 = 0) (hd : fderiv ℝ f 0 = 0) :
    ∃ r ∈ Icc (0 : ℝ) 1,
      f (u • w) = u^2 * (fderiv ℝ (fderiv ℝ f) ((r*u) • w) w w / 2) := by
  have h (s : ℝ) (hmem : s ∈ Icc (0 : ℝ) 1) := segment_hasDerivAt u w s (hs s hmem)
  have hsq (s : ℝ) : HasDerivAt (fun t : ℝ ↦ t^2) (2*s) s := by
    simpa using (hasDerivAt_id' s).fun_pow 2
  obtain ⟨s, hs', he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope _ _ zero_lt_one
    (fun t ht ↦ (h t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ h t (Ioo_subset_Icc_self ht)) _ _
    (fun t _ ↦ (hsq t).continuousAt.continuousWithinAt) (fun t _ ↦ hsq t)
  simp only [one_pow, zero_pow (by decide : 2 ≠ 0), sub_zero, one_mul, zero_mul,
    zero_smul, hf] at he
  have subseg (q : ℝ) (hq : q ∈ Icc (0 : ℝ) 1) : q*s ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg hq.1 hs'.1.le, (mul_le_of_le_one_right hq.1 hs'.2.le).trans hq.2⟩
  have smooth (q : ℝ) (hq : q ∈ Icc (0 : ℝ) 1) :
      ContDiffAt ℝ ∞ (fderiv ℝ f) ((q*(s*u)) • w) := by
    rw [← mul_assoc]
    exact (hs _ (subseg q hq)).fderiv_right (by simp)
  obtain ⟨q, hq, hg⟩ := segment_first (f := fun x ↦ fderiv ℝ f x w) (s*u) w
    (fun q hq ↦ (smooth q hq).clm_apply contDiffAt_const)
  rw [fderiv_clm_apply ((smooth q hq).differentiableAt (by simp)) (differentiableAt_const w)] at hg
  simp [hd, ← mul_assoc] at hg
  refine ⟨q*s, subseg q hq, mul_left_cancel₀ hs'.1.ne' ?_⟩
  linear_combination -he / 2 + u * hg / 2

end Hopf.Ambient.Deformation
