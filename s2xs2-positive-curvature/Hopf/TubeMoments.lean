import Hopf.TubeBasic
import Hopf.TubeCalculus

/-!
# Two integral moments of the Hessian along a segment
-/

noncomputable section
open Set MeasureTheory
open scoped ContDiff

namespace Hopf.Tube

variable {V Y : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : V → ℝ} {w : V}

private theorem hasDerivAt_segment {g : V → Y} {s : ℝ} (hg : ContDiffAt ℝ ∞ g (s • w)) :
    HasDerivAt (fun t : ℝ ↦ g (t • w)) (fderiv ℝ g (s • w) w) s := by
  have hr : HasDerivAt (fun t : ℝ ↦ t • w) w s := by
    simpa using (hasDerivAt_id' s).smul_const w
  exact (hg.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s hr

private theorem hess_continuousOn_segment {S : Set ℝ}
    (hs : ∀ s ∈ S, ContDiffAt ℝ ∞ f (s • w)) :
    ContinuousOn (fun s : ℝ ↦ hess f (s • w)) S := by
  intro s h
  have hg := (hs s h).fderiv_right (m := ∞) (by simp)
  have hr : ContinuousAt (fun t : ℝ ↦ t • w) s := continuousAt_id.smul continuousAt_const
  exact ((hg.continuousAt_fderiv (by simp)).comp (f := fun t : ℝ ↦ t • w) hr).continuousWithinAt

/-- The averaged Hessian maps the displacement to the change in the derivative. -/
theorem gradient_moment (hs : ∀ s ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ f (s • w)) :
    fderiv ℝ f w - fderiv ℝ f 0 = (∫ s in (0 : ℝ)..1, hess f (s • w)) w := by
  rw [← uIcc_of_le zero_le_one] at hs
  have hc := hess_continuousOn_segment hs
  have hd : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ ↦ fderiv ℝ f (t • w))
      (hess f (s • w) w) s :=
    fun s h ↦ hasDerivAt_segment ((hs s h).fderiv_right (m := ∞) (by simp))
  calc
    _ = ∫ s in (0 : ℝ)..1, hess f (s • w) w := by
      simpa only [one_smul, zero_smul] using (intervalIntegral.integral_eq_sub_of_hasDerivAt
        hd (hc.clm_apply (continuousOn_const (c := w))).intervalIntegrable).symm
    _ = _ := (ContinuousLinearMap.intervalIntegral_apply (𝕜 := ℝ)
      (μ := volume) hc.intervalIntegrable w).symm

/-- At a stationary endpoint, the weighted Hessian integral gives the change in value. -/
theorem stationary_moment (hs : ∀ s ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ f (s • w))
    (hz : fderiv ℝ f w = 0) :
    f w = f 0 - (∫ s in (0 : ℝ)..1, s • hess f (s • w)) w w := by
  rw [← uIcc_of_le zero_le_one] at hs
  have hc : ContinuousOn (fun s : ℝ ↦ s • hess f (s • w)) (uIcc 0 1) :=
    continuousOn_id.smul (hess_continuousOn_segment hs)
  have he := hc.clm_apply (continuousOn_const (c := w))
  have hd : ∀ s ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ t * fderiv ℝ f (t • w) w - f (t • w))
        ((s • hess f (s • w)) w w) s := by
    intro s h
    have hg := hasDerivAt_segment ((hs s h).fderiv_right (m := ∞) (by simp))
    have heval := hg.clm_apply (hasDerivAt_const s w)
    simpa [hess, smul_eq_mul] using
      (((hasDerivAt_id' s).fun_mul heval).fun_sub (hasDerivAt_segment (hs s h)))
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (he.clm_apply (continuousOn_const (c := w))).intervalIntegrable
  have hw := ContinuousLinearMap.intervalIntegral_apply (𝕜 := ℝ)
    (μ := volume) hc.intervalIntegrable w
  have hww := ContinuousLinearMap.intervalIntegral_apply (𝕜 := ℝ)
    (μ := volume) he.intervalIntegrable w
  rw [hw, hww, hi]
  simp [hz]

end Hopf.Tube
