import Hopf.TubeAverage
import Hopf.TubeDifferential

/-!
# Smooth division in the time coordinate
-/

noncomputable section
open Filter Set
open scoped ContDiff Topology

namespace Hopf.Tube

variable {B V : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Average the time derivative along the segment from zero to the time coordinate. -/
def timeStep (f : B × ℝ → V) (q : B × ℝ) : V :=
  radialMean (fun p ↦ verticalD f p 1) (fun _ ↦ 1) q

theorem smooth_timeStep {x : B} {f : B × ℝ → V} (h : SmoothNear f (x, 0)) :
    SmoothNear (timeStep f) (x, 0) := by
  unfold timeStep
  refine smooth_radialMean ?_ contDiff_const
  filter_upwards [h] with q hq
  exact (smooth_verticalD hq).clm_apply contDiffAt_const

variable [CompleteSpace V]

omit [NormedAddCommGroup B] [NormedSpace ℝ B] in
theorem timeStep_zero (f : B × ℝ → V) (x : B) :
    timeStep f (x, 0) = deriv (fun t ↦ f (x, t)) 0 := by
  rw [timeStep, radialMean_zero]
  rfl

theorem timeStep_eq {x : B} {f : B × ℝ → V} (h : SmoothNear f (x, 0)) :
    ∀ᶠ q in 𝓝 (x, (0 : ℝ)), f q = f (q.1, 0) + q.2 • timeStep f q := by
  filter_upwards [eventually_contDiffAt_radial h] with q hq
  have hd : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t ↦ f (q.1, t * q.2))
      (q.2 • verticalD f (q.1, s * q.2) 1) s := by
    intro s hs
    rw [uIcc_of_le zero_le_one] at hs
    have hf := ((fiber_smooth (hq s hs)).differentiableAt (by simp)).hasDerivAt
    have ht : HasDerivAt (fun t : ℝ ↦ t * q.2) q.2 s := by
      simpa using (hasDerivAt_id s).mul_const q.2
    exact hf.scomp s ht
  have hc : ContinuousOn (fun s : ℝ ↦ q.2 • verticalD f (q.1, s * q.2) 1) (Icc 0 1) := by
    intro s hs
    have hv : ContDiffAt ℝ ∞ (fun p ↦ verticalD f p 1) (q.1, s * q.2) :=
      (smooth_verticalD (hq s hs)).clm_apply contDiffAt_const
    have hp : Continuous (fun t : ℝ ↦ (q.1, t * q.2)) := by fun_prop
    have hseg := hv.continuousAt.comp_of_eq (hp.continuousAt (x := s)) rfl
    exact (continuousAt_const.smul hseg).continuousWithinAt
  have he : q.2 • timeStep f q = f q - f (q.1, 0) := by
    simpa [timeStep, radialMean, smul_eq_mul] using
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable_of_Icc zero_le_one)
  rw [he]
  abel

theorem factor_time {x : B} {f : B × ℝ → V} (h : SmoothNear f (x, 0))
    (hz : ∀ᶠ y in 𝓝 x, f (y, 0) = 0) :
    ∃ R : B × ℝ → V, SmoothNear R (x, 0) ∧ f =ᶠ[𝓝 (x, (0 : ℝ))] fun q ↦ q.2 • R q := by
  refine ⟨timeStep f, smooth_timeStep h, ?_⟩
  filter_upwards [timeStep_eq h, continuous_fst.continuousAt.tendsto.eventually hz] with q hq hy
  simpa [hy] using hq

end Hopf.Tube
