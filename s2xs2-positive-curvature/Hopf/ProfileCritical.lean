import Hopf.FixedHessian
import Hopf.DisplacementMirror
import Hopf.InteriorCurvature
import Hopf.ProfileData

/-!
# Criticality of the first deformation at the equator
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Reduction

open Cheeger Deformation

theorem anchor_height {z : Anchor} (hz : z ∈ anchors) (he : tiltSq z = 0) :
    heightSq (origin z) = 0 := by
  obtain ⟨hu, hv⟩ := center_aligned hz
  exact (heightSq_zero _).mpr
    ⟨aligned_of_zero_tilt hz.2.1 he hz.2.2, aligned_of_zero_tilt hz.2.1 he hu,
      aligned_of_zero_tilt hz.2.1 he hv⟩

theorem full_critical {t : ℝ} (ha : Admissible t 0) {x : Frame ℝ}
    (hx : heightSq (columns x) = 0) :
    sec t 0 x = 0 ∧ fderiv ℝ (sectionGerm t x) 0 = 0 := by
  refine ⟨equatorial_zero ha hx, ?_⟩
  have tor : OnTorus x :=
    ⟨eC, by norm_num [eC, dot], (heightSq_zero _).mp hx⟩
  have bg : ContDiffAt ℝ ∞ (frameBackground (columns x)) 0 :=
    smooth_frameBackground contDiffAt_const contDiffAt_id x.hp (center_usable x)
  have resp : ContDiffAt ℝ ∞ (frameResponse t (columns x)) 0 :=
    smooth_frameResponse contDiffAt_const contDiffAt_const contDiffAt_id ha x.hp
      (center_usable x)
  have db := (bg.differentiableAt (by simp)).hasFDerivAt
  have dr := (resp.differentiableAt (by simp)).hasFDerivAt
  rw [(background_minimum tor).2] at db
  change HasFDerivAt _ (responseDiff t (columns x) 0) _ at dr
  rw [responseDiff_fixed (fixed_columns.mpr hx) ha] at dr
  have d := ((db.add (dr.const_mul (t ^ 2))).const_mul (1 / 18 : ℝ))
  simp only [smul_zero, add_zero] at d
  apply HasFDerivAt.fderiv (d.congr_of_eventuallyEq ?_)
  have c : ContinuousAt (fun w : Columns ↦ (columns x, w)) 0 :=
    continuousAt_const.prodMk continuousAt_id
  filter_upwards [c.eventually (usable_near x)] with w hw
  obtain ⟨y, hy⟩ := displace_frame (q := columns x) x.hp hw
  change sectionGerm t x w = 1 / 18 *
    (frameBackground (columns x) w + t ^ 2 * frameResponse t (columns x) w)
  rw [germ_value hy t, ← displace_time hy ha]
  ring

end Hopf.Ambient.Reduction
