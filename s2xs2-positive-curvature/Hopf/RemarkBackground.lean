import Hopf.CheegerHalf
import Hopf.ProfileProjection

/-!
# Initial normal curvature for the auxiliary paths
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Reduction.Auxiliary

open Cheeger Deformation Slope
open Cheeger.Parametric

/-- The sectional curvature of the half-scaled Cheeger metric is the plane function
`curvature`. In particular, parameter one gives the common initial metric. -/
theorem half_metric_sectional {t : ℝ} (ht : 0 ≤ t) (x : Frame ℝ) :
    let H := (1/2 : ℝ) • centered t x.p
    curvNum (H 0) (fderiv ℝ (fderiv ℝ H) 0) (gamma H 0) x.u x.v /
      areaSq (H 0) x.u x.v = Parametric.curvature t (plane x) := by
  dsimp only
  rw [curvNum_smul (by norm_num) _ 0 (centered_pos ht _), Pi.smul_apply, areaSq_smul,
    curvature_plane ht x]
  change _ = 2 * (curvatureNum t x.p x.u x.v / _)
  unfold curvatureNum
  ring

/-- The actual plane curvature pulls back to the retracted Cheeger germ on the window. -/
private theorem curvature_germ {t b : ℝ} (ht : 0 ≤ t) (hb : Window directions b)
    (z : Axes) (c : ℝ) :
    (fun v ↦ c * Parametric.curvature t (project hb (z,v))) =ᶠ[𝓝 0]
      c • (germ t (center z.val z.property) ∘ directions z.val) := by
  have he : ∀ᶠ v : Four in 𝓝 0, ‖v‖ < b :=
    continuousAt_id.norm.eventually_lt continuousAt_const (by simpa using hb.size)
  filter_upwards [he] with v hv
  rw [project, curvature_plane ht]
  apply congrArg (c * ·)
  exact (germ_at_frame (z := center z.val z.property) (frame_eq hb (p := (z,v)) hv).symm t).symm

/-- Positive time in the Cheeger family and positive scalar normalization give
a positive Hessian in the four normal coordinates at every axis. -/
theorem curvature_positive {t b : ℝ} (ht : 0 < t) (hb : Window directions b) (z : Axes)
    {c : ℝ} (hc : 0 < c) :
    Tube.PosHess (fun v ↦ c * Parametric.curvature t (project hb (z,v))) 0 := by
  let L := directions z.val
  let x := center z.val z.property
  have flat : OnTorus x := center_flat z.property
  have transverse := directions_normal.transverse z.val z.property
  have chain := Tube.hess_comp_of_critical ((smooth_germ ht.le x).of_le (by simp))
    (germ_critical ht flat) (L.contDiff.contDiffAt (n := 2)) (map_zero L)
  intro v hv
  have hg := curvature_germ ht.le hb z c
  rw [Tube.hess, (hg.fderiv (𝕜 := ℝ)).fderiv_eq, fderiv_const_smul_field,
    fderiv_const_smul_field]
  change 0 < c * Tube.hess (germ t x ∘ L) 0 v v
  rw [chain, ContinuousLinearMap.fderiv, ContinuousLinearMap.bilinearComp_apply]
  exact mul_pos hc (hessian_positive ht flat (transverse.tangent v)
    (fun h ↦ hv (transverse.inject v h)))

theorem initial_positive {b : ℝ} (hb : Window directions b) (z : Axes) {c : ℝ} (hc : 0 < c) :
    Tube.PosHess (fun v ↦ c * Cheeger.Parametric.curvature 1 (project hb (z,v))) 0 :=
  curvature_positive zero_lt_one hb z hc

end Hopf.Ambient.Reduction.Auxiliary
