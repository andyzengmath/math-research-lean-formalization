import Hopf.SurfaceDiff
import Hopf.StereographicJet

/-!
# A surface in centered stereographic coordinates

At the center the first derivatives agree with the ambient derivatives. The second
derivative of the chart is radial, so projecting the ambient second derivative
recovers the second derivative of the centered coordinates.
-/

noncomputable section

namespace Hopf.Ambient.Surface

open Filter
open scoped Topology ContDiff

/-- Stereographic coordinates of the surface with the chart center frozen at `P x`. -/
def centered (P : Param → E) (x y : Param) : E := chartInv (P x) (P y)

variable {P : Param → E} {x : Param}

theorem centered_value (hx : unitSphereProduct (P x)) : centered P x x = 0 := by
  have hz : tangentAt (P x) 0 := by simp [tangentAt, dot]
  simpa only [centered, chart_zero] using chartInv_chart (P x) 0 hx hz

private theorem center_patch {p : E} (hp : unitSphereProduct p) : chartPatch p p := by
  constructor
  · norm_num [hp.1]
  · norm_num [hp.2]

theorem centered_smooth (hs : ContDiffAt ℝ ∞ P x) (hx : unitSphereProduct (P x)) :
    ContDiffAt ℝ ∞ (centered P x) x :=
  smooth_chartInv (p := fun _ ↦ P x) contDiffAt_const hs (center_patch hx)

private theorem fixed_d {f : Param → E} (L : E →L[ℝ] E) (h : ∀ y, L (f y) = f y)
    (a y : Param) : L (d a f y) = d a f y := by
  by_cases hf : DifferentiableAt ℝ f y
  · have he : L ∘ f = f := funext h
    have hd := DFunLike.congr_fun (L.fderiv_comp_left hf) a
    rw [he] at hd
    exact hd.symm
  · simp [d, fderiv_zero_of_not_differentiableAt hf]

private theorem centered_fixed (hx : unitSphereProduct (P x)) (y : Param) :
    proj (P x) (centered P x y) = centered P x y :=
  proj_eq (chartInv_tangent _ _ hx)

private theorem chart_regular (p z : E) : ContDiffAt ℝ ∞ (chart p) z :=
  smooth_chart (p := fun _ ↦ p) contDiffAt_const (z := id) contDiffAt_id

private theorem chart_recovers (hs : ContDiff ℝ ∞ P) (h : ∀ y, unitSphereProduct (P y)) :
    chart (P x) ∘ centered P x =ᶠ[𝓝 x] P := by
  have he := (isOpen_chartPatch (P x)).mem_nhds (center_patch (h x))
  filter_upwards [hs.continuous.continuousAt.preimage_mem_nhds he] with y hy
  exact chart_chartInv _ _ (h x) (h y) hy

private theorem chart_recovers_d (hs : ContDiff ℝ ∞ P) (h : ∀ y, unitSphereProduct (P y))
    (a : Param) :
    (fun y ↦ fderiv ℝ (chart (P x)) (centered P x y) (d a (centered P x) y)) =ᶠ[𝓝 x] d a P := by
  have he := (chart_recovers (x := x) hs h).fderiv (𝕜 := ℝ)
  have hp := (isOpen_chartPatch (P x)).mem_nhds (center_patch (h x))
  filter_upwards [he, hs.continuous.continuousAt.preimage_mem_nhds hp] with y hy hpy
  have hc : ContDiffAt ℝ ∞ (centered P x) y :=
    smooth_chartInv (p := fun _ ↦ P x) contDiffAt_const hs.contDiffAt hpy
  rw [fderiv_comp y ((chart_regular _ _).differentiableAt (by simp))
    (hc.differentiableAt (by simp))] at hy
  exact DFunLike.congr_fun hy a

theorem centered_d (hs : ContDiff ℝ ∞ P) (h : ∀ y, unitSphereProduct (P y)) (a : Param) :
    d a (centered P x) x = d a P x := by
  simpa only [centered_value (h x), chart_fderiv_zero] using
    (chart_recovers_d (x := x) hs h a).eq_of_nhds

theorem surface_tangent (hs : ContDiff ℝ ∞ P) (h : ∀ y, unitSphereProduct (P y))
    (a : Param) : tangentAt (P x) (d a P x) := by
  rw [← centered_d hs h a, ← fixed_d _ (centered_fixed (h x)) a x]
  exact proj_tangent (h x) _

theorem centered_entry (hs : ContDiff ℝ ∞ P) (h : ∀ y, unitSphereProduct (P y))
    (t r : ℝ) (a b : Param) :
    (fun y ↦ chartMetric t r (P x) (centered P x y)
      (d a (centered P x) y) (d b (centered P x) y)) =ᶠ[𝓝 x]
        fun y ↦ g t r (P y) (d a P y) (d b P y) := by
  filter_upwards [chart_recovers (x := x) hs h, chart_recovers_d (x := x) hs h a,
    chart_recovers_d (x := x) hs h b] with y hy ha hb
  have ht (v : Param) : tangentAt (P x) (d v (centered P x) y) := by
    rw [← fixed_d _ (centered_fixed (h x)) v y]
    exact proj_tangent (h x) _
  have hz : tangentAt (P x) (centered P x y) := chartInv_tangent _ _ (h x)
  rw [chartMetric_tangent t r hz (ht a) (ht b)]
  change chart (P x) (centered P x y) = P y at hy
  rw [hy, ha, hb]

private theorem chart_second (p w u : E) :
    fderiv ℝ (fderiv ℝ (chart p)) 0 w u = Deformation.acceleration p w u := by
  have hv := ((chart_regular p 0).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hl : HasDerivAt (fun s : ℝ ↦ s • w) w 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).smul_const w
  have hd := hv.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)
  have he := hd.clm_apply (hasDerivAt_const (0 : ℝ) u)
  simpa only [map_zero, add_zero] using he.unique (Deformation.chart_acceleration p w u)

private theorem proj_acceleration {p : E} (hp : unitSphereProduct p) (w u : E) :
    proj p (Deformation.acceleration p w u) = 0 := by
  have hd (a : ℝ) (v : V3 ℝ) : dot v (a • v) = a * dot v v := dot_scale_right a v v
  rw [proj_apply, sub_eq_zero]
  change _ = (dot p.1 (_ • p.1) • p.1, dot p.2 (_ • p.2) • p.2)
  simp only [Deformation.acceleration, hd, hp.1, hp.2, mul_one]

theorem centered_dd (hs : ContDiff ℝ ∞ P) (h : ∀ y, unitSphereProduct (P y))
    (a b : Param) : d a (d b (centered P x)) x = proj (P x) (d a (d b P) x) := by
  let p := P x
  let z := centered P x
  have hz : ContDiffAt ℝ ∞ z x := centered_smooth hs.contDiffAt (h x)
  have hc : ContDiffAt ℝ ∞ (fderiv ℝ (chart p)) (z x) :=
    (chart_regular p (z x)).fderiv_right (by simp)
  have hd := (hc.differentiableAt (by simp)).hasFDerivAt.comp x
    (hz.differentiableAt (by simp)).hasFDerivAt
  have hv := ((smooth_d hz b).differentiableAt (by simp)).hasFDerivAt
  have he := hd.clm_apply hv
  have hf := (chart_recovers_d (x := x) hs h b).fderiv_eq (𝕜 := ℝ)
  have hr : d a (d b P) x =
      fderiv ℝ (chart p) (z x) (d a (d b z) x) +
        fderiv ℝ (fderiv ℝ (chart p)) (z x) (d a z x) (d b z x) := by
    exact (DFunLike.congr_fun hf.symm a).trans (DFunLike.congr_fun he.fderiv a)
  have h0 : z x = 0 := centered_value (h x)
  have ht := fixed_d (proj p) (fixed_d (proj p) (centered_fixed (h x)) b) a x
  rw [hr, h0, chart_fderiv_zero, chart_second, map_add, proj_acceleration (h x), add_zero]
  exact ht.symm

end Hopf.Ambient.Surface
