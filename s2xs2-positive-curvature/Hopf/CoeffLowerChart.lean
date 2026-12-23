import Hopf.RemarkChart

/-!
# Lowering the connection of an auxiliary metric in the centered chart
-/

noncomputable section
open scoped ContDiff

namespace Hopf.Ambient.Reduction.Auxiliary

open Cheeger Cheeger.Parametric Surface

private theorem radial_entry (g : Field) (t : ℝ) {p : E} (hp : unitSphereProduct p)
    (y u v : E) :
    chartOf g t p y u (radial p v) = 1/3 * dot6 (radial p u) (radial p v) := by
  rw [chartOf_apply, radial_radial hp, velocity, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, proj_radial hp, map_zero, map_zero, zero_add]

/-- Both input slots may be arbitrary. The radial block of the chart is constant. -/
theorem Regular.gamma_tangent {g : Field} (h : Regular g) {t : ℝ} {p : E}
    (hp : unitSphereProduct p) (ha : Positive (chartOf g t p 0)) (u v : E) :
    tangentAt p (gamma (chartOf g t p) 0 u v) := by
  let H := chartOf g t p
  let G := gamma H 0 u v
  have hd := (h.chart_smooth t p hp).differentiable (by simp)
  have slot (w a : E) : fderiv ℝ H 0 w a (radial p G) = 0 := by
    rw [← form_derivative (hd 0)]
    simp_rw [radial_entry g t hp]
    rw [fderiv_const_apply, zero_apply]
  have constant : H ∘ proj p = H := by
    funext x
    simp only [Function.comp_apply, H, chartOf, position, velocity, proj_eq (proj_tangent hp x)]
  have dir : fderiv ℝ H 0 (radial p G) = 0 := by
    have H' := (hd (proj p 0)).hasFDerivAt.comp 0 (proj p).hasFDerivAt
    rw [constant] at H'
    rw [H'.fderiv, ContinuousLinearMap.comp_apply, proj_radial hp, map_zero]
  have hv : H 0 G (radial p G) = 0 := by
    change H 0 (christoffel (H 0) (fderiv ℝ H 0) u v) (radial p G) = 0
    rw [christoffel_lower ha.invertible, lower_apply, slot, slot, dir, zero_apply, zero_apply]
    norm_num
  rw [radial_entry g t hp] at hv
  apply tangent_of_radial_zero hp
  by_contra hn
  exact (mul_pos (by norm_num : (0 : ℝ) < 1/3) (dot6_self_pos _ hn)).ne' hv

private theorem velocity_at {p u : E} (hu : tangentAt p u) : velocity p 0 u = u := by
  simp only [velocity, map_zero, chart_fderiv_zero, ContinuousLinearMap.comp_apply, proj_eq hu]

private theorem chart_entry_center {g : Field} {t : ℝ} {p u v : E}
    (hu : tangentAt p u) (hv : tangentAt p v) : chartOf g t p 0 u v = g t p u v := by
  rw [chartOf_apply, velocity_at hu, velocity_at hv, radial_zero hu]
  simp [position, chart_zero, dot6, dot]

private theorem chart_entry_derivative {g : Field} (h : Regular g) (t : ℝ) {p w u v : E}
    (hp : unitSphereProduct p) (hw : tangentAt p w) (hu : tangentAt p u) (hv : tangentAt p v) :
    fderiv ℝ (chartOf g t p) 0 w u v =
      fderiv ℝ (g t) p w u v + g t p (Deformation.acceleration p w u) v +
        g t p u (Deformation.acceleration p w v) := by
  have hg : ContDiffAt ℝ ∞ (g t) p :=
    (h.smooth t p hp).comp p (contDiffAt_const.prodMk contDiffAt_id)
  have hc := (hg.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0
    (Deformation.chart_center p w) (by simp [chart_zero])
  have hR := ((hc.clm_apply (Deformation.velocity_derivative p w u)).clm_apply
    (Deformation.velocity_derivative p w v)).add_const (1/3 * dot6 (radial p u) (radial p v))
  have hl : HasDerivAt (fun s : ℝ ↦ s • w) w 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).smul_const w
  have hs := (h.chart_smooth t p hp).differentiable (by simp) 0
  have hL := ((hs.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)).clm_apply
    (hasDerivAt_const (0 : ℝ) u)).clm_apply (hasDerivAt_const (0 : ℝ) v)
  simp only [Function.comp_def, map_zero, add_zero, chartOf_apply, position] at hL
  simp only [Function.comp_def, zero_smul, map_zero, chart_zero, velocity_at hu,
    velocity_at hv, add_apply, proj_eq hw, proj_eq hu, proj_eq hv] at hR
  exact hL.unique hR

private theorem acceleration_swap (p u v : E) :
    Deformation.acceleration p u v = Deformation.acceleration p v u := by
  simp only [Deformation.acceleration, dot_comm u.1 v.1, dot_comm u.2 v.2]

/-- The lowered connection has one contribution from the second derivative of the chart. -/
theorem Regular.gamma_lower {g : Field} (h : Regular g) {t : ℝ} {p u v w : E}
    (hp : unitSphereProduct p) (ha : Positive (chartOf g t p 0))
    (hu : tangentAt p u) (hv : tangentAt p v) (hw : tangentAt p w) :
    g t p (gamma (chartOf g t p) 0 u v) w =
      g t p (Deformation.acceleration p u v) w + lower (fderiv ℝ (g t) p) u v w := by
  rw [← chart_entry_center (h.gamma_tangent hp ha u v) hw, gamma, christoffel_lower ha.invertible,
    lower_apply, lower_apply, chart_entry_derivative h t hp hu hv hw,
    chart_entry_derivative h t hp hv hu hw, chart_entry_derivative h t hp hw hu hv,
    acceleration_swap p v u, acceleration_swap p w u, acceleration_swap p w v,
    h.symm t p hp v (Deformation.acceleration p u w)]
  ring

end Hopf.Ambient.Reduction.Auxiliary
