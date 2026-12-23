import Hopf.ChartRegularity

/-!
# Preservation of the fixed tangent space

The radial block in the extended coordinate metric is constant, the mixed
block vanishes, and the coefficients depend only on the projected coordinate.
Consequently all Christoffel symbols have tangent output.
-/

noncomputable section
open scoped ContDiff

namespace Hopf.Ambient

variable (t r : ℝ) {p : E} (hp : unitSphereProduct p) (z u v w : E)

include hp

theorem chartMetric_radial :
    chartMetric t r p z u (radial p v) = dot6 (radial p u) (radial p v) := by
  rw [chartMetric_apply, chartPair, radial_radial hp]
  have h : velocity p z (radial p v) = 0 := by
    rw [velocity, ContinuousLinearMap.comp_apply, proj_radial hp, map_zero]
  rw [h, ← gForm_apply, map_zero, zero_add]

theorem chartMetric_proj : chartMetric t r p (proj p z) = chartMetric t r p z := by
  have hh := proj_eq (proj_tangent hp z)
  apply ContinuousLinearMap.ext
  intro a
  apply ContinuousLinearMap.ext
  intro b
  simp only [chartMetric_apply, chartPair, velocity, hh]

theorem chartMetric_d_radial :
    fderiv ℝ (chartMetric t r p) z (radial p w) = 0 := by
  have eq : chartMetric t r p ∘ proj p = chartMetric t r p :=
    funext (chartMetric_proj t r hp)
  have hd := ((chartMetric_smooth t r hp).differentiable (by simp)
    (proj p z)).hasFDerivAt.comp z (proj p).hasFDerivAt
  rw [eq] at hd
  rw [hd.fderiv, ContinuousLinearMap.comp_apply, proj_radial hp, map_zero]

theorem chartMetric_d_radial_slot :
    fderiv ℝ (chartMetric t r p) z w u (radial p v) = 0 := by
  have hd := (chartMetric_smooth t r hp).differentiable (by simp) z
  rw [← form_derivative hd]
  simp_rw [chartMetric_radial t r hp]
  rw [fderiv_const_apply, zero_apply]

theorem chart_christoffel_tangent (hi : (chartMetric t r p z).IsInvertible) :
    tangentAt p (christoffel (chartMetric t r p z) (fderiv ℝ (chartMetric t r p) z) u v) := by
  let G := christoffel (chartMetric t r p z) (fderiv ℝ (chartMetric t r p) z) u v
  have hv : chartMetric t r p z G (radial p G) = 0 := by
    unfold G
    rw [christoffel_lower hi, lower_apply, chartMetric_d_radial_slot t r hp,
      chartMetric_d_radial_slot t r hp, chartMetric_d_radial t r hp, zero_apply, zero_apply]
    norm_num
  rw [chartMetric_radial t r hp] at hv
  apply tangent_of_radial_zero hp
  by_contra hn
  exact (dot6_self_pos (radial p G) hn).ne' hv

end Hopf.Ambient
