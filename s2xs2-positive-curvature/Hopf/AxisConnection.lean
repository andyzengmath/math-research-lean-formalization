import Hopf.AxisFirst
import Hopf.AxisFrame

/-!
# The connection on the angular plane at the rotation axis

Only the derivative of the linear perturbation contributes to the change in
the first derivative of the chart metric. Its contraction with any test vector
is given by the second normal column in the mixed entry.
-/

noncomputable section
namespace Hopf.Ambient.Axis

attribute [local irreducible] chartMetric gForm

private theorem correction_zero (w : E) :
    height w (correction point).ys.v (correction point).yt.v = 0 ∧
    height w (correction point).zs.v (correction point).zt.v = 0 := by
  simp only [height, correction, Rotation.fourW, Rotation.jet_mul, Rotation.jet_sub,
    Rotation.jet_neg, Rotation.jet_num, Rotation.constant]
  norm_num [point, dot, cross, eB, eC]

private theorem along (t r : ℝ) {d : E} (hd : tangentAt point d) (hm : mirror d = d)
    (u v : E) :
    fderiv ℝ (chartMetric t r point) 0 d u v =
      fderiv ℝ (chartMetric t 0 point) 0 d u v := by
  obtain ⟨hs, ht⟩ := (mirror_fixed_iff d).mp hm
  rw [axis_first_shift, proj_eq hd,
    pTensor_equator_tangent t axis_unit axis_perp axis_perp hs ht, mul_zero, add_zero]

theorem derivative_uv (t r : ℝ) (w : E) :
    fderiv ℝ (chartMetric t r point) 0 w U V =
      fderiv ℝ (chartMetric t 0 point) 0 w U V -
        2*r * chartMetric t 0 point 0 N w := by
  obtain ⟨hU, hV, _⟩ := koszul_fields_smooth point
  rw [axis_first_shift, proj_eq hu, proj_eq hv,
    ← pTensor_moving t axis_unit axis_perp axis_perp hU hV,
    fderiv_pTensor_uv t point _ axis_unit axis_perp axis_perp,
    (correction_zero _).1, normal_column]
  ring

theorem derivative_vv (t r : ℝ) (w : E) :
    fderiv ℝ (chartMetric t r point) 0 w V V =
      fderiv ℝ (chartMetric t 0 point) 0 w V V := by
  have hV := (koszul_fields_smooth point).2.1
  rw [axis_first_shift, proj_eq hv,
    ← pTensor_moving t axis_unit axis_perp axis_perp hV hV,
    fderiv_pTensor_vv t point _ axis_unit axis_perp axis_perp, (correction_zero _).2]
  ring

private theorem initial_pair {t : ℝ} (ha : Admissible t 0) (u : E)
    (h : u = U ∨ u = V) (w : E) :
    lower (fderiv ℝ (chartMetric t 0 point) 0) u V w = 0 := by
  have hi := (@chartMetric_positive t 0 ha point axis_unit).invertible
  have hz := equator_gamma ha point axis_unit axis_perp axis_perp u V h (.inr rfl)
  rw [← christoffel_lower hi, ← gamma, hz, map_zero, zero_apply]

/-- The mixed Christoffel symbol is exactly the second normal times r. -/
theorem gamma_uv {t : ℝ} (ha : Admissible t 0) (r : ℝ) :
    gamma (chartMetric t r point) 0 U V = r • N := by
  have hi := (@chartMetric_positive t 0 ha point axis_unit).invertible
  apply hi.injective
  apply ContinuousLinearMap.ext
  intro w
  have h := initial_pair ha U (.inl rfl) w
  rw [lower_apply] at h
  rw [gamma, origin_fixed t r, christoffel_lower hi, lower_apply,
    along t r hu (mirror_Eu point), along t r hv (mirror_Ev point),
    derivative_uv, map_smul, smul_apply, smul_eq_mul]
  linarith only [h]

theorem gamma_vv {t : ℝ} (ha : Admissible t 0) (r : ℝ) :
    gamma (chartMetric t r point) 0 V V = 0 := by
  have hi := (@chartMetric_positive t 0 ha point axis_unit).invertible
  apply hi.injective
  apply ContinuousLinearMap.ext
  intro w
  rw [gamma, origin_fixed t r, christoffel_lower hi, lower_apply,
    along t r hv (mirror_Ev point), derivative_vv, map_zero, zero_apply, ← lower_apply]
  exact initial_pair ha V (.inr rfl) w

end Hopf.Ambient.Axis
