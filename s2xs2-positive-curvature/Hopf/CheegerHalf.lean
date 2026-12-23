import Hopf.CheegerSection
import Hopf.CheegerTransport

/-!
# The Cheeger metric at parameter one half

The background chart is a constant multiple of the centered Cheeger chart, including
the radial directions. A positive constant rescaling preserves the Christoffel map
and multiplies the curvature numerator and Gram determinant by its first and second powers.
-/

noncomputable section

namespace Hopf.Ambient.Cheeger.Parametric

theorem star_metric {p : E} (hp : unitSphereProduct p) (u v : E) :
    star p u v = 3/2 * metric (1/2) p u v := by
  rw [metric_apply, primal_half hp]
  change dot6 (scale6 (3/2) (lift p u).1) v = _
  rw [dot6_comm, dot6_scale_right, dot6_comm v]

theorem star_centered {p : E} (hp : unitSphereProduct p) (z : E) :
    chartMetric 0 0 p z = (3/2 : ℝ) • centered (1/2) p z := by
  refine ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun v ↦ ?_
  have hq := chart_unit p _ hp (proj_tangent hp z)
  simp only [chartMetric_apply, chartPair, g_origin, star_metric hq, smul_apply, smul_eq_mul,
    centered_apply, position]
  ring

theorem lower_smul (c : ℝ) (C : MetricDerivative) (u v : E) :
    lower (c • C) u v = c • lower C u v := by
  refine ContinuousLinearMap.ext fun w ↦ ?_
  simp only [lower_apply, smul_apply, smul_eq_mul]
  ring

theorem gamma_smul {c : ℝ} (hc : 0 < c) (H : E → Form) (z : E) (hH : Positive (H z)) :
    gamma (c • H) z = gamma H z := by
  have hA : Positive (c • H z) := fun u hu ↦ mul_pos hc (hH u hu)
  refine ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun v ↦ ?_
  simp only [gamma, fderiv_const_smul_field, Pi.smul_apply]
  apply hA.invertible.inverse_apply_eq.mpr
  rw [lower_smul, smul_apply, christoffel_lower hH.invertible]

theorem curvNum_smul {c : ℝ} (hc : 0 < c) (H : E → Form) (z : E) (hH : Positive (H z))
    (u v : E) :
    curvNum ((c • H) z) (fderiv ℝ (fderiv ℝ (c • H)) z) (gamma (c • H) z) u v =
      c * curvNum (H z) (fderiv ℝ (fderiv ℝ H) z) (gamma H z) u v := by
  rw [gamma_smul hc H z hH]
  simp only [curvNum, fderiv_const_smul_field, Pi.smul_apply, smul_apply, smul_eq_mul]
  ring

theorem areaSq_smul (c : ℝ) (A : Form) (u v : E) :
    areaSq (c • A) u v = c^2 * areaSq A u v := by
  simp only [areaSq, smul_apply, smul_eq_mul]
  ring

theorem star_num {p : E} (hp : unitSphereProduct p) (u v : E) :
    numerator p u v = 3/2 * curvatureNum (1/2) p u v := by
  have eq : chartMetric 0 0 p = (3/2 : ℝ) • centered (1/2) p := funext (star_centered hp)
  unfold numerator curvatureNum
  rw [eq]
  exact curvNum_smul (by norm_num) _ 0 (centered_pos (by norm_num) p) u v

theorem F_half (x : Frame ℝ) : F (1/2) x = 3 * sec 0 0 x := by
  change 2 * (curvatureNum (1/2) x.p x.u x.v / _) =
    3 * (numerator x.p x.u x.v / areaSq (chartMetric 0 0 x.p 0) x.u x.v)
  rw [star_num x.hp, star_centered x.hp, areaSq_smul]
  ring

end Hopf.Ambient.Cheeger.Parametric
