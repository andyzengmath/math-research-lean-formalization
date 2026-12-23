import Hopf.Section
import Hopf.Riemann

/-!
# Interpretation of the coordinate curvature

We check the commutator on the tangent slice. Radial components of the
connection vanish identically near zero. Differentiating that statement
shows that the radial components of the commutator vanish too.
-/

noncomputable section
open scoped ContDiff Topology

namespace Hopf.Ambient

attribute [local irreducible] chartMetric gForm g

private theorem derivative_radial_zero {f : E → E} {p : E}
    (h : DifferentiableAt ℝ f 0) (hz : ∀ᶠ z in 𝓝 (0 : E), radial p (f z) = 0) (w : E) :
    radial p (fderiv ℝ f 0 w) = 0 := by
  have eq : radial p ∘ f =ᶠ[𝓝 (0 : E)] (fun _ ↦ 0) := hz
  have hd := (radial p).hasFDerivAt.comp 0 h.hasFDerivAt
  have hzero := eq.fderiv_eq (𝕜 := ℝ)
  rw [hd.fderiv, fderiv_const_apply] at hzero
  exact DFunLike.congr_fun hzero w

theorem chart_curvature_tangent {t r : ℝ} (h : Admissible t r) {p : E}
    (hp : unitSphereProduct p) (u v w : E) :
    tangentAt p (curvature (chartMetric t r p) 0 u v w) := by
  let H := chartMetric t r p
  have hi : (H 0).IsInvertible := (chartMetric_positive h hp).invertible
  have hs : ContDiffAt ℝ ∞ H 0 := (chartMetric_smooth t r hp).contDiffAt
  have hg : ContDiffAt ℝ ∞ (gamma H) 0 :=
    smooth_christoffel hs (hs.fderiv_right (by simp)) hi
  have normal (z : E) (hz : (H z).IsInvertible) (a b : E) : radial p (gamma H z a b) = 0 :=
    radial_zero (chart_christoffel_tangent t r hp z a b hz)
  have diff (a b c : E) :
      radial p (fderiv ℝ (fun y ↦ gamma H y a b) 0 c) = 0 := by
    apply derivative_radial_zero
    · exact ((hg.clm_apply contDiffAt_const).clm_apply contDiffAt_const).differentiableAt
        (by simp)
    · filter_upwards [hs.continuousAt.eventually hi.eventually_nhds] with z hz
      exact normal z hz a b
  apply tangent_of_radial_zero hp
  change radial p (curvature H 0 u v w) = 0
  simp only [curvature, map_sub, map_add, diff, normal 0 hi, sub_zero, add_zero]

/-- The full commutator formula with the article's sign and the metric at the frame. -/
theorem sec_eq_curvature {t r : ℝ} (h : Admissible t r) (x : Frame ℝ) :
    sec t r x =
      g t r x.p (curvature (chartMetric t r x.p) 0 x.u x.v x.v) x.u /
        (g t r x.p x.u x.u * g t r x.p x.v x.v - g t r x.p x.u x.v ^ 2) := by
  let H := chartMetric t r x.p
  have hi := (chartMetric_positive h x.hp).invertible
  have eq := curvature_formula H 0 (chartMetric_smooth t r x.hp).contDiffAt
    (chartMetric_symm t r x.p) hi x.u x.v
  change curvNum (H 0) (fderiv ℝ (fderiv ℝ H) 0) (gamma H 0) x.u x.v / areaSq (H 0) x.u x.v = _
  rw [← eq]
  have hc := chart_curvature_tangent h x.hp x.u x.v x.v
  simp only [H, areaSq, chartMetric_at_center t r hc x.hu, chartMetric_at_center t r x.hu x.hu,
    chartMetric_at_center t r x.hv x.hv, chartMetric_at_center t r x.hu x.hv]

end Hopf.Ambient
