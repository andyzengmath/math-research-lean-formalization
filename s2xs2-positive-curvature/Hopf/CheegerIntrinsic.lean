import Hopf.CheegerChartForm
import Hopf.CheegerLocalSection
import Hopf.CheegerProposition

/-!
# The two metric families in genuine four-dimensional charts

The curvature quotient uses the four-dimensional Christoffel symbols of the
pulled-back metric and their curvature commutator. The tangent basis and the
ordered generators of the plane are arbitrary.
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Cheeger.Parametric

open Normal (Space)

variable {p : E} {t r : ℝ}

attribute [local irreducible] chartMetric centered gForm metric sec F familySection

theorem metric_in_chart (t : ℝ) (B : TangentBasis p) :
    chartForm (metric t) B = restrictMetric (centered t p) B.embed := by
  funext z
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  change metric t (localPoint B z) (fderiv ℝ (localPoint B) z u) (fderiv ℝ (localPoint B) z v) =
    centered t p (B.embed z) (B.embed u) (B.embed v)
  rw [centered_tangent t (B.tangent z) (B.tangent u) (B.tangent v), chart_derivative,
    chart_derivative]
  rfl

theorem family_in_chart (t r : ℝ) (B : TangentBasis p) :
    chartForm (gForm t r) B = restrictMetric (chartMetric t r p) B.embed := by
  funext z
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  change gForm t r (localPoint B z) (fderiv ℝ (localPoint B) z u) (fderiv ℝ (localPoint B) z v) =
    chartMetric t r p (B.embed z) (B.embed u) (B.embed v)
  rw [chartMetric_tangent t r (B.tangent z) (B.tangent u) (B.tangent v), chart_derivative,
    chart_derivative, gForm_apply]
  rfl

theorem curvature_in_chart (ht : 0 ≤ t) (x : Frame ℝ) (B : TangentBasis x.p) :
    curvature t (plane x) =
      2 * localSection (chartForm (metric t) B) 0 (B.recover x.u) (B.recover x.v) := by
  rw [curvature_plane ht, F, metric_in_chart]
  have hj : (restrictMetric (centered t x.p) B.embed 0).IsInvertible := by
    rw [← metric_in_chart]
    exact chartForm_invertible B x.hp (fun p _ ↦ metric_pos ht p) _
  rw [restrict_section B _ (centered_smooth ht _) (centered_symm ht _)
    (centered_pos ht _).invertible hj
    (fun y hi u v ↦ centered_connection ht x.hp y u v hi) x.hu x.hv]
  rfl

theorem family_in_center (ha : Admissible t r) (x : Frame ℝ) (B : TangentBasis x.p) :
    familySection t r (plane x) =
      localSection (chartForm (gForm t r) B) 0 (B.recover x.u) (B.recover x.v) := by
  rw [family_section, family_in_chart]
  have hj : (restrictMetric (chartMetric t r x.p) B.embed 0).IsInvertible := by
    rw [← family_in_chart]
    exact chartForm_invertible B x.hp ha _
  rw [restrict_section B _ (chartMetric_smooth t r x.hp) (chartMetric_symm t r _)
    (chartMetric_positive ha x.hp).invertible hj
    (fun y hi u v ↦ chart_christoffel_tangent t r x.hp y u v hi) x.hu x.hv]
  rw [sec]
  rfl

end Hopf.Ambient.Cheeger.Parametric
