import Hopf.CheegerIntrinsic
import Hopf.CheegerConnectionChange
import Hopf.CheegerCurvatureChange

/-!
# Invariance of the curvature commutator on chart overlaps

The second derivative of the change of chart enters the connection
transformation law and cancels in the curvature commutator.
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Cheeger.Parametric

open Normal (Space)

/-- Smooth positive tensors along the sphere product. -/
structure MetricOnProduct (A : E → Form) : Prop where
  symmetric : ∀ p, unitSphereProduct p → Symmetric (A p)
  positive : ∀ p, unitSphereProduct p → Positive (A p)
  smooth : ∀ p, unitSphereProduct p → ContDiffAt ℝ ∞ A p

theorem cheeger_metric {t : ℝ} (ht : 0 ≤ t) : MetricOnProduct (metric t) :=
  ⟨fun p _ ↦ metric_symm ht p, fun p _ ↦ metric_pos ht p,
    fun _ _ ↦ smooth_metric contDiffAt_const contDiffAt_id ht⟩

theorem rotation_metric {t r : ℝ} (ha : Admissible t r) : MetricOnProduct (gForm t r) :=
  ⟨fun p _ ↦ g_symm t r p, ha, fun _ hp ↦
    Surface.smooth_gForm contDiffAt_const contDiffAt_const contDiffAt_id hp⟩

variable {A : E → Form} {p q : E} (B : TangentBasis p) (C : TangentBasis q)
  (hA : MetricOnProduct A) (hp : unitSphereProduct p) (hq : unitSphereProduct q) {z : Space}

include hA hp hq

theorem chart_connection (hz : chartPatch q (localPoint B z)) (u v : Space) :
    let T := localCoordinates C ∘ localPoint B
    fderiv ℝ T z (Normal.gamma4 (chartForm A B) z u v) =
      fderiv ℝ (fderiv ℝ T) z u v +
        Normal.gamma4 (chartForm A C) (T z) (fderiv ℝ T z u) (fderiv ℝ T z v) := by
  apply connection_change (chartForm_smooth B hp hA.smooth).contDiffAt
    (chartForm_smooth C hq hA.smooth).contDiffAt (smooth_transition B C hz)
    (Eventually.of_forall (chartForm_symmetric C hq hA.symmetric))
    (chartForm_invertible B hp hA.positive _) (chartForm_invertible C hq hA.positive _)
    (transition_fderiv_invertible B C hp hq hz).surjective
  filter_upwards [(isOpen_transition_domain B q).eventually_mem hz] with y hy
  exact fun a b ↦ (chartForm_transition B C A hp hq hy a b).symm

theorem chart_riemann (hz : chartPatch q (localPoint B z)) (u v w : Space) :
    let T := localCoordinates C ∘ localPoint B
    let D := fderiv ℝ T z
    D (Normal.riemann (chartForm A B) z u v w) =
      Normal.riemann (chartForm A C) (T z) (D u) (D v) (D w) := by
  apply riemann_change (chartForm_smooth B hp hA.smooth).contDiffAt
    (chartForm_smooth C hq hA.smooth).contDiffAt (smooth_transition B C hz)
    (chartForm_invertible B hp hA.positive _) (chartForm_invertible C hq hA.positive _)
  filter_upwards [(isOpen_transition_domain B q).eventually_mem hz] with y hy
  exact chart_connection B C hA hp hq hy

theorem section_transition (hz : chartPatch q (localPoint B z)) (u v : Space) :
    let T := localCoordinates C ∘ localPoint B
    let D := fderiv ℝ T z
    localSection (chartForm A C) (T z) (D u) (D v) = localSection (chartForm A B) z u v := by
  dsimp only [localSection, Normal.gram]
  rw [← chart_riemann B C hA hp hq hz]
  simp only [chartForm_transition B C A hp hq hz]

end Hopf.Ambient.Cheeger.Parametric
