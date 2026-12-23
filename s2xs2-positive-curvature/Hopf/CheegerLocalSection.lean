import Hopf.CheegerRestrict
import Hopf.CheegerTangentChart
import Hopf.CheegerChart
import Hopf.NormalProjection

/-!
# The sectional quotient on the tangent chart

Compute the Levi-Civita commutator using only the four tangent variables.
The tangency of the extended connection identifies both the numerator and
the Gram denominator with the earlier six-coordinate calculation.
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Cheeger.Parametric

open Normal (Space)

def localSection (M : Normal.Tensor) (z a b : Space) : ℝ :=
  M z (Normal.riemann M z a b b) a / Normal.gram (M z) a b

theorem restrict_section {p : E} (B : TangentBasis p) (H : E → Form)
    (hh : ContDiff ℝ ∞ H) (hs : ∀ z, Symmetric (H z)) (hi : (H 0).IsInvertible)
    (hm : (restrictMetric H B.embed 0).IsInvertible)
    (ht : ∀ z, (H z).IsInvertible → ∀ u v, tangentAt p (gamma H z u v))
    {u v : E} (hu : tangentAt p u) (hv : tangentAt p v) :
    localSection (restrictMetric H B.embed) 0 (B.recover u) (B.recover v) =
      curvNum (H 0) (fderiv ℝ (fderiv ℝ H) 0) (gamma H 0) u v / areaSq (H 0) u v := by
  have hr := restrict_riemann H B.embed hh hi hm
    (fun z hz a b ↦ ⟨_, B.right (ht _ hz _ _)⟩) (B.recover u) (B.recover v) (B.recover v)
  rw [B.right hu, B.right hv] at hr
  rw [localSection, ← Ambient.curvature_formula H 0 hh.contDiffAt hs hi]
  simp only [restrictMetric, Normal.gram, areaSq, ContinuousLinearMap.bilinearComp_apply,
    map_zero, B.right hu, B.right hv]
  rw [← hr]

theorem chart_derivative {p : E} (B : TangentBasis p) (z a : Space) :
    fderiv ℝ (localPoint B) z a = fderiv ℝ (chart p) (B.embed z) (B.embed a) := by
  have hc : ContDiffAt ℝ ∞ (chart p) (B.embed z) := smooth_chart contDiffAt_const contDiffAt_id
  rw [show localPoint B = chart p ∘ B.embed from rfl, fderiv_comp _
    (hc.differentiableAt (by simp)) B.embed.differentiableAt, B.embed.fderiv]
  rfl

end Hopf.Ambient.Cheeger.Parametric
