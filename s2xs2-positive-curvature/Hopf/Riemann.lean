import Hopf.Connection
import Hopf.SectionAlgebra
import Hopf.Analysis

/-!
# Curvature in linear coordinates

The commutator on constant vector fields gives the sectional curvature numerator after
lowering the output index with the metric.
-/

noncomputable section

open scoped ContDiff Topology

namespace Hopf.Ambient

local instance : NormedAddCommGroup MetricDerivative := inferInstance
local instance : NormedSpace ℝ MetricDerivative := inferInstance

/-- Christoffel map of a coordinate metric at a point. -/
def gamma (H : E → Form) (z : E) : Connection := christoffel (H z) (fderiv ℝ H z)

/-- The curvature commutator on constant coordinate vector fields. -/
def curvature (H : E → Form) (z u v w : E) : E :=
  fderiv ℝ (fun y ↦ gamma H y v w) z u - fderiv ℝ (fun y ↦ gamma H y u w) z v +
    gamma H z u (gamma H z v w) - gamma H z v (gamma H z u w)

/-- A fixed component of the lowered Christoffel map acts linearly on the metric derivative. -/
private def lowerComponent (v w b : E) : MetricDerivative →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun C ↦ lower C v w b
    map_add' := by
      intro C D
      simp only [lower_apply, add_apply]
      ring
    map_smul' := by
      intro r C
      simp only [lower_apply, smul_apply, smul_eq_mul, RingHom.id_apply]
      ring
  }

/-- The test directions of a first-kind Christoffel symbol can be kept fixed. -/
theorem fderiv_lower {H : E → Form} {z : E} (hs : ContDiffAt ℝ ∞ H z)
    (a v w b : E) :
    fderiv ℝ (fun y ↦ lower (fderiv ℝ H y) v w b) z a =
      lower (fderiv ℝ (fderiv ℝ H) z a) v w b := by
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ H) z := hs.fderiv_right (by simp)
  have hl := (lowerComponent v w b).hasFDerivAt.comp z
    ((hd.differentiableAt (by simp)).hasFDerivAt)
  exact DFunLike.congr_fun hl.fderiv a

/-- Differentiate the lowering identity on the neighborhood where the metric is invertible. -/
private theorem derivative_lower {H : E → Form} {z : E} (hs : ContDiffAt ℝ ∞ H z)
    (hi : (H z).IsInvertible) (a v w b : E) :
    H z (fderiv ℝ (fun y ↦ gamma H y v w) z a) b + fderiv ℝ H z a (gamma H z v w) b =
      lower (fderiv ℝ (fderiv ℝ H) z a) v w b := by
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ H) z := hs.fderiv_right (by simp)
  have hg : ContDiffAt ℝ ∞ (gamma H) z := smooth_christoffel hs hd hi
  have hg' : DifferentiableAt ℝ (fun y ↦ gamma H y v w) z :=
    ((hg.clm_apply contDiffAt_const).clm_apply contDiffAt_const).differentiableAt (by simp)
  have hp := (((hs.differentiableAt (by simp)).hasFDerivAt.clm_apply hg'.hasFDerivAt).clm_apply
    (hasFDerivAt_const b z))
  have hl := (lowerComponent v w b).hasFDerivAt.comp z
    ((hd.differentiableAt (by simp)).hasFDerivAt)
  have he : (fun y ↦ H y (gamma H y v w) b) =ᶠ[𝓝 z]
      (fun y ↦ lowerComponent v w b (fderiv ℝ H y)) := by
    filter_upwards [hs.continuousAt.eventually hi.eventually_nhds] with y hy
    exact congrArg (fun l : Covector ↦ l b) (christoffel_lower hy _ v w)
  have h := congrArg (fun l : E →L[ℝ] ℝ ↦ l a) (hp.unique (hl.congr_of_eventuallyEq he))
  simpa [lowerComponent] using h

/-- Contracting the curvature commutator gives the metric Hessian and Christoffel formula. -/
theorem curvature_formula (H : E → Form) (z : E) (hs : ContDiffAt ℝ ∞ H z)
    (hsym : ∀ y, Symmetric (H y)) (hinv : (H z).IsInvertible) (u v : E) :
    H z (curvature H z u v v) u =
      curvNum (H z) (fderiv ℝ (fderiv ℝ H) z) (gamma H z) u v := by
  let B := gamma H z
  let C := fderiv ℝ H z
  let D := fderiv ℝ (fderiv ℝ H) z
  have hC : ∀ a, Symmetric (C a) := derivative_symm (hs.differentiableAt (by simp)) hsym
  have ht : B v u = B u v := christoffel_symm (H z) hC v u
  have compat (a b c : E) : C a b c = H z (B a b) c + H z b (B a c) :=
    metric_compatible hinv (hsym z) hC a b c
  have h₁ := derivative_lower hs hinv u v v u
  have h₂ := derivative_lower hs hinv v u v u
  change H z _ u + C u (B v v) u = lower (D u) v v u at h₁
  change H z _ u + C v (B u v) u = lower (D v) u v u at h₂
  rw [compat, hsym z (B v v) (B u u), lower_apply] at h₁
  rw [compat, ht, lower_apply] at h₂
  have hD : D u v = D v u := hs.isSymmSndFDerivAt (by simp) u v
  change H z (curvature H z u v v) u = curvNum (H z) D B u v
  simp only [curvature, map_sub, map_add, sub_apply, add_apply, curvNum]
  change H z _ u - H z _ u + H z (B u (B v v)) u - H z (B v (B u v)) u = _
  rw [← hD] at h₂ ⊢
  linear_combination h₁ - h₂

end Hopf.Ambient
