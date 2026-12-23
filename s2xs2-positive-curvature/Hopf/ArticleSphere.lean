import Hopf.CheegerMetric
import Hopf.SphereChart
import Hopf.ArticleManifold

/-!
# Mathlib's stereographic charts on the standard two-sphere
-/

noncomputable section

namespace Hopf.Ambient.Article

open Cheeger Cheeger.Parametric
open scoped RealInnerProductSpace

abbrev R2 := EuclideanSpace ℝ (Fin 2)
abbrev R3 := EuclideanSpace ℝ (Fin 3)
abbrev Sphere2 := Metric.sphere (0 : R3) 1

/-- Read Euclidean coordinates as a nested triple of real numbers. -/
def triple : R3 ≃L[ℝ] Vec :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x ↦ (x 0, x 1, x 2)
      invFun := fun x ↦ WithLp.toLp 2 ![x.1, x.2.1, x.2.2]
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := by intro x; ext i; fin_cases i <;> rfl
      right_inv := fun _ ↦ rfl }

theorem triple_pair (u v : R3) : dot (triple u) (triple v) = inner ℝ u v := by
  change u 0 * v 0 + u 1 * v 1 + u 2 * v 2 = _
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [mul_comm]

def readPoint (p : Sphere2) : Vec := triple p.val

theorem readPoint_unit (p : Sphere2) : dot (readPoint p) (readPoint p) = 1 := by
  rw [readPoint, triple_pair, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere p, one_pow]

local instance : Fact (Module.finrank ℝ R3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩

private def poleCoordinates (p : Sphere2) : (ℝ ∙ ((-p).val : R3))ᗮ ≃ₗᵢ[ℝ] R2 :=
  (OrthonormalBasis.fromOrthogonalSpanSingleton 2 (ne_zero_of_mem_unit_sphere (-p))).repr

/-- Embed the inverse chart's orthonormal coordinates into the ambient triple. -/
def sphereFrame (p : Sphere2) : R2 →L[ℝ] Vec :=
  triple.toContinuousLinearMap.comp
    ((ℝ ∙ ((-p).val : R3))ᗮ.subtypeL.comp
      (poleCoordinates p).symm.toContinuousLinearEquiv.toContinuousLinearMap)

theorem sphereFrame_injective (p : Sphere2) : Function.Injective (sphereFrame p) :=
  triple.injective.comp (Subtype.val_injective.comp (poleCoordinates p).symm.injective)

theorem sphereFrame_tangent (p : Sphere2) (v : R2) :
    dot (readPoint p) (sphereFrame p v) = 0 := by
  let w := (poleCoordinates p).symm v
  change dot (triple p.val) (triple (w : R3)) = 0
  rw [triple_pair]
  have h := Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.property
  simpa using h

theorem sphere_chart (p : Sphere2) (v : R2) :
    readPoint ((chartAt R2 p).symm v) = chart3 (readPoint p) (sphereFrame p v) := by
  let w : R3 := (poleCoordinates p).symm v
  have h := stereographic'_symm_apply (-p) v
  change ((stereographic' 2 (-p)).symm v).val =
    (‖w‖ ^ 2 + 4)⁻¹ • (4 : ℝ) • w + (‖w‖ ^ 2 + 4)⁻¹ • (‖w‖ ^ 2 - 4) • (-p.val) at h
  change triple ((stereographic' 2 (-p)).symm v).val = chart3 (triple p.val) (triple w)
  rw [h, chart3, triple_pair, real_inner_self_eq_norm_sq]
  simp only [map_add, map_smul, map_neg]
  have h₁ : ‖w‖ ^ 2 + 4 ≠ 0 := by positivity
  have h₂ : 1 + ‖w‖ ^ 2 / 4 ≠ 0 := by positivity
  match_scalars <;> field_simp [h₁, h₂] <;> ring

end Hopf.Ambient.Article
