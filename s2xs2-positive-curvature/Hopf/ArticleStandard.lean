import Hopf.ArticleProduct
import Hopf.ArticleWindow

/-!
# Positive curvature in the standard atlas of the product of two-spheres
-/

noncomputable section
open Filter Set
open scoped ContDiff Topology

namespace Hopf.Ambient.Article

open Cheeger Cheeger.Parametric Deformation

open Normal (Space)
open scoped Manifold

/-- Pull back a field of ambient bilinear forms along Mathlib's inverse product
chart. Its differential supplies the two tangent vectors at each chart point. -/
def standardPullback (G : ProductSphere → Form) (p : ProductSphere) (D : Coordinates) :
    Normal.Tensor := fun z ↦
  let X := standardChart p D
  let dX := fderiv ℝ (readProduct ∘ X) z
  (G (X z)).bilinearComp dX dX

theorem standardPullback_eq (A : E → Form) (p : ProductSphere) (D : Coordinates) :
    ∃ B : TangentBasis (readProduct p),
      readProduct ∘ standardChart p D = localPoint B ∧
      standardPullback (A ∘ readProduct) p D = chartForm A B := by
  obtain ⟨B,hB⟩ := product_chart p D
  refine ⟨B,hB,?_⟩
  funext z
  unfold standardPullback chartForm
  dsimp only [Function.comp_apply]
  rw [hB,show readProduct (standardChart p D z) = localPoint B z from congrFun hB z]

/-- Positivity is tested on all coordinate planes in every inverse product chart.
The model has four real coordinates, with arbitrary linear identification. -/
def StandardPositive (G : ProductSphere → Form) : Prop :=
  Nonempty Coordinates ∧
    ∀ p : ProductSphere, (chartAt (ModelProd R2 R2) p).target = univ ∧
      ∀ D : Coordinates, PositiveChart (standardPullback G p D)

theorem PositiveMetric.standard {A : E → Form} (h : PositiveMetric A) :
    StandardPositive (A ∘ readProduct) := by
  refine ⟨coordinates_exist,fun p ↦ ⟨product_target p,fun D ↦ ?_⟩⟩
  obtain ⟨B,_,he⟩ := standardPullback_eq A p D
  rw [he]
  exact (h.2 _ (readProduct_unit p)).2 B

/-- A positive-curvature metric on the standard smooth product. A single field of
forms induces the chart metrics. We can take the fifth-power path at one positive time. -/
theorem positive_sphere_product :
    ∃ G : ProductSphere → Form, (∃ t : ℝ, 0 < t ∧ G = gForm t (t^5) ∘ readProduct) ∧
      Nonempty Coordinates ∧
      ∀ (p : ProductSphere) (D : Coordinates),
        let A := standardPullback G p D
        ContDiff ℝ ∞ A ∧
        (∀ z, Normal.sym (A z) ∧ ∀ u, u ≠ 0 → 0 < A z u u) ∧
        ∀ z u v, LinearIndependent ℝ ![u,v] →
          0 < A z (Normal.riemann A z u v v) u / Normal.gram (A z) u v := by
  obtain ⟨t,A,ht,he,hA,_⟩ := positive_product
  exact ⟨A ∘ readProduct,⟨t,ht,congrArg (· ∘ readProduct) he⟩,
    hA.standard.1,fun p D ↦ (hA.standard.2 p).2 D⟩

end Hopf.Ambient.Article
