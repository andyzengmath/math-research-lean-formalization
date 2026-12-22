module

public import GlobalResolutions.AnchoredDiagram
public import GlobalResolutions.AnchoredLimit
public import GlobalResolutions.EndpointLimit

@[expose] public section

/-!
# The two endpoints of an anchored polynomial interval

The boundary of the interval gives two copies of the anchored complex with
the same image in the base. The point isomorphism identifies each projection
with evaluation at the corresponding vertex.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial

namespace GlobalResolutions.Poly

variable {T : ChainComplex (ModuleCat.{0} ℝ) ℤ} (X : Over T)

/-- Evaluate a boundary family at vertex `i` and identify point cotensors with `X`. -/
def endpoint (i : Fin 2) : (boundary T 1).obj X ⟶ X :=
  (boundaryCone 1 X).π.app (Frame.endpointElement i) ≫ (cellZeroIso T).inv.app X

/-- Restricting the interval to its boundary and evaluating at an endpoint is
the simplicial operator for that vertex followed by the point identification. -/
@[reassoc]
theorem toBoundary_endpoint (i : Fin 2) :
    (toBoundary T 1).app X ≫ endpoint X i =
      ((diagram T).obj X).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op ≫
        (cellZeroIso T).inv.app X :=
  (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ (cellZeroIso T).inv.app X) (toBoundary_π 1 X (Frame.endpointElement i)))

/-- The two endpoints exhibit the underlying boundary as the pullback of the
anchor along itself, for an arbitrary anchored complex. -/
theorem endpoint_isPullback : IsPullback (endpoint X 0).left (endpoint X 1).left X.hom X.hom := by
  let A := (diagram T).obj X
  let c : LimitCone (Frame.testDiagram (∂Δ[1] : SSet.{0}) A) :=
    ⟨boundaryCone 1 X, boundaryConeIsLimit 1 X⟩
  have := HasLimit.mk c
  let point := ((cellZeroIso T).app X).symm
  have comp (i : Fin 2) : Frame.endpointProjection A i ≫ point.hom =
      (limit.isoLimitCone c).hom ≫ endpoint X i :=
    (congrArg (· ≫ point.hom) (limit.isoLimitCone_hom_π c (Frame.endpointElement i)).symm).trans
      (Category.assoc _ _ _)
  have w : (A.obj (op ⦋0⦌)).hom ≫ 𝟙 T = point.hom.left ≫ X.hom :=
    (Category.comp_id _).trans (Over.w point.hom).symm
  exact (Frame.endpointIsPullback A).of_iso
    ((Over.forget T).mapIso (limit.isoLimitCone c))
    ((Over.forget T).mapIso point) ((Over.forget T).mapIso point) (.refl T)
    (congrArg (Over.forget T).map (comp 0)) (congrArg (Over.forget T).map (comp 1)) w w

end GlobalResolutions.Poly
