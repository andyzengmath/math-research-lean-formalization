module

public import GlobalResolutions.Matching
public import Mathlib.CategoryTheory.Limits.Preserves.Limits

@[expose] public section

/-!
# Transfer of matching objects along a functor

A natural isomorphism of strict simplicial diagrams compares the cell functors
degree by degree. Preservation of the limits over a test simplicial set gives
the corresponding comparison on matching objects, compatible with restriction.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial

universe u v

namespace GlobalResolutions.Frame

variable {C : Type u} [Category.{0} C] {B : Type v} [Category.{0} B]

/-- The simplicial diagram commutes with `U` up to a natural isomorphism. -/
abbrev DiagramIso (U : C ⥤ B) (D : C ⥤ SimplicialObject C) (A : B ⥤ SimplicialObject B) :=
  D ⋙ (SimplicialObject.whiskering C B).obj U ≅ U ⋙ A

namespace DiagramIso

variable {D : C ⥤ SimplicialObject C} {A : B ⥤ SimplicialObject B}
  {U : C ⥤ B} (h : DiagramIso U D A)

/-- Evaluate the comparison of diagrams at the standard simplex. -/
def cell (n : ℕ) : evalCell D n ⋙ U ≅ U ⋙ evalCell A n :=
  Functor.isoWhiskerRight h ((evaluation SimplexCategoryᵒᵖ B).obj (op ⦋n⦌))

variable (K : SSet.{0}) [∀ X, HasLimit (testDiagram K (D.obj X))]
  [∀ X, HasLimit (testDiagram K (A.obj X))] [∀ X, PreservesLimit (testDiagram K (D.obj X)) U]

/-- Apply preservation to the source limit and compare the diagrams over the
category of elements of `K`. -/
def matchingAt (X : C) :
    U.obj (limit (testDiagram K (D.obj X))) ≅ limit (testDiagram K (A.obj (U.obj X))) :=
  preservesLimitIso U (testDiagram K (D.obj X)) ≪≫
    HasLimit.isoOfNatIso
      (show testDiagram K (D.obj X) ⋙ U ≅ testDiagram K (A.obj (U.obj X)) from
        Functor.isoWhiskerLeft (Functor.Elements.π K) (h.app X))

@[reassoc]
theorem matchingAt_π (X : C) (e : K.Elements) :
    (h.matchingAt K X).hom ≫ limit.π (testDiagram K (A.obj (U.obj X))) e =
      U.map (limit.π (testDiagram K (D.obj X)) e) ≫ (h.hom.app X).app e.obj := by
  rw [matchingAt, Iso.trans_hom, Category.assoc, HasLimit.isoOfNatIso_hom_π,
    ← Category.assoc, preservesLimitIso_hom_π]
  rfl

/-- The matching comparison is natural in the strict target. -/
def matching : matchingFor D K ⋙ U ≅ U ⋙ matchingFor A K := by
  refine NatIso.ofComponents (fun X => h.matchingAt K X) ?_
  intro X Y p
  change U.map ((matchingFor D K).map p) ≫ (h.matchingAt K Y).hom =
    (h.matchingAt K X).hom ≫ (matchingFor A K).map (U.map p)
  apply limit.hom_ext
  intro e
  rw [Category.assoc, Category.assoc, matchingAt_π, matchingFor_map_π,
    matchingAt_π_assoc, ← Category.assoc, ← U.map_comp, matchingFor_map_π,
    U.map_comp, Category.assoc]
  exact congrArg (fun f => U.map (limit.π (testDiagram K (D.obj X)) e) ≫ f)
    (NatTrans.congr_app (h.hom.naturality p) e.obj)

@[reassoc]
theorem matching_π (X : C) (e : K.Elements) :
    (h.matching K).hom.app X ≫ limit.π (testDiagram K (A.obj (U.obj X))) e =
      U.map (limit.π (testDiagram K (D.obj X)) e) ≫ (h.hom.app X).app e.obj :=
  h.matchingAt_π K X e

/-- Restriction along any map into the standard simplex respects the comparison. -/
@[reassoc]
theorem restrict (n : ℕ) (a : K ⟶ Δ[n]) (X : C) :
    U.map ((restrictAlong D K n a).app X) ≫ (h.matching K).hom.app X =
      (h.cell n).hom.app X ≫ (restrictAlong A K n a).app (U.obj X) := by
  change U.map (restrictAt K (D.obj X) n a) ≫ (h.matching K).hom.app X =
    (h.hom.app X).app (op ⦋n⦌) ≫ restrictAt K (A.obj (U.obj X)) n a
  apply limit.hom_ext
  intro e
  rw [Category.assoc, Category.assoc, matching_π, restrictAt_π,
    ← Category.assoc, ← U.map_comp, restrictAt_π]
  exact (h.hom.app X).naturality (SSet.stdSimplex.objEquiv (a.app e.obj e.val)).op

end DiagramIso

end GlobalResolutions.Frame
