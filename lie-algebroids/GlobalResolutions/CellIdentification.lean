module

public import GlobalResolutions.AnchoredDiagram

@[expose] public section

/-!
# Identifying the underlying simplicial diagram of polynomial cells

The cell pullback squares give the comparison in each degree. Compatibility
with the simplex operators makes the comparison simplicial, and naturality
of the inclusions makes it natural in the strict object.
-/

open CategoryTheory CategoryTheory.Limits Opposite
open GlobalResolutions.Relative
open scoped Simplicial

noncomputable section

universe u

namespace GlobalResolutions.Poly

variable {C : Type u} [Category.{0} C] {T : ChainComplex (ModuleCat.{0} ℝ) ℤ}

/-- Pullback squares for the cells of a strict diagram, compatible with
all the simplex operators. -/
structure CellData (S : C ⥤ ChainComplex (ModuleCat.{0} ℝ) ℤ)
    (ρ : S ⟶ (Functor.const C).obj T) (D : C ⥤ SimplicialObject C) where
  square : ∀ n, AnchorSquare S ρ (Frame.evalCell D n) (tensorBy (simplexForms.obj (op ⦋n⦌)))
    ((tensorUnitMap (unit ⦋n⦌)).app T)
  compatible : ∀ X {m k : SimplexCategoryᵒᵖ} (θ : m ⟶ k),
    S.map ((D.obj X).map θ) ≫ (square k.unop.len).incl.app X =
      (square m.unop.len).incl.app X ≫ (tensorRestriction (simplexForms.map θ)).app (S.obj X)

namespace CellData

variable {S : C ⥤ ChainComplex (ModuleCat.{0} ℝ) ℤ} {ρ : S ⟶ (Functor.const C).obj T}
  {D : C ⥤ SimplicialObject C} (h : CellData S ρ D)

/-- Compare the two pullbacks in degree `m`, preserving the anchor. -/
def component (X : C) (m : SimplexCategoryᵒᵖ) :
    (Over.lift S ρ).obj ((D.obj X).obj m) ≅ ((diagram T).obj ((Over.lift S ρ).obj X)).obj m :=
  let a := (h.square m.unop.len).square X
  let b := (OverCotensor.square (tensorBy (simplexForms.obj m))
    ((tensorUnitMap (unit m.unop)).app T)).square ((Over.lift S ρ).obj X)
  Over.isoMk (a.isoIsPullback _ _ b) (a.isoIsPullback_hom_snd _ _ b)

theorem component_hom_incl (X : C) (m : SimplexCategoryᵒᵖ) :
    (Over.forget T).map (h.component X m).hom ≫
      (OverCotensor.square (tensorBy (simplexForms.obj m))
        ((tensorUnitMap (unit m.unop)).app T)).incl.app ((Over.lift S ρ).obj X) =
      (h.square m.unop.len).incl.app X :=
  ((h.square m.unop.len).square X).isoIsPullback_hom_fst _ _
    ((OverCotensor.square (tensorBy (simplexForms.obj m))
      ((tensorUnitMap (unit m.unop)).app T)).square ((Over.lift S ρ).obj X))

/-- Applying the anchor functor to the strict simplicial diagram gives
the simplicial polynomial cotensor in the slice over `T`. -/
def iso :
    D ⋙ (SimplicialObject.whiskering C (Over T)).obj (Over.lift S ρ) ≅
      Over.lift S ρ ⋙ diagram T := by
  refine NatIso.ofComponents (fun X => NatIso.ofComponents (h.component X) ?_) ?_
  · intro m k θ
    change (Over.lift S ρ).map ((D.obj X).map θ) ≫ (h.component X k).hom =
      (h.component X m).hom ≫ ((diagram T).obj ((Over.lift S ρ).obj X)).map θ
    apply OverCotensor.hom_ext (T := T) (F := tensorBy (simplexForms.obj k))
      (e := (tensorUnitMap (unit k.unop)).app T) (Y := (Over.lift S ρ).obj X)
    erw [Functor.map_comp, Category.assoc, h.component_hom_incl, Functor.map_comp,
      Category.assoc, diagram_map_incl, ← Category.assoc, h.component_hom_incl]
    exact h.compatible X θ
  · intro X Y f
    apply NatTrans.ext
    funext m
    change (Over.lift S ρ).map ((D.map f).app m) ≫ (h.component Y m).hom =
      (h.component X m).hom ≫ ((diagram T).map ((Over.lift S ρ).map f)).app m
    apply OverCotensor.hom_ext (T := T) (F := tensorBy (simplexForms.obj m))
      (e := (tensorUnitMap (unit m.unop)).app T) (Y := (Over.lift S ρ).obj Y)
    let sq := OverCotensor.square (tensorBy (simplexForms.obj m))
      ((tensorUnitMap (unit m.unop)).app T)
    erw [Functor.map_comp, Category.assoc, h.component_hom_incl, Functor.map_comp,
      Category.assoc, sq.incl.naturality ((Over.lift S ρ).map f), ← Category.assoc,
      h.component_hom_incl]
    exact (h.square m.unop.len).incl.naturality f

/-- The comparison identifies the tensor projection with the given inclusion. -/
@[reassoc]
theorem iso_hom_incl (X : C) (m : SimplexCategoryᵒᵖ) :
    (Over.forget T).map ((h.iso.hom.app X).app m) ≫
      (OverCotensor.square (tensorBy (simplexForms.obj m))
        ((tensorUnitMap (unit m.unop)).app T)).incl.app ((Over.lift S ρ).obj X) =
      (h.square m.unop.len).incl.app X :=
  h.component_hom_incl X m

end CellData

end GlobalResolutions.Poly
