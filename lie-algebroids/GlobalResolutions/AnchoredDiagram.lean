module

public import GlobalResolutions.PolynomialPoint

@[expose] public section

/-!
# The simplicial diagram of anchored polynomial cotensors

The simplex operators and the projections from the boundary both preserve
the constant cycle. Their composites can therefore be calculated on the
coefficient complexes before taking the pullback along the anchor.
-/

open CategoryTheory CategoryTheory.Limits Opposite
open GlobalResolutions.Relative
open scoped Simplicial

noncomputable section

namespace GlobalResolutions.Poly

variable (T : ChainComplex (ModuleCat.{0} ℝ) ℤ)

section Coefficients

variable {A B D : ChainComplex (ModuleCat.{0} ℝ) ℤ}
  {u : HomologicalComplex.tensorUnit (ModuleCat.{0} ℝ) (.down ℤ) ⟶ A}
  {v : HomologicalComplex.tensorUnit (ModuleCat.{0} ℝ) (.down ℤ) ⟶ B}
  {w : HomologicalComplex.tensorUnit (ModuleCat.{0} ℝ) (.down ℤ) ⟶ D}
  {f : A ⟶ B} {g : B ⟶ D} {r : A ⟶ D}

theorem tensorUnit_naturality (h : u ≫ f = v) :
    (tensorUnitMap u).app T ≫ (tensorRestriction f).app T = (tensorUnitMap v).app T :=
  NatTrans.congr_app ((tensorUnitMap_comp u f).trans (congrArg tensorUnitMap h)) T

theorem cotensor_restrict_comp (h : u ≫ f = v) (k : v ≫ g = w) (l : u ≫ r = w)
    (e : f ≫ g = r) :
    OverCotensor.restrict _ _ (tensorUnit_naturality T h) ≫
      OverCotensor.restrict _ _ (tensorUnit_naturality T k) =
      OverCotensor.restrict _ _ (tensorUnit_naturality T l) := by
  rw [OverCotensor.restrict_comp]
  congr 1
  rw [tensorRestriction_comp, e]

end Coefficients

/-- The simplicial object in the slice obtained by pulling back the polynomial
forms along all simplex operators, naturally in the anchored complex. -/
def diagram : Over T ⥤ SimplicialObject (Over T) :=
  CategoryTheory.Functor.flip
    { obj := fun m => cell T m.unop.len
      map := fun θ => OverCotensor.restrict _ _ (tensorUnit_naturality T (unit_natural θ.unop))
      map_id := by
        intro m
        refine Eq.trans ?_ (OverCotensor.restrict_id (tensorBy (simplexForms.obj m))
          ((tensorUnitMap (unit m.unop)).app T))
        congr 1
        exact (congrArg tensorRestriction (simplexForms.map_id m)).trans
          ((tensorBifunctor ℝ).map_id _)
      map_comp := fun θ φ =>
        (cotensor_restrict_comp T (unit_natural θ.unop) (unit_natural φ.unop)
          (unit_natural (θ ≫ φ).unop) (simplexForms.map_comp θ φ).symm).symm }

theorem evalCell_diagram (n : ℕ) : Frame.evalCell (diagram T) n = cell T n := rfl

variable {T}

@[reassoc]
theorem diagram_map_incl (X : Over T) {m k : SimplexCategoryᵒᵖ} (θ : m ⟶ k) :
    (Over.forget T).map (((diagram T).obj X).map θ) ≫
      (OverCotensor.square (tensorBy (simplexForms.obj k))
        ((tensorUnitMap (unit k.unop)).app T)).incl.app X =
      (OverCotensor.square (tensorBy (simplexForms.obj m))
        ((tensorUnitMap (unit m.unop)).app T)).incl.app X ≫
        (tensorRestriction (simplexForms.map θ)).app X.left :=
  OverCotensor.restrict_incl _ _ (tensorUnit_naturality T (unit_natural θ.unop)) X

variable (n : ℕ)

theorem boundary_unit_π (e : (∂Δ[n] : SSet.{0}).Elements) :
    (unit ⦋n⦌ ≫ restriction n) ≫
      limit.π (Frame.testDiagram (∂Δ[n] : SSet.{0}) simplexForms) e = unit e.obj.unop := by
  rw [Category.assoc, restriction, Frame.restrictAt_π]
  exact unit_natural _

/-- Projection of a boundary cotensor to every boundary simplex. -/
def boundaryCone (X : Over T) :
    Cone (Frame.testDiagram (∂Δ[n] : SSet.{0}) ((diagram T).obj X)) where
  pt := (boundary T n).obj X
  π :=
    { app := fun e =>
        (OverCotensor.restrict _ _ (tensorUnit_naturality T (boundary_unit_π n e))).app X
      naturality := by
        intro e e' f
        refine (Category.id_comp _).trans ?_
        exact (NatTrans.congr_app (cotensor_restrict_comp T (boundary_unit_π n e)
          (unit_natural f.hom.unop) (boundary_unit_π n e')
          (limit.w (Frame.testDiagram (∂Δ[n] : SSet.{0}) simplexForms) f)) X).symm }

@[reassoc]
theorem boundaryCone_π_incl (X : Over T) (e : (∂Δ[n] : SSet.{0}).Elements) :
    (Over.forget T).map ((boundaryCone n X).π.app e) ≫
      (OverCotensor.square (tensorBy (simplexForms.obj e.obj))
        ((tensorUnitMap (unit e.obj.unop)).app T)).incl.app X =
      (OverCotensor.square (tensorBy (boundaryForms n))
        ((tensorUnitMap (unit ⦋n⦌ ≫ restriction n)).app T)).incl.app X ≫
        (tensorRestriction (limit.π (Frame.testDiagram (∂Δ[n] : SSet.{0}) simplexForms) e)).app
          X.left :=
  OverCotensor.restrict_incl _ _ (tensorUnit_naturality T (boundary_unit_π n e)) X

@[reassoc]
theorem boundaryCone_naturality {X Y : Over T} (p : X ⟶ Y)
    (e : (∂Δ[n] : SSet.{0}).Elements) :
    (boundary T n).map p ≫ (boundaryCone n Y).π.app e =
      (boundaryCone n X).π.app e ≫ ((diagram T).map p).app e.obj :=
  (OverCotensor.restrict _ _ (tensorUnit_naturality T (boundary_unit_π n e))).naturality p

/-- The component on a boundary simplex agrees with direct restriction to it. -/
@[reassoc]
theorem toBoundary_π (X : Over T) (e : (∂Δ[n] : SSet.{0}).Elements) :
    (toBoundary T n).app X ≫ (boundaryCone n X).π.app e =
      ((diagram T).obj X).map (SSet.stdSimplex.objEquiv (∂Δ[n].ι.app e.obj e.val)).op :=
  NatTrans.congr_app (cotensor_restrict_comp T (rfl : unit ⦋n⦌ ≫ restriction n = _)
    (boundary_unit_π n e) (unit_natural (SSet.stdSimplex.objEquiv (∂Δ[n].ι.app e.obj e.val)))
    (Frame.restrictAt_π _ simplexForms n ∂Δ[n].ι e)) X

end GlobalResolutions.Poly
