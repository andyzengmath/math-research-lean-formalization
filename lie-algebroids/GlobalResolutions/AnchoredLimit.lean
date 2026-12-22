module

public import GlobalResolutions.AnchoredDiagram
public import GlobalResolutions.BoundaryIndex
public import GlobalResolutions.OverLimit
public import GlobalResolutions.TensorExact

@[expose] public section

/-!
# The polynomial matching limit over a common anchor

Tensoring preserves the boundary limit by finite reduction. Use this
twice, for the source and the target of the anchor, then apply the
pullback universal property in the slice.
-/

open CategoryTheory CategoryTheory.Limits Opposite
open GlobalResolutions.Relative
open scoped Simplicial

noncomputable section

namespace GlobalResolutions.Poly

variable {T : ChainComplex (ModuleCat.{0} ℝ) ℤ} (n : ℕ)

/-- The coefficient diagram on all simplices of the boundary. -/
abbrev formsDiagram := Frame.testDiagram (∂Δ[n] : SSet.{0}) simplexForms

/-- The tensor of the coefficient limit has the required projections. -/
def tensorLimit (Y : ChainComplex (ModuleCat.{0} ℝ) ℤ) :
    IsLimit (((tensorBifunctor ℝ).flip.obj Y).mapCone (limit.cone (formsDiagram n))) := by
  let F := (tensorBifunctor ℝ).flip.obj Y
  have := preserves_boundary n simplexForms F
  exact isLimitOfPreserves F (limit.isLimit (formsDiagram n))

/-- Forget the anchor component of each simplicial cell. -/
def tensorProjections (X : Over T) :
    Frame.testDiagram (∂Δ[n] : SSet.{0}) ((diagram T).obj X) ⋙ Over.forget T ⟶
      formsDiagram n ⋙ (tensorBifunctor ℝ).flip.obj X.left where
  app e := (OverCotensor.square (tensorBy (simplexForms.obj e.obj))
    ((tensorUnitMap (unit e.obj.unop)).app T)).incl.app X
  naturality _ _ f := diagram_map_incl X f.hom

/-- The actual boundary cotensor is a limit of the simplicial cells in
the slice, for arbitrary unbounded complexes and arbitrary anchor. -/
def boundaryConeIsLimit (X : Over T) : IsLimit (boundaryCone n X) := by
  let u := unit ⦋n⦌ ≫ restriction n
  let sq := OverCotensor.square (tensorBy (boundaryForms n)) ((tensorUnitMap u).app T)
  refine OverCotensor.isLimitOfPullbacks (tensorLimit n X.left) (tensorLimit n T)
    (boundaryCone n X) (tensorProjections n X) ((tensorBy (boundaryForms n)).map X.hom)
    ((tensorUnitMap u).app T) (sq.incl.app X) (sq.square X)
    (fun j => (tensorBy (simplexForms.obj j.obj)).map X.hom) ?_ ?_ (boundaryCone_π_incl n X)
  · intro j
    erw [tensorUnit_naturality T (boundary_unit_π n j)]
    exact (OverCotensor.square (tensorBy (simplexForms.obj j.obj))
      ((tensorUnitMap (unit j.obj.unop)).app T)).square X
  · intro j
    exact (tensorRestriction (limit.π (formsDiagram n) j)).naturality X.hom

end GlobalResolutions.Poly
