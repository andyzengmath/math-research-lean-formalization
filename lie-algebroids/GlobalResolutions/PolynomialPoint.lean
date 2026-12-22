module

public import GlobalResolutions.PolynomialCotensor
public import Mathlib.CategoryTheory.Comma.Arrow

@[expose] public section

/-!
# The polynomial cotensor of a point

The unit of the point complex is invertible. Its constant extension
identifies every anchored complex with its point cotensor in the slice.
The empty boundary then reduces the relative comparison to the given map.
-/

open CategoryTheory CategoryTheory.Limits Opposite
open GlobalResolutions.Relative
open scoped Simplicial

noncomputable section

namespace GlobalResolutions.Poly

variable (T : ChainComplex (ModuleCat.{0} ℝ) ℤ)

/-- Constant extension to a point is a natural isomorphism over the anchor. -/
def cellZeroIso : 𝟭 (Over T) ≅ cell T 0 := by
  let e := tensorUnitMap (unit ⦋0⦌)
  let F := tensorBy (simplexForms.obj (op ⦋0⦌))
  let sq := OverCotensor.square (T := T) F (e.app T)
  have he (D : ChainComplex (ModuleCat.{0} ℝ) ℤ) : IsIso (e.app D) :=
    ((HomologicalComplex.rightUnitor D).symm ≪≫
      ((tensorBifunctor ℝ).mapIso (asIso (unit ⦋0⦌))).app D).isIso_hom
  let component (X : Over T) : X ≅ (cell T 0).obj X := by
    have hinc : IsIso (sq.incl.app X) := (sq.square X).isIso_fst_of_isIso (he T)
    have hX := he ((Over.forget T).obj X)
    have hc : IsIso (sq.constantMap X) := IsIso.of_isIso_fac_right (sq.constantMap_incl X)
    let iso := asIso (sq.constantMap X)
    exact Over.isoMk iso (sq.constantMap_anchor X)
  refine NatIso.ofComponents component ?_
  intro X Y p
  apply OverCotensor.hom_ext (T := T) (F := F) (e := e.app T) (Y := Y)
  change ((Over.forget T).map p ≫ sq.constantMap Y) ≫ sq.incl.app Y =
    (sq.constantMap X ≫ (OverCotensor.functor (T := T) F (e.app T) ⋙ Over.forget T).map p) ≫
      sq.incl.app Y
  rw [Category.assoc, sq.constantMap_incl, Category.assoc, sq.incl.naturality,
    ← Category.assoc, sq.constantMap_incl]
  exact e.naturality ((Over.forget T).map p)

/-- The comparison over the empty boundary is the original arrow in the slice. -/
def zero_comparison {X Y : Over T} (p : X ⟶ Y) :
    Arrow.mk (corner (toBoundary T 0) p) ≅ Arrow.mk p := by
  have : IsIso (pullback.snd ((boundary T 0).map p) ((toBoundary T 0).app Y)) :=
    (IsPullback.of_hasPullback _ _).isIso_snd_of_isIso
      (isIso_of_isTerminal (empty T X) (empty T Y) _)
  let c := cellZeroIso T
  refine Arrow.isoMk' _ _ (c.app X).symm
    (asIso (pullback.snd ((boundary T 0).map p) ((toBoundary T 0).app Y)) ≪≫ (c.app Y).symm) ?_
  change c.inv.app X ≫ p = corner (toBoundary T 0) p ≫ pullback.snd _ _ ≫ c.inv.app Y
  rw [corner_snd_assoc]
  exact (c.inv.naturality p).symm

end GlobalResolutions.Poly
