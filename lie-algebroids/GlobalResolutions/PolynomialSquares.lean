module

public import GlobalResolutions.AnchoredMatching
public import GlobalResolutions.OverTransport
public import GlobalResolutions.PolynomialComparison

@[expose] public section

/-!
# The two polynomial pullback squares

Isomorphisms of the two underlying slice functors identify the strict
projection squares. Their compatibility with restriction implies the
equation on the tensor projections.
-/

open CategoryTheory CategoryTheory.Limits Opposite
open GlobalResolutions.Relative
open scoped Simplicial

noncomputable section

namespace GlobalResolutions.Poly

variable {C : Type*} [Category* C] {Q : C} {T : ChainComplex (ModuleCat.{0} ℝ) ℤ}

/-- The two squares can be read from compatible identifications in the slice. -/
def squaresOfIso (U : C ⥤ Over T) (F : Frame Q)
    (i : ∀ n, F.cell n ⋙ U ≅ U ⋙ cell T n)
    (j : ∀ n, F.matching n ⋙ U ≅ U ⋙ boundary T n)
    (comm : ∀ n X, U.map ((F.restrict n).app X) ≫ (j n).hom.app X =
      (i n).hom.app X ≫ (toBoundary T n).app (U.obj X)) :
    Squares (U ⋙ Over.forget T) (OverCotensor.anchorOf U) F where
  cell n := OverCotensor.squareOfIso U (i n)
  matching n := OverCotensor.squareOfIso U (j n)
  compatible n X :=
    OverCotensor.compatibleOfIso U (i n) (j n) (tensorRestriction (restriction n))
      (F.restrict n) (toBoundary T n)
      (OverCotensor.restrictionModel T (unit ⦋n⦌) (restriction n)).compatible X (comm n X)

end GlobalResolutions.Poly
