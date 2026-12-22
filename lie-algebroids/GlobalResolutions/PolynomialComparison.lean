module

public import GlobalResolutions.PolynomialBoundary
public import GlobalResolutions.RingComparison

@[expose] public section

/-!
# The strict comparison with the real polynomial parameter complexes

The two strict tensor pullbacks and compatibility are geometric data.
The extension of the polynomial forms is proved in all dimensions.
-/

open CategoryTheory CategoryTheory.SimplicialCategory CategoryTheory.Limits Opposite
open GlobalResolutions.Relative
open scoped Simplicial

noncomputable section

universe v w t z

namespace GlobalResolutions.Poly

variable {C : Type v} [Category.{w} C] {T : ChainComplex (ModuleCat.{0} ℝ) ℤ}

/-- A strict frame has the prescribed underlying polynomial parameters
if its two projections form these natural pullback squares. -/
structure Squares (S : C ⥤ ChainComplex (ModuleCat.{0} ℝ) ℤ)
    (ρ : S ⟶ (Functor.const C).obj T) {Q : C} (D : Frame.{v, w, t} Q) where
  cell : ∀ n, AnchorSquare S ρ (D.cell n) (tensorBy (simplexForms.obj (op ⦋n⦌)))
    ((tensorUnitMap (unit ⦋n⦌)).app T)
  matching : ∀ n, AnchorSquare S ρ (D.matching n) (tensorBy (boundaryForms n))
    ((tensorUnitMap (unit ⦋n⦌ ≫ restriction n)).app T)
  compatible : ∀ n X, S.map ((D.restrict n).app X) ≫ (matching n).incl.app X =
    (cell n).incl.app X ≫ (tensorRestriction (restriction n)).app (S.obj X)

/-- Use the same restriction that arises from the limit over all boundary simplices. -/
def Squares.model {S : C ⥤ ChainComplex (ModuleCat.{0} ℝ) ℤ}
    {ρ : S ⟶ (Functor.const C).obj T} {Q : C} {D : Frame Q}
    (sq : Squares S ρ D) (n : ℕ) : Restriction S ρ (D.restrict n) where
  cellForms := simplexForms.obj (op ⦋n⦌)
  boundaryForms := boundaryForms n
  unit := unit ⦋n⦌
  restrict := restriction n
  cell := sq.cell n
  matching := sq.matching n
  compatible := sq.compatible n

variable [HasPullbacks C] {A : Type} [CommRing A] [Algebra ℝ A]
  {R : Type z} [Category.{t} R] [SimplicialCategory R]

/-- Comparison of resolutions in a strict presentation of the real
polynomial mapping spaces, conditional on the geometric squares,
corepresentation and strict cofibrancy. -/
theorem polynomial_resolutions [Nonempty R]
    (sections : C ⥤ ChainComplex (ModuleCat.{0} A) ℤ)
    [sections.Faithful] [PreservesLimitsOfShape WalkingCospan sections]
    (T : ChainComplex (ModuleCat.{0} ℝ) ℤ)
    (ρ : forgetToField ℝ sections ⟶ (Functor.const C).obj T) (Z : C)
    (hT : ∀ i : ℤ, i ≠ 0 → IsZero (T.X i))
    (hZ : ∀ i : ℤ, i ≠ 0 → IsZero ((sections.obj Z).X i))
    (hinj : Mono ((ρ.app Z).f 0))
    (Q objects : R → C) (frames : ∀ X, Frame.{v, w, t} (Q X))
    (a : ∀ X, Q X ⟶ Z) (p : ∀ X, objects X ⟶ Z) (hp : ∀ X, QuasiIso (sections.map (p X)))
    (model : ∀ X Y, sHom X Y ≅ (frames X).maps.obj (objects Y))
    (cofibrant : ∀ X, LiftsAgainst (Q X) (trivialFibrations sections))
    (squares : ∀ X, Squares (forgetToField ℝ sections) ρ (frames X)) :
    (∀ X Y (K : SSet.{t}) (f : K ⟶ sHom X Y),
      f ≫ (model X Y).hom ≫ (frames X).maps.map (p Y) =
        SSet.const ((frames X).vertex (a X))) ∧
    Coherent.LocalExtension R ∧
    (∀ X Y : R, ContractibleKan (sHom X Y)) ∧
    (∀ {X Y : R} (f : X ⟶ Y), HasInverseEdges f) ∧
    ContractibleKan (SimplicialNerve R) :=
  cotensor_resolutions_over_ring sections T ρ Z hT hZ hinj Q objects frames a p hp model
    cofibrant (fun X => (squares X).model) (fun _ n => restriction_epi n)

end GlobalResolutions.Poly
