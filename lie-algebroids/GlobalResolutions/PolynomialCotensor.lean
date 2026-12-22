module

public import GlobalResolutions.PolynomialBoundary
public import GlobalResolutions.PolynomialUnit
public import GlobalResolutions.SliceTensor

@[expose] public section

/-!
# Polynomial cotensors of anchored complexes

The full boundary restriction of forms supplies the comparison of two
constant-anchor tensor products. The matching coefficient is the limit
over the boundary simplices, even when the boundary is disconnected.
-/

open CategoryTheory CategoryTheory.Limits Opposite
open GlobalResolutions.Relative
open scoped Simplicial

noncomputable section

namespace GlobalResolutions.Poly

variable (T : ChainComplex (ModuleCat.{0} ℝ) ℤ)

/-- Section 3's cell construction on underlying complexes over T. -/
abbrev cell (n : ℕ) : Over T ⥤ Over T :=
  OverCotensor.cotensor T (unit ⦋n⦌)

/-- The boundary uses the restriction of the same constant cycle. -/
abbrev boundary (n : ℕ) : Over T ⥤ Over T :=
  OverCotensor.cotensor T (unit ⦋n⦌ ≫ restriction n)

def toBoundary (n : ℕ) : cell T n ⟶ boundary T n :=
  OverCotensor.restriction T (unit ⦋n⦌) (restriction n)

/-- The chain-level relative comparison of Theorem 5.2. -/
theorem relative (n : ℕ) {X Y : Over T} (p : X ⟶ Y)
    (hp : trivialFibrations (Over.forget T) p) :
    trivialFibrations (Over.forget T) (corner (toBoundary T n) p) :=
  OverCotensor.relative T (unit ⦋n⦌) p hp (restriction n)

/-- A single anchored chain map fills both prescribed restrictions. -/
theorem lift (n : ℕ) {Q X Y : Over T} (p : X ⟶ Y)
    (hp : trivialFibrations (Over.forget T) p)
    (b : Q ⟶ (boundary T n).obj X) (c : Q ⟶ (cell T n).obj Y)
    (comm : b ≫ (boundary T n).map p = c ≫ (toBoundary T n).app Y) :
    ∃ l : Q ⟶ (cell T n).obj X, l ≫ (toBoundary T n).app X = b ∧
      l ≫ (cell T n).map p = c :=
  OverCotensor.lift T (unit ⦋n⦌) p hp (restriction n) b c comm

/-- The empty boundary keeps precisely the anchor component. -/
def empty (X : Over T) : IsTerminal ((boundary T 0).obj X) :=
  OverCotensor.emptyTerminal T _ X boundary_zero

variable (Z : Over T) (hZ : ∀ i : ℤ, i ≠ 0 → IsZero (Z.left.X i))
  (hT : ∀ i : ℤ, i ≠ 0 → IsZero (T.X i)) (hinj : Mono (Z.hom.f 0))

/-- Lemma 5.1 in the slice of chain complexes with actual simplex forms. -/
def constantCell (n : ℕ) (i : Fin (n + 1)) : Z ≅ (cell T n).obj Z :=
  OverCotensor.constantIso T (unit ⦋n⦌) Z (vertex n i) (unit_vertex n i) hZ hT hinj

/-- The same isomorphism holds for every nonempty boundary, in particular
for the two vertices of the interval with one common anchor. -/
def constantBoundary (n : ℕ) (i : Fin (n + 2)) : Z ≅ (boundary T (n + 1)).obj Z :=
  OverCotensor.constantIso T (unit ⦋n + 1⦌ ≫ restriction (n + 1)) Z
    (boundaryVertex n i ≫ vertex 0 0)
    (by rw [Category.assoc, boundaryVertex_unit_assoc, unit_vertex]) hZ hT hinj

end GlobalResolutions.Poly
