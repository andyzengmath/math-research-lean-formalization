module

public import CohesiveK.FreeGenerator
public import CohesiveK.HomTest
public import CohesiveK.TestLocalization

/-!
# The ordinary localization comparison in Section 2.4

Import `CohesiveK.SecondKind` for the algebraic part of the proof of
Theorem I of *Topological K-theory of cohesive modules*.

The one-object presentation of right dg A-modules uses the regular
right module. `Dga.endIso`, `Dga.end_mul` and `Dga.end_d` identify its
endomorphism dg algebra. `Dga.RightAction.asModule`, `Dga.DgModule.action`
and `Dga.DgModule.map_iff` give the description by actual actions on
unbounded complexes and A-linear cochain maps.

* `Dga.secondWeak_iff` tests every free twist. `Presheaf.Test.maps_iff`,
  `atVector_d` and `atVector_post` give the graded A-linear maps,
  differential and postcomposition in these tests.
* `Dga.testEquivalence` gives evaluation and the Hom test functor on
  dg modules. It uses finite homogeneous coordinates for the unit.
* `Dga.secondKindEquivalence` is the resulting equivalence between
  the two ordinary localizations, with both functors specified.
* `Dga.cohesiveSecondKind` composes with the Morita comparison of
  Proposition 2.3. `Dga.regularImage` identifies the image of the
  rank-one representable with the regular right dg module.

The enhancement, compact generation, passage to perfect objects and
spectral topological K-theory require further constructions.
-/

@[expose] public section

noncomputable section

namespace CohesiveK.Dga

open CategoryTheory Presheaf

universe u v

variable {k : Type u} [Field k] {A : Type v} [Ring A] [Algebra k A] (B : Dga k A)

/-- The maps tested by Hom from every finite free twist. -/
abbrev secondWeak : MorphismProperty B.DgModule := Test.tested B.twists B.rankOne

theorem secondWeak_iff {M N : B.DgModule} (p : M ⟶ N) :
    B.secondWeak p ↔ ∀ T : B.Twisted, QuasiIso (Test.postChain p (B.twists T)) :=
  Test.tested_iff B.twists p

/-- The ordinary localization of right dg A-modules of §2.4. -/
abbrev SecondKind := B.secondWeak.Localization

/-- Evaluation is left adjoint to the Hom tests, with invertible unit and counit. -/
def testEquivalence : Presheaf.{v} B.twists ≌ B.DgModule :=
  Test.equivalence (Twisted.unit B) B.rankOne_generates

theorem tests_detect {P Q : Presheaf.{v} B.twists} (p : P ⟶ Q) :
    B.secondWeak (B.testEquivalence.functor.map p) ↔ ∀ T, QuasiIso (p.app T) :=
  (Test.detect B.twists (Twisted.unit B) B.rankOne_generates p).trans (weak_iff p)

/-- D(T_A) ≃ D_c^II(A) at the level of ordinary localizations. -/
def secondKindEquivalence : Derived.{v} B.twists ≌ B.SecondKind :=
  Test.localized B.twists (Twisted.unit B) B.rankOne_generates

def evalSquare :
    (weak B.twists).Q ⋙ B.secondKindEquivalence.functor ≅
      B.testEquivalence.functor ⋙ B.secondWeak.Q :=
  Test.evalIso B.twists (Twisted.unit B) B.rankOne_generates

def homSquare :
    B.secondWeak.Q ⋙ B.secondKindEquivalence.inverse ≅
      Test.phi B.twists B.rankOne ⋙ (weak B.twists).Q :=
  Test.phiIso B.twists (Twisted.unit B)

/-- The derived category of right dg modules over the cohesive category. -/
def cohesiveSecondKind : Derived.{v} B.cohesive ≌ B.SecondKind :=
  B.moritaEquivalence.trans B.secondKindEquivalence

/-- A representable of a free twist goes to that twist, viewed as a right A-module. -/
def twistImage (T : B.Twisted) :
    B.secondKindEquivalence.functor.obj
        ((weak B.twists).Q.obj (representable B.twists (B.twists T))) ≅
      B.secondWeak.Q.obj (B.twists T).asModule :=
  Test.imageOfRepresentable B.twists (Twisted.unit B) B.rankOne_generates (B.twists T)

/-- The same statement for every cohesive representable through Proposition 2.3. -/
def cohesiveImage (E : B.Framed) :
    B.cohesiveSecondKind.functor.obj
        ((weak B.cohesive).Q.obj (representable B.cohesive (B.cohesive E))) ≅
      B.secondWeak.Q.obj (B.cohesive E).asModule :=
  B.secondKindEquivalence.functor.mapIso
      (derivedRepresentableIso B.cohesive B.inclusion (B.cohesive E)) ≪≫
    Test.imageOfRepresentable B.twists (Twisted.unit B) B.rankOne_generates (B.cohesive E)

/-- In particular, the rank-one representable maps to the regular right module. -/
def regularImage :
    B.cohesiveSecondKind.functor.obj
        ((weak B.cohesive).Q.obj (representable B.cohesive B.rankOne)) ≅
      B.secondWeak.Q.obj B.rankOne.asModule :=
  B.cohesiveImage (B.inclusion (Twisted.unit B))

end CohesiveK.Dga
