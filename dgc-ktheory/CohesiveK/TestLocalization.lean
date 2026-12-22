module

public import CohesiveK.EvaluationEquivalence

/-!
# Localization at maps detected by the Hom tests

On the one-object side a map is inverted when every Hom test is a
quasi-isomorphism. The unit identifies this condition on an evaluated
map with objectwise quasi-isomorphism on the entire test family.
-/

@[expose] public section

noncomputable section

namespace CohesiveK.Dga.Presheaf

open CategoryTheory

universe w u v a

variable {k : Type u} [Field k] {A : Type v} [Ring A] [Algebra k A]
  {B : Dga k A} {U X Y Z : Space B} {I : Type a} {i j l m n : ℤ}

namespace Test

open CategoryTheory.Functor

variable (C : I → Space B) (G : I)

/-- Weak equivalences on the generator side, as in the display of §2.4. -/
def tested (U : Space B) : MorphismProperty (Single.{v} U) :=
  (weak C).inverseImage (phi C U)

theorem tested_iff {M N : Single.{v} U} (p : M ⟶ N) :
    tested C U p ↔ ∀ T, QuasiIso (postChain p (C T)) :=
  weak_iff ((phi C U).map p)

theorem detect (h : Generates C G) {P Q : Presheaf.{v} C} (p : P ⟶ Q) :
    tested C (C G) ((atObject C G).map p) ↔ weak C p := by
  let e := unitIso G h
  let i : Arrow.mk p ≅ Arrow.mk ((phi C (C G)).map ((atObject C G).map p)) :=
    Arrow.isoMk (e.app P) (e.app Q) (e.hom.naturality p).symm
  exact ((weak C).arrow_mk_iso_iff i).symm

theorem invertsPhi : (tested C (C G)).IsInvertedBy (phi C (C G) ⋙ (weak C).Q) :=
  fun _ _ p hp ↦ Localization.inverts (weak C).Q (weak C) ((phi C (C G)).map p) hp

theorem invertsEval (h : Generates C G) :
    (weak.{v} C).IsInvertedBy (atObject C G ⋙ (tested C (C G)).Q) :=
  fun _ _ p hp ↦ Localization.inverts (tested C (C G)).Q (tested C (C G))
    ((atObject C G).map p) ((detect C G h p).mpr hp)

abbrev derivedPhi : (tested C (C G)).Localization ⥤ Derived.{v} C :=
  Localization.lift _ (invertsPhi C G) (tested C (C G)).Q

abbrev derivedEval (h : Generates C G) : Derived.{v} C ⥤ (tested C (C G)).Localization :=
  Localization.lift _ (invertsEval C G h) (weak C).Q

def phiIso : (tested C (C G)).Q ⋙ derivedPhi C G ≅ phi C (C G) ⋙ (weak C).Q :=
  Localization.fac _ (invertsPhi C G) _

def evalIso (h : Generates C G) :
    (weak C).Q ⋙ derivedEval C G h ≅ atObject C G ⋙ (tested C (C G)).Q :=
  Localization.fac _ (invertsEval C G h) _

/-- Both functors of the localized equivalence are the specified lifts. -/
def localized (h : Generates C G) : Derived.{v} C ≌ (tested C (C G)).Localization :=
  Localization.equivalence (weak C).Q (weak C) (tested C (C G)).Q (tested C (C G))
    (atObject C G ⋙ (tested C (C G)).Q) (derivedEval C G h)
    (phi C (C G) ⋙ (weak C).Q) (derivedPhi C G)
    (associator _ _ _ ≪≫ isoWhiskerLeft _ (phiIso C G) ≪≫ (associator _ _ _).symm ≪≫
      isoWhiskerRight (unitIso G h).symm _ ≪≫ leftUnitor _)
    (associator _ _ _ ≪≫ isoWhiskerLeft _ (evalIso C G h) ≪≫ (associator _ _ _).symm ≪≫
      isoWhiskerRight (counitIso G) _ ≪≫ leftUnitor _)

/-- Evaluation takes the representable of T to the module Hom(G,T). -/
def imageOfRepresentable (h : Generates C G) (T : Space B) :
    (localized C G h).functor.obj ((weak C).Q.obj (representable C T)) ≅
      (tested C (C G)).Q.obj (representable (fun _ : Unit ↦ C G) T) :=
  (evalIso C G h).app (representable C T)

end Test

end CohesiveK.Dga.Presheaf
