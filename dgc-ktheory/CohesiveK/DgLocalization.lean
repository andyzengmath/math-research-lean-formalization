module

public import CohesiveK.DgEquivalence
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.CategoryTheory.Localization.LocalizerMorphism

/-!
# Morita comparison by restriction

Use the actual quasi-isomorphisms of the value complexes. Each component
of a map of right dg modules is a retract in the arrow category of its
component on the chosen larger object. Thus restriction also reflects
the maps to be inverted.
-/

@[expose] public section

noncomputable section

namespace CohesiveK.Dga.Presheaf

open CategoryTheory

universe w u v a b

variable {k : Type u} [Field k] {A : Type v} [Ring A] [Algebra k A]
  {B : Dga k A} {I : Type a} {J : Type b} {C : I → Space B} {ι : J → I}
  {F G : Presheaf.{w} C}

/-- The maps inverted in the derived category of right dg modules. -/
def weak (C : I → Space B) : MorphismProperty (Presheaf.{w} C) :=
  ⨅ X, (HomologicalComplex.quasiIso _ _).inverseImage (evaluation C X)

theorem weak_iff (η : F ⟶ G) : weak C η ↔ ∀ X, QuasiIso (η.app X) := by
  simp only [weak, MorphismProperty.iInf_iff]
  rfl

instance (C : I → Space B) : (weak.{w} C).RespectsIso := by
  unfold weak
  infer_instance

/-- A split pair of cochain maps on both endpoints, compatible with η. -/
def componentRetract (η : F ⟶ G) {X Y : I} (r : Space.Split (C X) (C Y)) :
    RetractArrow (η.app X) (η.app Y) where
  i := Arrow.homMk (F.pull r.pr) (G.pull r.pr) (pull_natural η r.pr)
  r := Arrow.homMk (F.pull r.inc) (G.pull r.inc) (pull_natural η r.inc)
  retract := Arrow.hom_ext _ _ (F.pull_split r) (G.pull_split r)

theorem weak_restrict (ι : J → I) (η : F ⟶ G) (h : weak C η) :
    weak (C ∘ ι) ((restriction C ι).map η) :=
  (weak_iff _).mpr fun Y ↦ (weak_iff η).mp h (ι Y)

def localizer (C : I → Space B) (ι : J → I) :
    LocalizerMorphism (weak.{w} C) (weak.{w} (C ∘ ι)) where
  functor := restriction C ι
  map _ _ := weak_restrict ι

/-- The derived category, using Mathlib's localization construction. -/
abbrev Derived (C : I → Space B) := (weak.{w} C).Localization

def derivedRestriction (C : I → Space B) (ι : J → I) :
    Derived.{w} C ⥤ Derived.{w} (C ∘ ι) :=
  (localizer C ι).localizedFunctor (weak C).Q (weak (C ∘ ι)).Q

/-- The induced functor agrees with ordinary restriction on the localization maps. -/
def restrictionIso (C : I → Space B) (ι : J → I) :
    restriction.{w} C ι ⋙ (weak (C ∘ ι)).Q ≅ (weak C).Q ⋙ derivedRestriction C ι :=
  (localizer C ι).catCommSq (weak C).Q (weak (C ∘ ι)).Q |>.iso

namespace Cover

variable (R : Cover C ι)

include R in
theorem reflects_weak (η : F ⟶ G) (h : weak (C ∘ ι) ((restriction C ι).map η)) : weak C η := by
  apply (weak_iff η).mpr
  intro X
  have : QuasiIso (η.app (ι (R.pick X))) := (weak_iff _).mp h (R.pick X)
  exact quasiIso_of_retractArrow (componentRetract η (R.split X))

include R in
theorem localized : (localizer.{w} C ι).IsLocalizedEquivalence := by
  have : (localizer.{w} C ι).functor.IsEquivalence := R.equivalence
  have : (localizer.{w} C ι).IsInduced := by
    constructor
    ext F G η
    exact ⟨R.reflects_weak η, weak_restrict ι η⟩
  exact LocalizerMorphism.isLocalizedEquivalence_of_isInduced _

include R in
theorem derived_equivalence : (derivedRestriction.{w} C ι).IsEquivalence := by
  have : (localizer.{w} C ι).IsLocalizedEquivalence := R.localized
  unfold derivedRestriction
  infer_instance

end Cover

end CohesiveK.Dga.Presheaf
