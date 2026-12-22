module

public import CohesiveK.DgPresheaf

/-!
# Restriction to a family containing a closed summand presentation of every object

A natural map on the smaller family extends by composing on both sides
with the chosen retraction. Naturality for homogeneous maps proves that
this is the unique extension.
-/

@[expose] public section

noncomputable section

namespace CohesiveK.Dga.Presheaf

open CategoryTheory

universe w u v a b

variable {k : Type u} [Field k] {A : Type v} [Ring A] [Algebra k A]
  {B : Dga k A} {I : Type a} {J : Type b} {C : I → Space B}

abbrev restrict (F : Presheaf.{w} C) (ι : J → I) : Presheaf.{w} (C ∘ ι) where
  value X := F.value (ι X)
  act {X Y} := F.act (X := ι X) (Y := ι Y)
  unit X := F.unit (ι X)
  assoc {X Y Z} := F.assoc (X := ι X) (Y := ι Y) (Z := ι Z)
  leibniz {X Y} := F.leibniz (X := ι X) (Y := ι Y)

/-- Restriction on the category of all right dg modules. -/
def restriction (C : I → Space B) (ι : J → I) :
    Presheaf.{w} C ⥤ Presheaf.{w} (C ∘ ι) where
  obj F := F.restrict ι
  map η := ⟨fun X ↦ η.app (ι X), fun {X Y} ↦ η.natural (X := ι X) (Y := ι Y)⟩

/-- Present each object as a strict dg summand of an object in the family. -/
structure Cover (C : I → Space B) (ι : J → I) where
  pick : I → J
  split : ∀ X, Space.Split (C X) (C (ι (pick X)))

namespace Cover

variable {ι : J → I} (R : Cover C ι) {F G : Presheaf.{w} C}

def localSplit (X : J) : Space.Split ((C ∘ ι) X) ((C ∘ ι) (R.pick (ι X))) :=
  R.split (ι X)

theorem sandwich {X Y : I} (r : Space.Split (C X) (C Y)) (η : F ⟶ G) :
    F.pull r.pr ≫ η.app Y ≫ G.pull r.inc = η.app X := by
  rw [← pull_natural, ← Category.assoc, F.pull_split, Category.id_comp]

/-- Extend a homogeneous-action-preserving cochain map by the splittings. -/
def liftHom (η : F.restrict ι ⟶ G.restrict ι) : F ⟶ G where
  app X := F.pull (R.split X).pr ≫ η.app (R.pick X) ≫ G.pull (R.split X).inc
  natural {X Y i j} f x := by
    let r := R.split X
    let s := R.split Y
    have h (v : (F.value (ι (R.pick Y))).X i) :
        (η.app (R.pick X)).f j (F.act (r.lift s f) v) =
          G.act (r.lift s f) ((η.app (R.pick Y)).f i v) :=
      η.natural (X := R.pick X) (Y := R.pick Y) (r.lift s f) v
    change G.act (r.inc.atDegree j)
        ((η.app (R.pick X)).f j (F.act (r.pr.atDegree j) (F.act f x))) =
      G.act f (G.act (s.inc.atDegree i) ((η.app (R.pick Y)).f i (F.act (s.pr.atDegree i) x)))
    rw [F.assoc, ← r.lift_pr s, ← F.assoc, h, G.assoc, r.inc_lift, G.assoc]

def fullyFaithful : (restriction.{w} C ι).FullyFaithful where
  preimage η := R.liftHom η
  map_preimage η := Hom.ext fun X ↦ sandwich (R.localSplit X) η
  preimage_map η := Hom.ext fun X ↦ sandwich (R.split X) η

end Cover

end CohesiveK.Dga.Presheaf
