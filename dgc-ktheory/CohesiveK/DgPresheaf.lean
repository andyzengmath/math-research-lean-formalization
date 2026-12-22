module

public import CohesiveK.ClosedRetract
public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.Algebra.Category.ModuleCat.Basic

/-!
# Right dg modules on a full dg subcategory

An indexed family C of right dg modules specifies a full dg category.
A right dg module on C is a cochain complex at each object, with the
action of every homogeneous morphism in the full Hom complexes. The
right action obeys d(v f) = (d v) f + (−1)^|v| v (d f).

The category here has closed degree-zero morphisms. Its localization at
the objectwise quasi-isomorphisms is the derived category of dg modules.
-/

@[expose] public section

noncomputable section

namespace CohesiveK.Dga

open CategoryTheory

universe w u v a

variable {k : Type u} [Field k] {A : Type v} [Ring A] [Algebra k A]
  {B : Dga k A} {I : Type a}

/-- All right dg modules on the given family, with no boundedness or
finite-dimensionality condition on their values. -/
structure Presheaf (C : I → Space B) where
  value : I → CochainComplex (ModuleCat.{w} k) ℤ
  act : ∀ {X Y : I} {i j : ℤ}, (C X).hom (C Y) i j →ₗ[k]
    ((value Y).X i →ₗ[k] (value X).X j)
  unit : ∀ (X : I) (i : ℤ) (x : (value X).X i), act ((C X).ident i) x = x
  assoc : ∀ {X Y Z : I} {i j l : ℤ} (f : (C X).hom (C Y) j l)
    (g : (C Y).hom (C Z) i j) (x : (value Z).X i),
    act f (act g x) = act (Space.comp f g) x
  leibniz : ∀ {X Y : I} {i j : ℤ} (f : (C X).hom (C Y) i j) (x : (value Y).X i),
    (value X).d j (j + 1) (act f x) =
      act (Space.next f) ((value Y).d i (i + 1) x) + (-1 : k) ^ i • act (Space.delta f) x

namespace Presheaf

variable {C : I → Space B} {F G H : Presheaf.{w} C}

/-- A chain map natural for the entire graded action. -/
structure Hom (F G : Presheaf.{w} C) where
  app : ∀ X, F.value X ⟶ G.value X
  natural : ∀ {X Y : I} {i j : ℤ} (f : (C X).hom (C Y) i j) (x : (F.value Y).X i),
    (app X).f j (F.act f x) = G.act f ((app Y).f i x)

theorem Hom.ext {η ε : Hom F G} (h : ∀ X, η.app X = ε.app X) : η = ε := by
  cases η
  cases ε
  congr
  exact funext h

instance category (C : I → Space B) : Category (Presheaf.{w} C) where
  Hom := Hom
  id _ := ⟨fun _ ↦ 𝟙 _, fun _ _ ↦ rfl⟩
  comp {F G H} η ε :=
    ⟨fun X ↦ η.app X ≫ ε.app X, fun {X Y i j} f x ↦ by
      change (ε.app X).f j ((η.app X).f j (F.act f x)) = _
      rw [η.natural, ε.natural]
      rfl⟩
  id_comp η := Hom.ext fun _ ↦ Category.id_comp _
  comp_id η := Hom.ext fun _ ↦ Category.comp_id _
  assoc _ _ _ := Hom.ext fun _ ↦ Category.assoc _ _ _

theorem hom_ext {η ε : F ⟶ G}
    (h : ∀ X i (x : (F.value X).X i), (η.app X).f i x = (ε.app X).f i x) : η = ε :=
  Hom.ext fun X ↦ HomologicalComplex.Hom.ext (funext fun i ↦
    ModuleCat.hom_ext (LinearMap.ext (h X i)))

def evaluation (C : I → Space B) (X : I) :
    Presheaf.{w} C ⥤ CochainComplex (ModuleCat.{w} k) ℤ where
  obj F := F.value X
  map η := η.app X

variable (F) {X Y : I}

/-- A closed map in C acts by a genuine cochain map, in the reverse direction. -/
def pull (f : Space.Closed (C X) (C Y)) : F.value Y ⟶ F.value X :=
  CochainComplex.ofHom (fun i ↦ ModuleCat.ofHom (F.act (f.atDegree i))) fun i ↦ by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change F.act (f.atDegree (i + 1)) ((F.value Y).d i (i + 1) x) =
      (F.value X).d i (i + 1) (F.act (f.atDegree i) x)
    rw [F.leibniz, f.delta_zero, map_zero, LinearMap.zero_apply, smul_zero, add_zero]
    rfl

theorem pull_apply (f : Space.Closed (C X) (C Y)) (i : ℤ) (x : (F.value Y).X i) :
    (F.pull f).f i x = F.act (f.atDegree i) x := rfl

theorem pull_split (r : Space.Split (C X) (C Y)) :
    F.pull r.pr ≫ F.pull r.inc = 𝟙 (F.value X) := by
  apply HomologicalComplex.Hom.ext
  funext i
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change F.act (r.inc.atDegree i) (F.act (r.pr.atDegree i) x) = x
  rw [F.assoc, r.cancel, F.unit]

variable {F}

theorem pull_natural (η : F ⟶ G) (f : Space.Closed (C X) (C Y)) :
    F.pull f ≫ η.app X = η.app Y ≫ G.pull f :=
  HomologicalComplex.Hom.ext (funext fun i ↦ ModuleCat.hom_ext
    (LinearMap.ext fun x ↦ η.natural (f.atDegree i) x))

end Presheaf

end CohesiveK.Dga
