module

public import CohesiveK.Morita

/-!
# A generator for the underlying graded category

The coordinate maps resolving the identity of a finite free twist are
homogeneous and need not commute with the differential. A resolution in
cochain degree n records their intermediate cochain indices.
-/

@[expose] public section

noncomputable section

namespace CohesiveK.Dga

open CategoryTheory

universe w u v a

variable {k : Type u} [Field k] {A : Type v} [Ring A] [Algebra k A]
  {B : Dga k A} {I : Type a} {U V X Y : Space B} {i j n : ℤ}

namespace Space

/-- A finite homogeneous expression of the identity through U. -/
structure Resolution (U X : Space B) (n : ℤ) where
  index : Type
  [finite : Fintype index]
  mid : index → ℤ
  inc : ∀ a, U.hom X n (mid a)
  pr : ∀ a, X.hom U (mid a) n
  total : ∑ a, comp (pr a) (inc a) = X.ident n

attribute [instance] Resolution.finite

/-- Move the resolution through closed changes of coordinates. -/
def Resolution.transport (b : Resolution U X n) (r : Split U V) (s : Split X Y)
    (hs : ∀ y, s.inc.map (s.pr.map y) = y) : Resolution V Y n where
  index := b.index
  mid := b.mid
  inc a := r.lift s (b.inc a)
  pr a := s.lift r (b.pr a)
  total := by
    simp only [Split.lift_comp, ← map_sum, b.total]
    exact Subtype.ext (LinearMap.ext hs)

/-- Undo simultaneous reindexing of the source and target cochain degrees. -/
def prev (f : X.hom Y (i + 1) (j + 1)) : X.hom Y i j := by
  refine ⟨f.val, fun m x hx ↦ ?_, f.property.2⟩
  have h := f.property.1 m x hx
  rwa [add_sub_add_right_eq_sub] at h

theorem prev_next (f : X.hom Y i j) : prev (next f) = f := rfl

theorem next_prev (f : X.hom Y (i + 1) (j + 1)) : next (prev f) = f := rfl

theorem delta_next (f : X.hom Y i j) : delta (next f) = next (delta f) := by
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  change Y.D (f.val x) - (-1 : k) ^ (j + 1 - (i + 1)) • f.val (X.D x) = (delta f).val x
  rw [add_sub_add_right_eq_sub, delta_apply]

theorem next_comp (f : U.hom X i j) (g : X.hom Y n i) :
    next (comp f g) = comp (next f) (next g) := rfl

end Space

namespace Presheaf

/-- Right dg modules on the one-object dg category with endomorphisms of U. -/
abbrev Single (U : Space B) := Presheaf.{w} (fun _ : Unit ↦ U)

/-- Evaluate on one object, retaining the action of all its homogeneous endomorphisms. -/
abbrev atObject (C : I → Space B) (G : I) : Presheaf.{w} C ⥤ Single.{w} (C G) :=
  restriction C (fun _ : Unit ↦ G)

def Generates (C : I → Space B) (G : I) : Prop :=
  ∀ X n, Nonempty (Space.Resolution (C G) (C X) n)

namespace Test

variable (M : Single.{w} U)

/-- The right action on a one-object module, with the object arguments supplied. -/
abbrev multiply : U.hom U i j →ₗ[k] ((M.value ()).X i →ₗ[k] (M.value ()).X j) :=
  M.act (X := ()) (Y := ())

theorem multiply_comp (f : U.hom U i j) (g : U.hom U n i) (x : (M.value ()).X n) :
    multiply M f (multiply M g x) = multiply M (Space.comp f g) x :=
  M.assoc (X := ()) (Y := ()) (Z := ()) f g x

theorem multiply_d (f : U.hom U i j) (x : (M.value ()).X i) :
    (M.value ()).d j (j + 1) (multiply M f x) =
      multiply M (Space.next f) ((M.value ()).d i (i + 1) x) +
        (-1 : k) ^ i • multiply M (Space.delta f) x :=
  M.leibniz (X := ()) (Y := ()) f x

end Test

end Presheaf

end CohesiveK.Dga
