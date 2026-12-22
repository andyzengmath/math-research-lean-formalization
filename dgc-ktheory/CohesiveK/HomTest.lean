module

public import CohesiveK.RightAction

/-!
# Identifying the test complex with Hom over A

An element of the n-th term is equivalently a family of linear maps
from the degree i − n vectors of the test object to degree i of the
target, commuting with right multiplication by arbitrary homogeneous
elements of A. Its differential is the commutator in these coordinates.
-/

@[expose] public section

noncomputable section

namespace CohesiveK.Dga

open CategoryTheory Presheaf

universe u v

variable {k : Type u} [Field k] {A : Type v} [Ring A] [Algebra k A]
  {B : Dga k A} {X : Space B} {i j n : ℤ}

namespace Space

def vectorAct (X : Space B) (n i j : ℤ) (x : X.part (i - n)) (a : B.part (j - i)) :
    X.part (j - n) := by
  refine ⟨X.right a.val x.val, ?_⟩
  have e := X.graded _ _ _ _ x.property a.property
  rwa [show i - n + (j - i) = j - n by omega] at e

def nextVector (X : Space B) (n i : ℤ) (x : X.part (i - n)) : X.part (i + 1 - (n + 1)) :=
  ⟨x.val, by rw [add_sub_add_right_eq_sub]; exact x.property⟩

def diffVector (X : Space B) (n i : ℤ) (x : X.part (i - n)) : X.part (i + 1 - n) :=
  ⟨X.D x.val, by rw [show i + 1 - n = i - n + 1 by omega]; exact X.degree _ _ x.property⟩

theorem vector_comp (a : B.rankOne.hom B.rankOne i j) (f : B.rankOne.hom X n i) :
    B.regularHom X n j (comp a f) =
      X.vectorAct n i j (B.regularHom X n i f) (B.endIso i j a) :=
  Subtype.ext (regularHom_act a f)

theorem vector_next (f : B.rankOne.hom X n i) :
    B.regularHom X (n + 1) (i + 1) (next f) =
      X.nextVector n i (B.regularHom X n i f) := rfl

theorem vector_delta (f : B.rankOne.hom X n i) :
    B.regularHom X n (i + 1) (delta f) = X.diffVector n i (B.regularHom X n i f) :=
  Subtype.ext (regularHom_d f)

/-- The object X viewed as an unbounded right A-module. -/
abbrev asModule (X : Space B) : B.DgModule :=
  representable (fun _ : Unit ↦ B.rankOne) X

theorem asModule_act (a : B.part (j - i)) (f : B.rankOne.hom X 0 i) :
    (B.regularHom X 0 j (DgModule.act X.asModule i j a f)).val =
      X.right a.val (B.regularHom X 0 i f).val := by
  obtain ⟨b, rfl⟩ := (B.endIso i j).surjective a
  rw [DgModule.act_end]
  exact regularHom_act b f

theorem asModule_d (f : B.rankOne.hom X 0 i) :
    (B.regularHom X 0 (i + 1) ((X.asModule.value ()).d i (i + 1) f)).val =
      X.D (B.regularHom X 0 i f).val := by
  change (B.regularHom X 0 _ ((B.rankOne.complex X).d i (i + 1) f)).val = _
  rw [complex_d]
  exact regularHom_d f

end Space

namespace Presheaf.Test

variable {M N : DgModule B}

/-- Evaluate a homogeneous map on vectors of the test module. -/
def atVector (p : maps M X n) (i : ℤ) : X.part (i - n) →ₗ[k] (M.value ()).X i :=
  (p.val i).comp (B.regularHom X n i).symm.toLinearMap

theorem atVector_apply (p : maps M X n) (f : B.rankOne.hom X n i) :
    atVector p i (B.regularHom X n i f) = p.val i f := by
  change p.val i ((B.regularHom X n i).symm (B.regularHom X n i f)) = _
  rw [LinearEquiv.symm_apply_apply]

theorem atVector_act (p : maps M X n) (i j : ℤ) (x : X.part (i - n)) (a : B.part (j - i)) :
    atVector p j (X.vectorAct n i j x a) = DgModule.act M i j a (atVector p i x) := by
  obtain ⟨f, rfl⟩ := (B.regularHom X n i).surjective x
  obtain ⟨b, rfl⟩ := (B.endIso i j).surjective a
  rw [← Space.vector_comp, atVector_apply, atVector_apply, DgModule.act_end, linear]

/-- Exactly the graded right A-linear maps occur. -/
theorem maps_iff (v : ∀ i : ℤ, X.part (i - n) →ₗ[k] (M.value ()).X i) :
    (∀ i j x a, v j (X.vectorAct n i j x a) = DgModule.act M i j a (v i x)) ↔
      ∃! p : maps M X n, ∀ i x, atVector p i x = v i x := by
  constructor
  · intro h
    let p : maps M X n :=
      ⟨fun i ↦ (v i).comp (B.regularHom X n i).toLinearMap, by
        intro i j a f
        change v j (B.regularHom X n j (Space.comp a f)) =
          multiply M a (v i (B.regularHom X n i f))
        rw [Space.vector_comp, h, DgModule.act_end]⟩
    refine ⟨p, fun i x ↦ ?_, fun q hq ↦ ?_⟩
    · obtain ⟨f, rfl⟩ := (B.regularHom X n i).surjective x
      rw [atVector_apply]
      rfl
    · apply ext
      intro i f
      rw [← atVector_apply q f, hq]
      rfl
  · rintro ⟨p, hp, _⟩ i j x a
    rw [← hp, ← hp, atVector_act]

theorem atVector_d (p : maps M X n) (i : ℤ) (x : X.part (i - n)) :
    atVector (d p) (i + 1) (X.nextVector n i x) =
      (M.value ()).d i (i + 1) (atVector p i x) -
        (-1 : k) ^ n • atVector p (i + 1) (X.diffVector n i x) := by
  obtain ⟨f, rfl⟩ := (B.regularHom X n i).surjective x
  rw [← Space.vector_next, ← Space.vector_delta, atVector_apply, atVector_apply, atVector_apply,
    d_next]

theorem atVector_post (f : M ⟶ N) (p : maps M X n) (i : ℤ) (x : X.part (i - n)) :
    atVector (post f X n p) i x = (f.app ()).f i (atVector p i x) := rfl

end Presheaf.Test

end CohesiveK.Dga
