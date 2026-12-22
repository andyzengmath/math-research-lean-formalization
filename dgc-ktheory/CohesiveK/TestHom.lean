module

public import CohesiveK.GradedGenerator

/-!
# Graded Hom out of a test object

A vector of degree n in Hom(X,M) is an endomorphism-linear family
taking a map U → X of degree i−n to a vector of degree i in M.
When U is the regular right module, this is graded Hom over A.
-/

@[expose] public section

noncomputable section

namespace CohesiveK.Dga.Presheaf

open CategoryTheory

universe w u v a

variable {k : Type u} [Field k] {A : Type v} [Ring A] [Algebra k A]
  {B : Dga k A} {U X Y Z : Space B} {I : Type a} {i j l m n : ℤ}

namespace Test

variable (M : Single.{w} U)

/-- Graded maps from the restriction of Hom(−, X) to M. -/
def maps (X : Space B) (n : ℤ) :
    Submodule k (∀ i : ℤ, U.hom X n i →ₗ[k] (M.value ()).X i) where
  carrier := {p | ∀ {i j} (a : U.hom U i j) (f : U.hom X n i),
    p j (Space.comp a f) = multiply M a (p i f)}
  zero_mem' := fun _ _ ↦ (map_zero _).symm
  add_mem' := fun {p q} hp hq {i j} a f ↦ by
    simp only [Pi.add_apply, LinearMap.add_apply, hp a f, hq a f, map_add]
  smul_mem' := fun c _ hp {i j} a f ↦ by
    simp only [Pi.smul_apply, LinearMap.smul_apply, hp a f, map_smul]

variable {M}

theorem linear (p : maps M X n) (a : U.hom U i j) (f : U.hom X n i) :
    p.val j (Space.comp a f) = multiply M a (p.val i f) :=
  p.property a f

theorem ext {p q : maps M X n} (e : ∀ i (f : U.hom X n i), p.val i f = q.val i f) :
    p = q :=
  Subtype.ext (funext fun i ↦ LinearMap.ext (e i))

/-- Construct an indexed family by giving its (i + 1)-st term for each i. -/
def successor {P : ℤ → Type*} (g : ∀ i, P (i + 1)) (i : ℤ) : P i :=
  (show i - 1 + 1 = i by omega) ▸ g (i - 1)

theorem successor_apply {P : ℤ → Type*} (g : ∀ i, P (i + 1)) (i : ℤ) :
    successor g (i + 1) = g i := by
  have aux (j : ℤ) (e : j + 1 = i + 1) : (e ▸ g j : P (i + 1)) = g i := by
    have : j = i := add_right_cancel e
    subst j
    rfl
  exact aux _ (sub_add_cancel (i + 1) 1)

theorem as_succ (i : ℤ) : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩

theorem succ_ext {p q : maps M X (n + 1)}
    (e : ∀ i (f : U.hom X n i), p.val (i + 1) (Space.next f) = q.val (i + 1) (Space.next f)) :
    p = q := by
  apply ext
  intro j
  obtain ⟨i, rfl⟩ := as_succ j
  intro f
  exact e i (Space.prev f)

end Test

end CohesiveK.Dga.Presheaf
