module

public import CohesiveK.TestAction

/-!
# The Hom test functor

Postcomposition by a closed degree-zero map commutes with the Hom
differential and is natural for the full graded action.
-/

@[expose] public section

noncomputable section

namespace CohesiveK.Dga.Presheaf

open CategoryTheory

universe w u v a

variable {k : Type u} [Field k] {A : Type v} [Ring A] [Algebra k A]
  {B : Dga k A} {U X Y Z : Space B} {I : Type a} {i j l m n : ℤ}

namespace Test

variable {M N : Single.{w} U} (p : M ⟶ N)

def post (X : Space B) (i : ℤ) : maps M X i →ₗ[k] maps N X i where
  toFun t :=
    ⟨fun j ↦ ((p.app ()).f j).hom.comp (t.val j), by
      intro l j a g
      change (p.app ()).f j (t.val j (Space.comp a g)) = _
      rw [linear]
      exact p.natural (X := ()) (Y := ()) a (t.val l g)⟩
  map_add' t s := ext fun j g ↦ map_add ((p.app ()).f j).hom (t.val j g) (s.val j g)
  map_smul' c t := ext fun j g ↦ map_smul ((p.app ()).f j).hom c (t.val j g)

theorem post_apply (t : maps M X i) (g : U.hom X i j) :
    (post p X i t).val j g = (p.app ()).f j (t.val j g) := rfl

theorem post_d (t : maps M X i) : post p X (i + 1) (d t) = d (post p X i t) := by
  apply succ_ext
  intro j g
  have e (x : (M.value ()).X j) :
      (p.app ()).f (j + 1) ((M.value ()).d j (j + 1) x) =
        (N.value ()).d j (j + 1) ((p.app ()).f j x) :=
    congrArg (fun h ↦ h.hom x) ((p.app ()).comm j (j + 1)).symm
  rw [post_apply, d_next, d_next, post_apply, post_apply, map_sub, map_smul, e]

def postChain (X : Space B) : complex M X ⟶ complex N X :=
  CochainComplex.ofHom (fun i ↦ ModuleCat.ofHom (post p X i)) fun i ↦ by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro t
    change post p X (i + 1) ((complex M X).d i (i + 1) t) =
      (complex N X).d i (i + 1) (post p X i t)
    rw [complex_d, complex_d, post_d]

def postHom (C : I → Space B) : moduleOn C M ⟶ moduleOn C N where
  app X := postChain p (C X)
  natural _ _ := rfl

/-- The comparison functor Φ, with tests given by the full family C. -/
def phi (C : I → Space B) (U : Space B) : Single.{w} U ⥤ Presheaf.{max v w} C where
  obj M := moduleOn C M
  map p := postHom p C
  map_id _ := hom_ext fun _ _ _ ↦ ext fun _ _ ↦ rfl
  map_comp _ _ := hom_ext fun _ _ _ ↦ ext fun _ _ ↦ rfl

end Test

end CohesiveK.Dga.Presheaf
