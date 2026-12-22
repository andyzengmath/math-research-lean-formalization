module

public import CohesiveK.TestComplex
import Mathlib.Tactic.Abel

/-!
# The action of all homogeneous test maps

Precomposition makes the complexes Hom(X,M) into a right dg module
as X varies over any full family of tests.
-/

@[expose] public section

noncomputable section

namespace CohesiveK.Dga.Presheaf

open CategoryTheory

universe w u v a

variable {k : Type u} [Field k] {A : Type v} [Ring A] [Algebra k A]
  {B : Dga k A} {U X Y Z : Space B} {I : Type a} {i j l m n : ℤ}

namespace Test

variable {M : Single.{w} U}

/-- Precompose using a homogeneous map of test objects. -/
def pre (f : X.hom Y i j) (p : maps M Y i) : maps M X j where
  val l := (p.val l).comp ((Space.composition U X Y i j l).flip f)
  property := by
    intro l m a g
    exact linear p a (Space.comp g f)

theorem pre_apply (f : X.hom Y i j) (p : maps M Y i) (g : U.hom X j l) :
    (pre f p).val l g = p.val l (Space.comp g f) := rfl

def action (M : Single.{w} U) : X.hom Y i j →ₗ[k] maps M Y i →ₗ[k] maps M X j where
  toFun f :=
    { toFun := pre f
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  map_add' f g := by
    apply LinearMap.ext
    intro p
    apply ext
    intro l a
    change p.val l (Space.composition U X Y i j l a (f + g)) =
      p.val l (Space.composition U X Y i j l a f) + p.val l (Space.composition U X Y i j l a g)
    rw [map_add, map_add]
  map_smul' c f := by
    apply LinearMap.ext
    intro p
    apply ext
    intro l a
    change p.val l (Space.composition U X Y i j l a (c • f)) =
      c • p.val l (Space.composition U X Y i j l a f)
    rw [map_smul, map_smul]

theorem d_pre (f : X.hom Y i j) (p : maps M Y i) :
    d (pre f p) = pre (Space.next f) (d p) + (-1 : k) ^ i • pre (Space.delta f) p := by
  apply succ_ext
  intro l g
  change (d (pre f p)).val (l + 1) (Space.next g) =
    (d p).val (l + 1) (Space.next (Space.comp g f)) +
      (-1 : k) ^ i • p.val (l + 1) (Space.comp (Space.next g) (Space.delta f))
  rw [d_next, pre_apply, pre_apply, d_next, Space.delta_comp, map_add, map_smul,
    smul_add, smul_smul, ← zpow_add₀ (neg_ne_zero.mpr one_ne_zero), add_sub_cancel]
  abel

/-- Hom into M, with its right action by all test morphisms. -/
def moduleOn (C : I → Space B) (M : Single.{w} U) : Presheaf.{max v w} C where
  value X := complex M (C X)
  act := action M
  unit _ _ _ := rfl
  assoc _ _ _ := rfl
  leibniz {X Y i j} f p := by
    change (complex M (C X)).d _ _ (pre f p) =
      pre (Space.next f) ((complex M (C Y)).d i (i + 1) p) +
        (-1 : k) ^ i • pre (Space.delta f) p
    rw [complex_d, complex_d, d_pre]

end Test

end CohesiveK.Dga.Presheaf
