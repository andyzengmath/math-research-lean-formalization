module

public import CohesiveK.TestHom
import Mathlib.Tactic.Abel

/-!
# The cochain complex of graded module maps

For a map p of degree n, use d p = d_M p − (−1)^n p d.
Endomorphism-linearity follows by cancelling the two derivation terms.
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

def prevMap (U X : Space B) (n i : ℤ) :
    U.hom X (n + 1) (i + 1) →ₗ[k] U.hom X n i where
  toFun := Space.prev
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def components (p : maps M X n) : ∀ j, U.hom X (n + 1) j →ₗ[k] (M.value ()).X j :=
  successor (P := fun j ↦ U.hom X (n + 1) j →ₗ[k] (M.value ()).X j) fun i ↦
    ((M.value ()).d i (i + 1)).hom.comp ((p.val i).comp (prevMap U X n i)) -
      (-1 : k) ^ n • (p.val (i + 1)).comp
        ((Space.differential U X n i).comp (prevMap U X n i))

theorem components_next (p : maps M X n) (f : U.hom X n i) :
    components p (i + 1) (Space.next f) =
      (M.value ()).d i (i + 1) (p.val i f) -
        (-1 : k) ^ n • p.val (i + 1) (Space.delta f) := by
  rw [components, successor_apply]
  rfl

theorem components_linear (p : maps M X n) (a : U.hom U i j) (f : U.hom X n i) :
    components p (j + 1) (Space.comp (Space.next a) (Space.next f)) =
      multiply M (Space.next a) (components p (i + 1) (Space.next f)) := by
  rw [← Space.next_comp, components_next, components_next, Space.delta_comp, map_add,
    map_smul, linear, linear, linear, multiply_d, map_sub, map_smul, smul_add, smul_smul,
    ← zpow_add₀ (neg_ne_zero.mpr one_ne_zero), add_sub_cancel]
  abel

def d (p : maps M X n) : maps M X (n + 1) := by
  refine ⟨components p, ?_⟩
  intro i j
  obtain ⟨i, rfl⟩ := as_succ i
  obtain ⟨j, rfl⟩ := as_succ j
  intro a f
  exact components_linear p (Space.prev a) (Space.prev f)

theorem d_next (p : maps M X n) (f : U.hom X n i) :
    (d p).val (i + 1) (Space.next f) =
      (M.value ()).d i (i + 1) (p.val i f) -
        (-1 : k) ^ n • p.val (i + 1) (Space.delta f) := components_next p f

theorem d_square (p : maps M X n) : d (d p) = 0 := by
  apply succ_ext
  intro i
  obtain ⟨i, rfl⟩ := as_succ i
  intro f
  let g := Space.prev f
  change (d (d p)).val (i + 1 + 1) (Space.next (Space.next g)) = 0
  have e (x : (M.value ()).X i) :
      (M.value ()).d (i + 1) (i + 1 + 1) ((M.value ()).d i (i + 1) x) = 0 :=
    congrArg (fun h ↦ h.hom x) ((M.value ()).d_comp_d i (i + 1) (i + 1 + 1))
  rw [d_next, d_next, Space.delta_next, d_next, Space.delta_squared, map_zero, smul_zero,
    sub_zero, map_sub, map_smul, e, zpow_add₀ (neg_ne_zero.mpr one_ne_zero), zpow_one,
    mul_neg_one, neg_smul]
  abel

def differential (M : Single.{w} U) (X : Space B) (n : ℤ) :
    maps M X n →ₗ[k] maps M X (n + 1) where
  toFun := d
  map_add' p q := by
    apply succ_ext
    intro i f
    change (d (p + q)).val _ _ =
      (d p).val (i + 1) (Space.next f) + (d q).val (i + 1) (Space.next f)
    simp only [d_next, Submodule.coe_add, Pi.add_apply, LinearMap.add_apply, map_add, smul_add]
    abel
  map_smul' c p := by
    apply succ_ext
    intro i f
    change (d (c • p)).val _ _ = c • (d p).val (i + 1) (Space.next f)
    simp only [d_next, Submodule.coe_smul_of_tower, Pi.smul_apply, LinearMap.smul_apply,
      map_smul, smul_sub, smul_comm c]

/-- The unbounded test complex. -/
abbrev complex (M : Single.{w} U) (X : Space B) : CochainComplex (ModuleCat.{max v w} k) ℤ :=
  CochainComplex.of (fun i ↦ ModuleCat.of k (maps M X i))
    (fun i ↦ ModuleCat.ofHom (differential M X i)) fun _ ↦
      ModuleCat.hom_ext (LinearMap.ext d_square)

theorem complex_d (p : maps M X n) : (complex M X).d n (n + 1) p = d p := by
  simp only [complex, CochainComplex.of, CochainComplex.of_d]
  rfl

end Test

end CohesiveK.Dga.Presheaf
