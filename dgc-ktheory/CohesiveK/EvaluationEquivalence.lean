module

public import CohesiveK.EvaluationUnit

/-!
# Evaluation at a homogeneous generator

The counit evaluates at the identity of the generating object.
The unit is invertible by the coordinate resolutions. These cochain
maps give an equivalence before localization.
-/

@[expose] public section

noncomputable section

namespace CohesiveK.Dga.Presheaf

open CategoryTheory

universe w u v a

variable {k : Type u} [Field k] {A : Type v} [Ring A] [Algebra k A]
  {B : Dga k A} {U X Y Z : Space B} {I : Type a} {i j l m n : ℤ}

namespace Test

/-- Componentwise bijective natural cochain maps have natural cochain inverses. -/
def pointwiseIso {C : I → Space B} {F H : Presheaf.{w} C} (p : F ⟶ H)
    (h : ∀ X i, Function.Bijective ((p.app X).f i).hom) : F ≅ H := by
  let e X i := LinearEquiv.ofBijective ((p.app X).f i).hom (h X i)
  have right (X : I) (i : ℤ) (x : (H.value X).X i) :
      (p.app X).f i ((e X i).symm x) = x := (e X i).apply_symm_apply x
  let q : H ⟶ F :=
    { app := fun X ↦ CochainComplex.ofHom
        (fun i ↦ ModuleCat.ofHom (e X i).symm.toLinearMap) fun i ↦ by
          apply ModuleCat.hom_ext
          apply LinearMap.ext
          intro x
          apply (h X (i + 1)).injective
          change (p.app X).f (i + 1) ((e X (i + 1)).symm ((H.value X).d i (i + 1) x)) =
            (p.app X).f (i + 1) ((F.value X).d i (i + 1) ((e X i).symm x))
          rw [right]
          have a := congrArg (fun f ↦ f.hom ((e X i).symm x)) ((p.app X).comm i (i + 1))
          exact (congrArg (fun y ↦ (H.value X).d i (i + 1) y) (right X i x)).symm.trans a
      natural := fun {X Y i j} f x ↦ by
        apply (h X j).injective
        change (p.app X).f j ((e X j).symm (H.act f x)) =
          (p.app X).f j (F.act f ((e Y i).symm x))
        rw [right, p.natural, right] }
  exact ⟨p, q, hom_ext fun X i x ↦ (e X i).symm_apply_apply x, hom_ext right⟩

variable (M : Single.{v} U)

/-- Evaluate a homogeneous map out of the regular module on the identity. -/
def atIdentity (n : ℤ) : maps M U n →ₗ[k] (M.value ()).X n where
  toFun p := p.val n (U.ident n)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem identity_bijective (n : ℤ) : Function.Bijective (atIdentity M n) := by
  let back : (M.value ()).X n → maps M U n := into () M () n
  have h : Function.LeftInverse back (atIdentity M n) := by
    intro p
    apply ext
    intro i a
    change multiply M a (p.val n (U.ident n)) = p.val i a
    rw [← linear, Space.comp_ident]
  exact ⟨h.injective, fun x ↦ ⟨back x, M.unit () n x⟩⟩

def identityChain : complex M U ⟶ M.value () :=
  CochainComplex.ofHom (fun i ↦ ModuleCat.ofHom (atIdentity M i)) fun i ↦ by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro p
    change atIdentity M (i + 1) ((complex M U).d i (i + 1) p) =
      (M.value ()).d i (i + 1) (atIdentity M i p)
    rw [complex_d]
    change (d p).val (i + 1) (Space.next (U.ident i)) = (M.value ()).d i (i + 1) (p.val i _)
    rw [d_next, Space.delta_ident, map_zero, smul_zero, sub_zero]

variable {C : I → Space B} (G : I)

def counit (M : Single.{v} (C G)) :
    (atObject C G).obj ((phi C (C G)).obj M) ⟶ M where
  app _ := identityChain M
  natural {X Y i j} f p := by
    change ↥(maps M (C G) i) at p
    change p.val j (Space.comp ((C G).ident j) f) =
      multiply M f (p.val i ((C G).ident i))
    rw [← linear, Space.comp_ident, Space.ident_comp]

def counitIso :
    phi.{v} C (C G) ⋙ atObject C G ≅ 𝟭 (Single.{v} (C G)) :=
  NatIso.ofComponents
    (fun M ↦ pointwiseIso (counit G M) fun _ i ↦ identity_bijective M i)
    fun _ ↦ hom_ext fun _ _ _ ↦ rfl

def unitIso (h : Generates C G) :
    𝟭 (Presheaf.{v} C) ≅ atObject C G ⋙ phi C (C G) :=
  NatIso.ofComponents
    (fun F ↦ pointwiseIso (unitMap G F) fun X i ↦ into_bijective G F X h i)
    fun {F H} p ↦ by
      apply hom_ext
      intro X i x
      apply ext
      intro j f
      exact (p.natural f x).symm

/-- Evaluation and the Hom test functor form an adjoint equivalence. -/
def equivalence (h : Generates C G) : Presheaf.{v} C ≌ Single.{v} (C G) :=
  CategoryTheory.Equivalence.mk' (atObject C G) (phi C (C G)) (unitIso G h) (counitIso G)
    fun F ↦ hom_ext fun _ i x ↦ F.unit G i x

end Test

end CohesiveK.Dga.Presheaf
