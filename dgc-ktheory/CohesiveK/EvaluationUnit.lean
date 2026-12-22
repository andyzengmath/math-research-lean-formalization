module

public import CohesiveK.TestFunctor

/-!
# The unit of evaluation and graded Hom

The inverse uses any finite homogeneous resolution of the identity.
The coordinate maps enter the calculation in their actual degrees,
independently of the differential of the test object.
-/

@[expose] public section

noncomputable section

namespace CohesiveK.Dga.Presheaf

open CategoryTheory

universe w u v a

variable {k : Type u} [Field k] {A : Type v} [Ring A] [Algebra k A]
  {B : Dga k A} {U X Y Z : Space B} {I : Type a} {i j l m n : ℤ}

namespace Test

variable {C : I → Space B} (G : I) (F : Presheaf.{v} C) (T : I)

/-- Value of the unit on a homogeneous element. -/
def into (n : ℤ) : (F.value T).X n →ₗ[k]
    maps (F.restrict (fun _ : Unit ↦ G)) (C T) n where
  toFun x := ⟨fun i ↦ (F.act (X := G) (Y := T) (i := n) (j := i)).flip x, by
    intro i j a f
    exact (F.assoc a f x).symm⟩
  map_add' x y := ext fun _ f ↦ map_add (F.act f) x y
  map_smul' c x := ext fun _ f ↦ map_smul (F.act f) c x

theorem into_apply (x : (F.value T).X n) (f : (C G).hom (C T) n i) :
    (into G F T n x).val i f = F.act f x := rfl

theorem into_d (x : (F.value T).X n) :
    into G F T (n + 1) ((F.value T).d n (n + 1) x) = d (into G F T n x) := by
  apply succ_ext
  intro i f
  rw [into_apply, d_next, into_apply, into_apply]
  change _ = (F.value G).d i (i + 1) (F.act f x) - _
  rw [F.leibniz, add_sub_cancel_right]

def unitMap : F ⟶ moduleOn C (F.restrict (fun _ : Unit ↦ G)) where
  app X := CochainComplex.ofHom (fun i ↦ ModuleCat.ofHom (into G F X i)) fun i ↦ by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change into G F X (i + 1) ((F.value X).d i (i + 1) x) =
      (complex _ (C X)).d i (i + 1) (into G F X i x)
    rw [complex_d, into_d]
  natural {X Y i j} f x := by
    apply ext
    intro l g
    exact F.assoc g f x

variable (b : Space.Resolution (C G) (C T) n)

/-- Reconstruct a vector by summing the components in a homogeneous frame. -/
def recover (p : maps (F.restrict (fun _ : Unit ↦ G)) (C T) n) : (F.value T).X n :=
  ∑ a, F.act (b.pr a) (p.val (b.mid a) (b.inc a))

theorem recover_into (x : (F.value T).X n) :
    recover G F T b (into G F T n x) = x := by
  calc
    _ = ∑ a, F.act (Space.comp (b.pr a) (b.inc a)) x :=
      Finset.sum_congr rfl fun a _ ↦ F.assoc (b.pr a) (b.inc a) x
    _ = F.act (∑ a, Space.comp (b.pr a) (b.inc a)) x := by
      rw [map_sum, LinearMap.sum_apply]
    _ = x := by rw [b.total, F.unit]

theorem into_recover (p : maps (F.restrict (fun _ : Unit ↦ G)) (C T) n) :
    into G F T n (recover G F T b p) = p := by
  apply ext
  intro i f
  rw [into_apply, recover, map_sum]
  calc
    _ = ∑ a, p.val i (Space.comp f (Space.comp (b.pr a) (b.inc a))) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [F.assoc, ← Space.assoc, linear]
    _ = p.val i (Space.composition (C G) (C T) (C T) n n i f
        (∑ a, Space.comp (b.pr a) (b.inc a))) := by
      rw [map_sum, map_sum]
      rfl
    _ = p.val i f := by rw [b.total]; rfl

theorem into_bijective (h : Generates C G) (n : ℤ) : Function.Bijective (into G F T n) := by
  obtain ⟨r⟩ := h T n
  exact ⟨(show Function.LeftInverse (recover G F T r) (into G F T n)
    from recover_into G F T r).injective, fun p ↦ ⟨_, into_recover G F T r p⟩⟩

end Test

end CohesiveK.Dga.Presheaf
