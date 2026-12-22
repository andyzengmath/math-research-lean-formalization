module

public import CohesiveK.RegularObject
public import CohesiveK.EvaluationEquivalence

/-!
# Right dg modules over A

The one-object model uses the graded endomorphism algebra of the
regular object. Identify actions on unbounded complexes in both
directions, including the order of the product and the graded Leibniz
rule. Closed maps are the cochain maps linear for every piece of A.
-/

@[expose] public section

noncomputable section

namespace CohesiveK.Dga

open CategoryTheory Presheaf

universe u v

variable {k : Type u} [Field k] {A : Type v} [Ring A] [Algebra k A]
  (B : Dga k A)

/-- An unbounded right dg module, using the one-object presentation of A. -/
abbrev DgModule := Single.{v} B.rankOne

def oneAt (i : ℤ) : B.part (i - i) :=
  ⟨1, by rw [sub_self]; exact SetLike.one_mem_graded B.part⟩

def mulAt (i j l : ℤ) (a : B.part (j - i)) (b : B.part (l - j)) : B.part (l - i) := by
  refine ⟨a.val * b.val, ?_⟩
  rw [show l - i = (j - i) + (l - j) by omega]
  exact SetLike.mul_mem_graded a.property b.property

def nextAt (i j : ℤ) (a : B.part (j - i)) : B.part (j + 1 - (i + 1)) :=
  ⟨a.val, by rw [add_sub_add_right_eq_sub]; exact a.property⟩

def diffAt (i j : ℤ) (a : B.part (j - i)) : B.part (j + 1 - i) :=
  ⟨B.d a.val, by rw [show j + 1 - i = j - i + 1 by omega]; exact B.degree _ _ a.property⟩

/-- The ordinary action data on a cochain complex. -/
structure RightAction (E : CochainComplex (ModuleCat.{v} k) ℤ) where
  op : ∀ i j : ℤ, B.part (j - i) →ₗ[k] (E.X i →ₗ[k] E.X j)
  unit : ∀ i (x : E.X i), op i i (B.oneAt i) x = x
  mul : ∀ i j l (a : B.part (j - i)) (b : B.part (l - j)) (x : E.X i),
    op j l b (op i j a x) = op i l (B.mulAt i j l a b) x
  leibniz : ∀ i j (a : B.part (j - i)) (x : E.X i),
    E.d j (j + 1) (op i j a x) =
      op (i + 1) (j + 1) (B.nextAt i j a) (E.d i (i + 1) x) +
        (-1 : k) ^ i • op i (j + 1) (B.diffAt i j a) x

variable {B} {i j l : ℤ} {E : CochainComplex (ModuleCat.{v} k) ℤ}

theorem iso_id (B : Dga k A) (i : ℤ) :
    B.endIso i i (B.rankOne.ident i) = B.oneAt i :=
  Subtype.ext (B.end_id i)

theorem iso_comp (a : B.rankOne.hom B.rankOne i j) (b : B.rankOne.hom B.rankOne j l) :
    B.endIso i l (Space.comp b a) = B.mulAt i j l (B.endIso i j a) (B.endIso j l b) :=
  Subtype.ext (end_mul b a)

theorem iso_next (a : B.rankOne.hom B.rankOne i j) :
    B.endIso (i + 1) (j + 1) (Space.next a) = B.nextAt i j (B.endIso i j a) := rfl

theorem iso_delta (a : B.rankOne.hom B.rankOne i j) :
    B.endIso i (j + 1) (Space.delta a) = B.diffAt i j (B.endIso i j a) :=
  Subtype.ext (end_d a)

def RightAction.asModule (r : RightAction B E) : B.DgModule where
  value _ := E
  act {X Y i j} := (r.op i j).comp (B.endIso i j).toLinearMap
  unit _ i x := by
    change r.op i i (B.endIso i i (B.rankOne.ident i)) x = x
    rw [iso_id, r.unit]
  assoc {X Y Z i j l} b a x := by
    change r.op j l (B.endIso j l b) (r.op i j (B.endIso i j a) x) =
      r.op i l (B.endIso i l (Space.comp b a)) x
    rw [iso_comp, r.mul]
  leibniz {X Y i j} a x := by
    change E.d j (j + 1) (r.op i j (B.endIso i j a) x) =
      r.op (i + 1) (j + 1) (B.endIso _ _ (Space.next a)) (E.d i (i + 1) x) +
        (-1 : k) ^ i • r.op i (j + 1) (B.endIso _ _ (Space.delta a)) x
    rw [iso_next, iso_delta, r.leibniz]

namespace DgModule

variable (M : DgModule B)

def act (i j : ℤ) : B.part (j - i) →ₗ[k] ((M.value ()).X i →ₗ[k] (M.value ()).X j) :=
  (Test.multiply M).comp (B.endIso i j).symm.toLinearMap

theorem act_end (a : B.rankOne.hom B.rankOne i j) :
    act M i j (B.endIso i j a) = Test.multiply M a := by
  change Test.multiply M ((B.endIso i j).symm (B.endIso i j a)) = _
  rw [LinearEquiv.symm_apply_apply]

def action : RightAction B (M.value ()) where
  op := act M
  unit i x := by
    rw [← iso_id, act_end]
    exact M.unit () i x
  mul i j l a b x := by
    obtain ⟨a, rfl⟩ := (B.endIso i j).surjective a
    obtain ⟨b, rfl⟩ := (B.endIso j l).surjective b
    rw [← iso_comp, act_end, act_end, act_end, Test.multiply_comp]
  leibniz i j a x := by
    obtain ⟨a, rfl⟩ := (B.endIso i j).surjective a
    rw [← iso_next, ← iso_delta, act_end, act_end, act_end, Test.multiply_d]

theorem recover (r : RightAction B E) (i j : ℤ) (a : B.part (j - i)) :
    act r.asModule i j a = r.op i j a := by
  change r.op i j (B.endIso i j ((B.endIso i j).symm a)) = _
  rw [LinearEquiv.apply_symm_apply]

/-- The canonical identification in the opposite direction. -/
def recoverIso : (action M).asModule ≅ M :=
  Test.pointwiseIso
    (F := (action M).asModule) (H := M)
    ⟨fun _ ↦ 𝟙 (M.value ()), fun {X Y i j} f x ↦ by
      change act M i j (B.endIso i j f) x = Test.multiply M f x
      rw [act_end]⟩
    fun _ _ ↦ Function.bijective_id

variable {M} {N : DgModule B}

/-- A morphism is precisely a cochain map commuting with the right action. -/
theorem map_iff (f : M.value () ⟶ N.value ()) :
    (∀ i j (a : B.part (j - i)) (x : (M.value ()).X i),
      f.f j (act M i j a x) = act N i j a (f.f i x)) ↔ ∃! p : M ⟶ N, p.app () = f := by
  constructor
  · intro h
    let p : M ⟶ N :=
      ⟨fun _ ↦ f, fun {X Y i j} a x ↦ by
        have eq := h i j (B.endIso i j a) x
        rw [act_end, act_end] at eq
        exact eq⟩
    exact ⟨p, rfl, fun q hq ↦ Presheaf.Hom.ext fun _ ↦ hq⟩
  · rintro ⟨p, rfl, _⟩ i j a x
    exact p.natural (X := ()) (Y := ()) ((B.endIso i j).symm a) x

end DgModule

end CohesiveK.Dga
