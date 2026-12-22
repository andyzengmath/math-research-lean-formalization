module

public import CohesiveK.FormMaps
import Mathlib.Tactic.Abel

/-!
# From coefficient acyclicity to a contraction on all forms

A positive endomorphism of degree zero strictly lowers coefficient degree.
The nilpotence bound uses the width of the coefficient complex, even if the
positive ideal of the dga is not nilpotent.
-/

@[expose] public section

noncomputable section

namespace CohesiveK.Bounded

open Function Module LinearMap TensorProduct

universe u v w

variable {k : Type u} [Field k] {ι : Type v} {J : Type w}
  {A : Positive k ι J} {E : Bounded A}

/-- A contracting homotopy in the full morphism complex. -/
def Contractible (E : Bounded A) : Prop :=
  ∃ h : Module.End k E.Space, Degree E E (-1) h ∧ RightLinear E E h ∧
    ∀ x, E.total (h x) + h (E.total x) = x

theorem Contractible.acyclic (h : E.Contractible) : E.M.Acyclic := by
  obtain ⟨s, _, lin, hs⟩ := h
  intro x hx
  have e := congrArg Prod.fst (hs (x, 0))
  rw [Prod.fst_add, lin.constant, total_apply (E := E) x, hx, map_zero, add_zero] at e
  exact ⟨(s (x, 0)).1, e⟩

variable {N : Module.End k E.Space}

theorem RightLinear.pow (h : RightLinear E E N) (r : ℕ) : RightLinear E E (N ^ r) := by
  intro x p
  induction r with
  | zero => rw [pow_zero, one_apply_eq_self, one_apply_eq_self]
  | succ r ih => rw [pow_succ', mul_apply_eq_comp, ih, h, mul_apply_eq_comp]

/-- The powers of N annihilate longer and longer bottom segments. -/
theorem clear_bottom (h : RightLinear E E N) (hd : Degree E E 0 N)
    (hz : ∀ x, (N x).1 = 0) (l : ℤ) (hl : ∀ i ∈ E.M.support, l ≤ i)
    (r : ℕ) (i : ℤ) (hi : i < l + r) (x : E.V) (hx : x ∈ E.M.piece i) :
    (N ^ r) (x, 0) = 0 := by
  induction r generalizing i x with
  | zero =>
    have out : i ∉ E.M.support := fun hm ↦ by have := hl i hm; omega
    rw [E.M.bounded _ out, Submodule.mem_bot] at hx
    rw [hx]
    exact map_zero _
  | succ r ih =>
    let z := (N (x, 0)).2
    have e : N (x, 0) = (0, z) := Prod.ext (hz _) rfl
    rw [pow_succ, mul_apply_eq_comp, e]
    apply tensor_mem (A := A) (((N ^ r).comp (inr k E.V _)).ker) z
    intro a
    have hm : A.component a z ∈ E.M.piece (i - 1 - A.drop a) := by
      simpa only [add_zero] using (hd i (x, 0) (E.pure_mem hx)).2 a
    change (N ^ r) (0, A.component a z ⊗ₜ[k] A.b a) = 0
    rw [show (0, A.component a z ⊗ₜ[k] A.b a) = E.act (A.component a z, 0) (A.b a) by
      simp [act], h.pow r, ih (i - 1 - A.drop a) (by omega) _ hm, act_zero]

theorem positive_nilpotent (h : RightLinear E E N) (hd : Degree E E 0 N)
    (hz : ∀ x, (N x).1 = 0) : ∃ r : ℕ, ∀ x, (N ^ r) x = 0 := by
  obtain ⟨l, hl⟩ := E.M.support.finite_toSet.bddBelow
  obtain ⟨u, hu⟩ := E.M.support.finite_toSet.bddAbove
  let r := (u - l).toNat + 1
  have eq : (N ^ r).comp (inl k E.V _) = 0 := by
    apply E.M.on_pieces
    intro i x hx
    by_cases hi : i ∈ E.M.support
    · have hle : i ≤ u := hu hi
      exact clear_bottom h hd hz l (fun _ hi ↦ hl hi) r i (by unfold r; omega) x hx
    · rw [E.M.bounded _ hi, Submodule.mem_bot] at hx
      rw [hx, map_zero, map_zero]
  have pure (x) : (N ^ r) (x, 0) = 0 := DFunLike.congr_fun eq x
  have form (z : E.V ⊗[k] A.P) : (N ^ r) (0, z) = 0 := by
    induction z with
    | tmul x p =>
      rw [show (0, x ⊗ₜ[k] p) = E.act (x, 0) p by simp [act], h.pow r, pure, act_zero]
    | add z w ha hb =>
      rw [show ((0 : E.V), z + w) = (0, z) + (0, w) by simp, map_add, ha, hb, zero_add]
  refine ⟨r, ?_⟩
  rintro ⟨x, z⟩
  rw [show (x, z) = (x, 0) + (0, z) by simp, map_add, pure, form, zero_add]

/-- Defect of a lifted contraction. -/
def defect (E : Bounded A) (s : Module.End k E.Space) : Module.End k E.Space :=
  LinearMap.id - (E.total.comp s + s.comp E.total)

theorem defect_apply (E : Bounded A) (s : Module.End k E.Space) (x : E.Space) :
    E.defect s x = x - (E.total (s x) + s (E.total x)) := rfl

variable {s : Module.End k E.Space}

theorem defect_commute (x : E.Space) : E.total (E.defect s x) = E.defect s (E.total x) := by
  rw [defect_apply, defect_apply, map_sub, map_add, E.square_zero, E.square_zero, map_zero,
    zero_add, add_zero]

theorem defect_degree (hs : Degree E E (-1) s) : Degree E E 0 (E.defect s) := by
  intro n x hx
  have left := E.total_degree _ _ (hs n x hx)
  have right := hs _ _ (E.total_degree n x hx)
  rw [show n + -1 + 1 = n by omega] at left
  rw [show n + 1 + -1 = n by omega] at right
  rw [add_zero, defect_apply]
  exact sub_mem hx (add_mem left right)

theorem defect_linear (lin : RightLinear E E s) (odd : ∀ x, E.parity (s x) = -s (E.parity x)) :
    RightLinear E E (E.defect s) := by
  intro x p
  rw [defect_apply, defect_apply, lin, E.signed_rule, E.signed_rule, map_add, lin, lin, odd,
    act_neg, act_sub, act_add]
  abel

/-- Finite geometric correction. At step r the residual error is Nʳ. -/
theorem correction (hd : Degree E E (-1) s) (hl : RightLinear E E s)
    (hn : RightLinear E E (E.defect s)) (r : ℕ) :
    ∃ t : Module.End k E.Space, Degree E E (-1) t ∧ RightLinear E E t ∧
      ∀ x, E.total (t x) + t (E.total x) = x - (E.defect s ^ r) x := by
  induction r with
  | zero =>
    refine ⟨0, fun _ _ _ ↦ zero_mem _, fun _ p ↦ (E.act_zero p).symm, ?_⟩
    intro x
    simp
  | succ r ih =>
    obtain ⟨t, ht, lt, eq⟩ := ih
    refine ⟨s + t.comp (E.defect s), ?_, ?_, ?_⟩
    · intro n x hx
      have hy := defect_degree hd n x hx
      rw [add_zero] at hy
      exact add_mem (hd n x hx) (ht n _ hy)
    · intro x p
      simp only [LinearMap.add_apply, LinearMap.comp_apply, act_add]
      rw [hl, hn, lt]
    · intro x
      rw [LinearMap.add_apply, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
        map_add, ← defect_commute, add_add_add_comm, eq, pow_succ, mul_apply_eq_comp]
      rw [defect_apply]
      abel

/-- Lemma 4.1 for a null object over a point. The bound on the coefficient
grading gives a finite correction without bounding form degree. -/
theorem contractible_iff (E : Bounded A) : E.Contractible ↔ E.M.Acyclic := by
  refine ⟨Contractible.acyclic, fun ha ↦ ?_⟩
  obtain ⟨t, ht, eq⟩ := ha.graded_contraction
  let s := extendMap A t
  have hd : Degree E E (-1) s := extendMap_degree (E := E) (F := E) ht
  have hl := extendMap_linear E E t
  have hn : RightLinear E E (E.defect s) := defect_linear hl fun x ↦ by
    simpa using extendMap_sign (E := E) (F := E) ht x
  have hz (x : E.Space) : (E.defect s x).1 = 0 := sub_eq_zero.mpr (eq x.1).symm
  obtain ⟨r, hr⟩ := positive_nilpotent hn (defect_degree hd) hz
  obtain ⟨H, hH, lH, he⟩ := correction hd hl hn r
  exact ⟨H, hH, lH, fun x ↦ (he x).trans (by rw [hr, sub_zero])⟩

end CohesiveK.Bounded
