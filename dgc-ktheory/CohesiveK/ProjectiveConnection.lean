module

public import CohesiveK.GradedBase

import Mathlib.Tactic.Abel

/-!
# Connections on a graded projective summand

Let p be a degree-zero right-linear projector on a finite graded free
module, q = 1 − p. Combine the given flat connection on the image of p
with the compression q d_V q on the complementary summand.
-/

@[expose] public section

noncomputable section

namespace CohesiveK.Dga

open Module LinearMap

universe u v w

variable {k : Type u} [Field k] {A : Type v} [Ring A] [Algebra k A]
  {I : Type w} {B : Dga k A} {w : I → ℤ}

/-- A split graded right summand. The projection need not commute with d_V. -/
structure Projector (B : Dga k A) (w : I → ℤ) where
  p : Module.End k (I → A)
  degree : ∀ n x, x ∈ B.piece w n → p x ∈ B.piece w n
  linear : ∀ x a, p (act k a x) = act k a (p x)
  idem : ∀ x, p (p x) = p x

namespace Projector

variable (P : Projector B w)

abbrev V := P.p.range
abbrev inclusion : P.V →ₗ[k] (I → A) := P.p.range.subtype
abbrev retract : (I → A) →ₗ[k] P.V := P.p.rangeRestrict

theorem fix (x : P.V) : P.p x.val = x.val := by
  obtain ⟨y, hy⟩ := x.property
  rw [← hy, P.idem]

theorem retract_inclusion (x : P.V) : P.retract (P.inclusion x) = x :=
  Subtype.ext (P.fix x)

/-- Right action on the image of p, inherited from the free module. -/
def right (a : A) : Module.End k P.V :=
  (act k a).restrict fun x hx ↦ by
    obtain ⟨y, rfl⟩ := hx
    exact ⟨_, P.linear y a⟩

theorem right_val (a : A) (x : P.V) : (P.right a x).val = act k a x.val := rfl

/-- The range inherits an honest right A-module structure. -/
instance module : Module Aᵐᵒᵖ P.V where
  smul a x := P.right a.unop x
  smul_zero a := map_zero (P.right a.unop)
  smul_add a := map_add (P.right a.unop)
  zero_smul x := Subtype.ext (act_zero (k := k) x.val)
  add_smul a b x := Subtype.ext (funext fun i ↦ mul_add (x.val i) a.unop b.unop)
  one_smul x := Subtype.ext (funext fun i ↦ mul_one (x.val i))
  mul_smul a b x := Subtype.ext (funext fun i ↦ (mul_assoc (x.val i) b.unop a.unop).symm)

theorem smul_apply (a : Aᵐᵒᵖ) (x : P.V) (i : I) :
    (a • x).val i = x.val i * a.unop := rfl

theorem retract_act (x : I → A) (a : A) :
    P.retract (act k a x) = P.right a (P.retract x) := Subtype.ext (P.linear x a)

def q : Module.End k (I → A) := LinearMap.id - P.p

theorem q_apply (x : I → A) : P.q x = x - P.p x := rfl

theorem decompose (x : I → A) : P.p x + P.q x = x := add_sub_cancel _ _

theorem pq (x : I → A) : P.p (P.q x) = 0 := by
  rw [q_apply, map_sub, P.idem, sub_self]

theorem q_inclusion (x : P.V) : P.q x.val = 0 := by
  rw [q_apply, P.fix, sub_self]

theorem qq (x : I → A) : P.q (P.q x) = P.q x := by
  rw [q_apply P (P.q x), P.pq, sub_zero]

theorem q_degree (n : ℤ) (x : I → A) (hx : x ∈ B.piece w n) : P.q x ∈ B.piece w n :=
  sub_mem hx (P.degree n x hx)

theorem q_linear (x : I → A) (a : A) : P.q (act k a x) = act k a (P.q x) := by
  rw [q_apply, P.linear, q_apply, map_sub]

/-- The compressed connection on the complement, extended by zero on P. -/
def complement : Module.End k (I → A) := P.q.comp ((B.canonical w).comp P.q)

theorem complement_apply (x : I → A) :
    P.complement x = P.q (B.canonical w (P.q x)) := rfl

theorem complement_inclusion (x : P.V) : P.complement x.val = 0 := by
  rw [complement_apply, q_inclusion, map_zero, map_zero]

theorem complement_degree (n : ℤ) (x : I → A) (hx : x ∈ B.piece w n) :
    P.complement x ∈ B.piece w (n + 1) :=
  P.q_degree _ _ ((B.canonical_op w).degree _ _ (P.q_degree n x hx))

theorem complement_leibniz (n : ℤ) (x : I → A) (hx : x ∈ B.piece w n) (a : A) :
    P.complement (act k a x) =
      act k a (P.complement x) + (-1 : k) ^ n • act k (B.d a) (P.q x) := by
  rw [complement_apply, q_linear, (B.canonical_op w).leibniz n _ (P.q_degree n x hx),
    map_add, map_smul, q_linear, q_linear, qq, complement_apply]

/-- Flat connection on the projective summand. -/
structure Connection where
  D : Module.End k P.V
  degree : ∀ n x, x.val ∈ B.piece w n → (D x).val ∈ B.piece w (n + 1)
  leibniz : ∀ n x, x.val ∈ B.piece w n → ∀ a,
    D (P.right a x) = P.right a (D x) + (-1 : k) ^ n • P.right (B.d a) x
  square : ∀ x, D (D x) = 0

namespace Connection

variable {P} (C : P.Connection)

/-- The diagonal operator on the sum of the projective and its complement. -/
def combined : Module.End k (I → A) :=
  P.inclusion.comp (C.D.comp P.retract) + P.complement

theorem combined_apply (x : I → A) :
    C.combined x = (C.D (P.retract x)).val + P.complement x := rfl

theorem restrict (x : P.V) : C.combined x.val = (C.D x).val := by
  rw [combined_apply, show P.retract x.val = x from P.retract_inclusion x,
    P.complement_inclusion, add_zero]

theorem p_combined (x : I → A) : P.p (C.combined x) = (C.D (P.retract x)).val := by
  rw [combined_apply, map_add, P.fix, P.complement_apply, P.pq, add_zero]

theorem retract_combined (x : I → A) : P.retract (C.combined x) = C.D (P.retract x) :=
  Subtype.ext (C.p_combined x)

theorem combined_q (x : I → A) : C.combined (P.q x) = P.q (C.combined x) := by
  rw [P.q_apply, map_sub, P.q_apply, C.p_combined]
  exact congrArg (C.combined x - ·) (C.restrict (P.retract x))

theorem combined_op : B.Operator w C.combined := by
  constructor
  · intro n x hx
    exact add_mem (C.degree n (P.retract x) (P.degree n x hx)) (P.complement_degree n x hx)
  · intro n x hx a
    rw [combined_apply, P.retract_act, C.leibniz n _ (P.degree n x hx),
      P.complement_leibniz n x hx, combined_apply, map_add]
    have de : act k (B.d a) x =
        act k (B.d a) (P.p x) + act k (B.d a) (P.q x) := by
      rw [← map_add, P.decompose]
    rw [de, smul_add]
    change (act k a (C.D (P.retract x)).val + (-1 : k) ^ n • act k (B.d a) (P.p x)) + _ = _
    abel

/-- Only the complementary curvature remains on the full free module. -/
theorem combined_square (x : I → A) :
    C.combined (C.combined x) = P.complement (P.complement x) := by
  rw [combined_apply, retract_combined, C.square, Submodule.coe_zero, zero_add,
    combined_apply, map_add, P.complement_inclusion, zero_add]

theorem curvature_q (x : I → A) :
    P.q (C.combined (C.combined x)) = C.combined (C.combined x) := by
  rw [combined_square, P.complement_apply, P.qq]

include C in
theorem curvature_linear [Fintype I] (x : I → A) (a : A) :
    P.complement (P.complement (act k a x)) = act k a (P.complement (P.complement x)) := by
  rw [← C.combined_square, ← C.combined_square]
  exact C.combined_op.curvature x a

end Connection

end Projector

end CohesiveK.Dga
