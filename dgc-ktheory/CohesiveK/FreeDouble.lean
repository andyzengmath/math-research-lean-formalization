module

public import CohesiveK.ProjectiveConnection

import Mathlib.Tactic.Abel

/-!
# The finite free twisted module and the closed retraction

On the complementary coordinates the block operator is (∇x + y, −∇²x − ∇y).
On the original projective coordinates it is the direct sum of the given
connection and its shift. Both blocks act on one doubled free module.
-/

@[expose] public section

noncomputable section

namespace CohesiveK.Dga

open Module LinearMap

universe u v w

variable {k : Type u} [Field k] {A : Type v} [Ring A] [Algebra k A]
  {I : Type w} (B : Dga k A) (w : I → ℤ)

/-- Two copies of the frame. The second has generator degrees w − 1. -/
abbrev Double (I A : Type*) := (I → A) × (I → A)

def doublePiece (n : ℤ) : Submodule k (Double I A) :=
  (B.piece w n).prod (B.piece w (n + 1))

def doubleAct (k : Type u) [Field k] [Algebra k A] (a : A) : Module.End k (Double I A) :=
  (act k a).prodMap (act k a)

/-- The signed free differential in the two sets of coordinates. -/
def base : Module.End k (Double I A) :=
  (B.canonical w).prodMap (-(B.canonical w))

theorem base_apply (x y : I → A) :
    B.base w (x, y) = (B.canonical w x, -B.canonical w y) := rfl

theorem base_square (z : Double I A) : B.base w (B.base w z) = 0 := by
  obtain ⟨x, y⟩ := z
  rw [base_apply, base_apply, map_neg, canonical_square, canonical_square, neg_zero, neg_zero]
  rfl

theorem base_degree (n : ℤ) {z : Double I A} (hz : z ∈ B.doublePiece w n) :
    B.base w z ∈ B.doublePiece w (n + 1) :=
  ⟨(B.canonical_op w).degree n z.1 hz.1, neg_mem ((B.canonical_op w).degree _ z.2 hz.2)⟩

theorem base_leibniz (n : ℤ) {z : Double I A} (hz : z ∈ B.doublePiece w n) (a : A) :
    B.base w (doubleAct k a z) =
      doubleAct k a (B.base w z) + (-1 : k) ^ n • doubleAct k (B.d a) z := by
  apply Prod.ext
  · exact (B.canonical_op w).leibniz n _ hz.1 a
  · change -B.canonical w (act k a z.2) =
      act k a (-B.canonical w z.2) + (-1 : k) ^ n • act k (B.d a) z.2
    rw [(B.canonical_op w).leibniz _ _ hz.2, zpow_add₀ (neg_ne_zero.mpr one_ne_zero),
      zpow_one, mul_neg_one, neg_smul, map_neg, neg_add, neg_neg]

/-- The defining conditions of a finite free twist in Definition 2.2. -/
structure Twist (α : Module.End k (Double I A)) : Prop where
  degree : ∀ n z, z ∈ B.doublePiece w n → α z ∈ B.doublePiece w (n + 1)
  linear : ∀ z a, α (doubleAct k a z) = doubleAct k a (α z)
  mc : ∀ z, B.base w (α z) + α (B.base w z) + α (α z) = 0

variable {B w}

theorem Twist.leibniz {α : Module.End k (Double I A)} (h : B.Twist w α)
    (n : ℤ) {z : Double I A} (hz : z ∈ B.doublePiece w n) (a : A) :
    (B.base w + α) (doubleAct k a z) =
      doubleAct k a ((B.base w + α) z) + (-1 : k) ^ n • doubleAct k (B.d a) z := by
  rw [LinearMap.add_apply, B.base_leibniz w n hz, h.linear, LinearMap.add_apply, map_add,
    add_right_comm]

namespace Projector.Connection

variable {P : Projector B w} (C : P.Connection)

/-- In free coordinates, L is the combined operator and q is the complementary
projector. The block entries are L, q, −L² and −L. -/
def doubled : Module.End k (Double I A) :=
  let r := fst k (I → A) (I → A)
  let s := snd k (I → A) (I → A)
  (C.combined.comp r + P.q.comp s).prod
    (-(C.combined.comp (C.combined.comp r)) - C.combined.comp s)

theorem doubled_apply (x y : I → A) :
    C.doubled (x, y) =
      (C.combined x + P.q y, -C.combined (C.combined x) - C.combined y) := rfl

theorem doubled_degree (n : ℤ) {z : Double I A} (hz : z ∈ B.doublePiece w n) :
    C.doubled z ∈ B.doublePiece w (n + 1) :=
  ⟨add_mem (C.combined_op.degree _ _ hz.1) (P.q_degree _ _ hz.2),
    sub_mem (neg_mem (C.combined_op.degree _ _ (C.combined_op.degree _ _ hz.1)))
      (C.combined_op.degree _ _ hz.2)⟩

/-- The two diagonal curvature terms cancel against the off-diagonal blocks. -/
theorem doubled_square (z : Double I A) : C.doubled (C.doubled z) = 0 := by
  obtain ⟨x, y⟩ := z
  rw [doubled_apply, doubled_apply]
  apply Prod.ext
  · dsimp only [Prod.fst_zero]
    rw [map_add, C.combined_q, map_sub, map_neg, C.curvature_q]
    abel
  · dsimp only [Prod.snd_zero]
    rw [map_add, C.combined_q, map_add, C.combined_q, C.curvature_q, map_sub, map_neg]
    abel

/-- Subtract the signed reference differential on the same free carrier. -/
def twist : Module.End k (Double I A) := C.doubled - B.base w

theorem twist_total : B.base w + C.twist = C.doubled := add_sub_cancel _ _

theorem twist_apply (x y : I → A) : C.twist (x, y) =
    ((C.combined - B.canonical w) x + P.q y,
      -C.combined (C.combined x) - (C.combined - B.canonical w) y) := by
  rw [twist, LinearMap.sub_apply, doubled_apply, base_apply, LinearMap.sub_apply,
    LinearMap.sub_apply]
  apply Prod.ext
  · dsimp only [Prod.fst_sub]
    abel
  · dsimp only [Prod.snd_sub]
    abel

theorem twisted [Fintype I] : B.Twist w C.twist := by
  constructor
  · exact fun n _ hz ↦ sub_mem (C.doubled_degree n hz) (B.base_degree w n hz)
  · rintro ⟨x, y⟩ a
    change C.twist (act k a x, act k a y) = doubleAct k a (C.twist (x, y))
    rw [twist_apply, twist_apply, P.q_linear, C.combined_op.curvature,
      C.combined_op.difference (B.canonical_op w), C.combined_op.difference (B.canonical_op w)]
    apply Prod.ext
    · exact (map_add (act k a) _ _).symm
    · dsimp only [doubleAct, prodMap_apply]
      rw [map_sub, map_neg]
  · intro z
    simp only [twist, LinearMap.sub_apply, map_sub, C.doubled_square, B.base_square]
    abel

/-- A graded right-linear splitting by closed degree-zero maps. -/
structure Retraction (C : P.Connection) (α : Module.End k (Double I A)) where
  embed : P.V →ₗ[k] Double I A
  project : Double I A →ₗ[k] P.V
  embed_degree : ∀ n x, x.val ∈ B.piece w n → embed x ∈ B.doublePiece w n
  project_degree : ∀ n z, z ∈ B.doublePiece w n → (project z).val ∈ B.piece w n
  embed_linear : ∀ a x, embed (P.right a x) = doubleAct k a (embed x)
  project_linear : ∀ a z, project (doubleAct k a z) = P.right a (project z)
  embed_closed : ∀ x, (B.base w + α) (embed x) = embed (C.D x)
  project_closed : ∀ z, project ((B.base w + α) z) = C.D (project z)
  split : ∀ x, project (embed x) = x

/-- Insert the original summand in the first copy, and project back to it. -/
def retraction : C.Retraction C.twist where
  embed := (inl k (I → A) (I → A)).comp P.inclusion
  project := P.retract.comp (fst k _ _)
  embed_degree _ _ hx := ⟨hx, zero_mem _⟩
  project_degree n z hz := P.degree n z.1 hz.1
  embed_linear a x := Prod.ext rfl (map_zero (act k a)).symm
  project_linear a z := P.retract_act z.1 a
  embed_closed x := by
    rw [twist_total]
    change C.doubled (x.val, 0) = ((C.D x).val, 0)
    rw [doubled_apply, C.restrict, C.restrict, C.square, Submodule.coe_zero, map_zero,
      map_zero, add_zero, neg_zero, sub_zero]
  project_closed z := by
    rw [twist_total]
    apply Subtype.ext
    change P.p (C.combined z.1 + P.q z.2) = (C.D (P.retract z.1)).val
    rw [map_add, C.p_combined, P.pq, add_zero]
  split := P.retract_inclusion

/-- The projective summand is a dg retract of a finite free twisted module. -/
theorem retract_twisted [Fintype I] :
    ∃ α : Module.End k (Double I A), B.Twist w α ∧ Nonempty (C.Retraction α) :=
  ⟨C.twist, C.twisted, ⟨C.retraction⟩⟩

end Projector.Connection

end CohesiveK.Dga
