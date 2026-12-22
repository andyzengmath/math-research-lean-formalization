module

public import CohesiveK.TotalGrading
import Mathlib.Tactic.Abel

/-!
# Morphisms on the total modules

Right-linear morphisms are allowed to have arbitrary positive-form components.
The extension of a graded coefficient map gives the strict special case.
-/

@[expose] public section

noncomputable section

namespace CohesiveK.Bounded

open Function Module LinearMap TensorProduct

universe u v w

variable {k : Type u} [Field k] {ι : Type v} {J : Type w}
  {A : Positive k ι J} {E F G : Bounded A}

/-- A homogeneous map of total degree j. -/
def Degree (E F : Bounded A) (j : ℤ) (f : E.Space →ₗ[k] F.Space) : Prop :=
  ∀ n x, x ∈ E.piece n → f x ∈ F.piece (n + j)

/-- Right-linearity on positive forms. The scalar part is k-linearity. -/
def RightLinear (E F : Bounded A) (f : E.Space →ₗ[k] F.Space) : Prop :=
  ∀ x p, f (E.act x p) = F.act (f x) p

/-- A degree-zero cocycle for the commutator differential. -/
structure Closed (E F : Bounded A) (f : E.Space →ₗ[k] F.Space) : Prop where
  degree : Degree E F 0 f
  linear : RightLinear E F f
  comm : ∀ x, F.total (f x) = f (E.total x)

/-- A degree-one cocycle, the off-diagonal term of a rotated cone. -/
structure ClosedOne (E F : Bounded A) (f : E.Space →ₗ[k] F.Space) : Prop where
  degree : Degree E F 1 f
  linear : RightLinear E F f
  comm : ∀ x, F.total (f x) + f (E.total x) = 0

/-- Total parity on both summands. -/
def parity (E : Bounded A) : Module.End k E.Space := E.M.sign.prodMap E.sign

theorem act_zero (E : Bounded A) (p : A.P) : E.act 0 p = 0 := by simp [act]

theorem act_add (E : Bounded A) (x y : E.Space) (p : A.P) :
    E.act (x + y) p = E.act x p + E.act y p := by
  simp only [act, Prod.fst_add, Prod.snd_add, add_tmul, map_add, Prod.mk_add_mk, zero_add]
  congr 1
  abel

theorem act_neg (E : Bounded A) (x : E.Space) (p : A.P) :
    E.act (-x) p = -E.act x p := by
  simp [act, neg_tmul, add_comm]

theorem act_sub (E : Bounded A) (x y : E.Space) (p : A.P) :
    E.act (x - y) p = E.act x p - E.act y p := by
  rw [sub_eq_add_neg, act_add, act_neg, sub_eq_add_neg]

theorem signed_rule (E : Bounded A) (x : E.Space) (p : A.P) :
    E.total (E.act x p) = E.act (E.total x) p + E.act (E.parity x) (A.d p) :=
  E.leibniz x p

section Extension

variable {V W U : Type u} [AddCommGroup V] [AddCommGroup W] [AddCommGroup U]
  [Module k V] [Module k W] [Module k U]

/-- Extend the coefficient map by right-linearity. -/
def extendMap (A : Positive k ι J) (f : V →ₗ[k] W) :
    (V × (V ⊗[k] A.P)) →ₗ[k] (W × (W ⊗[k] A.P)) :=
  f.prodMap (f.rTensor A.P)

theorem extendMap_apply (f : V →ₗ[k] W) (x : V × (V ⊗[k] A.P)) :
    extendMap A f x = (f x.1, f.rTensor A.P x.2) := rfl

theorem extendMap_comp (f : V →ₗ[k] W) (g : W →ₗ[k] U) (x : V × (V ⊗[k] A.P)) :
    extendMap A g (extendMap A f x) = extendMap A (g.comp f) x := by
  rw [extendMap_apply, extendMap_apply, extendMap_apply, rTensor_comp_apply]
  rfl

theorem extendMap_add (f g : V →ₗ[k] W) (x : V × (V ⊗[k] A.P)) :
    extendMap A (f + g) x = extendMap A f x + extendMap A g x := by
  simp [extendMap, LinearMap.rTensor_add]

@[simp] theorem extendMap_id (x : V × (V ⊗[k] A.P)) : extendMap A LinearMap.id x = x := by
  simp [extendMap]

@[simp] theorem extendMap_zero (x : V × (V ⊗[k] A.P)) :
    extendMap A (0 : V →ₗ[k] W) x = 0 := by simp [extendMap]

end Extension

theorem extendMap_linear (E F : Bounded A) (f : E.V →ₗ[k] F.V) :
    RightLinear E F (extendMap A f) := by
  intro x p
  simp [act, extendMap_apply, A.right_map]

theorem extendMap_degree {j : ℤ} {f : E.V →ₗ[k] F.V} (hf : E.M.Degree F.M j f) :
    Degree E F j (extendMap A f) := by
  intro i v hv
  refine ⟨hf i v.1 hv.1, fun a ↦ ?_⟩
  change A.component a (f.rTensor A.P v.2) ∈ _
  rw [A.component_map, show i + j - 1 - (A.drop a : ℤ) = i - 1 - A.drop a + j by omega]
  exact hf _ _ (hv.2 a)

theorem extendMap_sign {j : ℤ} {f : E.V →ₗ[k] F.V} (hf : E.M.Degree F.M j f)
    (x : E.Space) : F.parity (extendMap A f x) = (-1 : k) ^ j • extendMap A f (E.parity x) := by
  refine Prod.ext (hf.sign _) ?_
  change F.sign (f.rTensor A.P x.2) = (-1 : k) ^ j • f.rTensor A.P (E.sign x.2)
  apply A.ext
  intro a
  rw [component_sign, map_smul, A.component_map, A.component_map, hf.sign, component_sign,
    map_smul, smul_comm]

theorem extendMap_sign_zero {f : E.V →ₗ[k] F.V} (hf : E.M.Degree F.M 0 f)
    (x : E.Space) : F.parity (extendMap A f x) = extendMap A f (E.parity x) := by
  simpa using extendMap_sign (E := E) (F := F) hf x

theorem extendMap_closed_iff {f : E.V →ₗ[k] F.V} (hf : E.M.Degree F.M 0 f) :
    Strict E F f ↔ ∀ v, F.total (extendMap A f v) = extendMap A f (E.total v) := by
  constructor
  · intro h v
    obtain ⟨x, z⟩ := v
    simp only [extendMap_apply, total_apply, h.chain.δ, h.positive, map_add,
      onForms_map h.chain h.positive]
  · intro h
    have eq (x : E.V) : (F.M.δ (f x), F.θ (f x)) = (f (E.M.δ x), f.rTensor A.P (E.θ x)) := by
      simpa only [extendMap_apply, total_apply, map_zero, add_zero] using h (x, 0)
    exact ⟨chain (C := E.C) (D := F.C) (f := f) (fun _ _ hx ↦ hf.preserves hx)
      (fun x ↦ congrArg Prod.fst (eq x)), fun x ↦ congrArg Prod.snd (eq x)⟩

theorem Strict.closed {f : E.V →ₗ[k] F.V} (h : Strict E F f) :
    Closed E F (extendMap A f) :=
  ⟨extendMap_degree (E := E) (F := F) h.chain.degree, extendMap_linear E F f,
    (extendMap_closed_iff (E := E) (F := F) h.chain.degree).mp h⟩

variable {f : E.Space →ₗ[k] F.Space}

/-- Reduction of an arbitrary morphism to the coefficient spaces. -/
def constant (E F : Bounded A) (f : E.Space →ₗ[k] F.Space) : E.V →ₗ[k] F.V :=
  (fst k F.V _).comp (f.comp (inl k E.V _))

theorem RightLinear.constant (h : RightLinear E F f) (v : E.Space) :
    (f v).1 = Bounded.constant E F f v.1 := by
  have hz (z : E.V ⊗[k] A.P) : (f (0, z)).1 = 0 := by
    induction z with
    | tmul x a =>
      rw [show (0, x ⊗ₜ[k] a) = E.act (x, 0) a by simp [act], h]
      rfl
    | add z w hz hw =>
      rw [show ((0 : E.V), z + w) = (0, z) + (0, w) by simp, map_add, Prod.fst_add, hz, hw,
        add_zero]
  obtain ⟨x, z⟩ := v
  change (f (x, z)).1 = (f (x, 0)).1
  conv_lhs => rw [show (x, z) = (x, 0) + (0, z) by simp, map_add, Prod.fst_add, hz, add_zero]

theorem Closed.coefficient (h : Closed E F f) :
    Cubic.Twist.Strict E.M F.M (constant E F f) := by
  apply chain (C := E.C) (D := F.C)
  · intro n x hx
    change (f (x, 0)).1 ∈ F.M.piece n
    simpa only [add_zero] using (h.degree n (x, 0) (E.pure_mem hx)).1
  · intro x
    exact (congrArg Prod.fst (h.comm (x, 0))).trans (h.linear.constant _)

end CohesiveK.Bounded
