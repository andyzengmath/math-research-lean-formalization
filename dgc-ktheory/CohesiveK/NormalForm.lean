module

public import CohesiveK.Grading

import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

/-!
# Recovering the three operators from a flat ℤ-connection

We extract the three coefficients by restriction to form degree zero. For a differential,
the Leibniz term contributes the extra minus sign in form degree two. For a right-linear
morphism, it is absent. Only the grading of the carrier G is used to specify a new
differential on it.
-/

@[expose] public section

noncomputable section

namespace CohesiveK.Cubic.Twist

open Function LinearMap Module

universe u

variable {k : Type u} [Field k] {V W : Type*}
  [AddCommGroup V] [AddCommGroup W] [Module k V] [Module k W]

/-- Form-degree zero component on coefficient vectors. -/
def part₀ (F : Forms V →ₗ[k] Forms W) : V →ₗ[k] W :=
  (fst k W (W × W)).comp (F.comp (inl k V (V × V)))

/-- Form-degree one component on coefficient vectors. -/
def part₁ (F : Forms V →ₗ[k] Forms W) : V →ₗ[k] W :=
  (fst k W W).comp ((snd k W (W × W)).comp (F.comp (inl k V (V × V))))

/-- Form-degree two component on coefficient vectors. -/
def part₂ (F : Forms V →ₗ[k] Forms W) : V →ₗ[k] W :=
  (snd k W W).comp ((snd k W (W × W)).comp (F.comp (inl k V (V × V))))

theorem part₀_apply (F : Forms V →ₗ[k] Forms W) (v : V) : part₀ F v = (F (v, 0, 0)).1 := rfl

theorem part₁_apply (F : Forms V →ₗ[k] Forms W) (v : V) : part₁ F v = (F (v, 0, 0)).2.1 := rfl

theorem part₂_apply (F : Forms V →ₗ[k] Forms W) (v : V) : part₂ F v = (F (v, 0, 0)).2.2 := rfl

/-- Simultaneous expansion on 1, x, x². Here s is zero for morphisms and the grading
sign for connections. -/
theorem expand (F : Forms V →ₗ[k] Forms W) (s : V →ₗ[k] W)
    (rule : ∀ v (a : Forms k), F (act (v, 0, 0) a) =
      act (F (v, 0, 0)) a + act (s v, 0, 0) (d a)) (z : Forms V) :
    F z = (part₀ F z.1, part₁ F z.1 + part₀ F z.2.1,
      part₂ F z.1 + (part₁ F z.2.1 - s z.2.1) + part₀ F z.2.2) := by
  have onX (v : V) : F (0, v, 0) = (0, part₀ F v, part₁ F v - s v) := by
    simpa [act, x, d, part₀_apply, part₁_apply, sub_eq_add_neg] using rule v (x k)
  have onSq (v : V) : F (0, 0, v) = (0, 0, part₀ F v) := by
    simpa [act, d, part₀_apply] using rule v (0, 0, 1)
  have split : z = (z.1, 0, 0) + (0, z.2.1, 0) + (0, 0, z.2.2) := by ext <;> simp
  calc
    F z = F (z.1, 0, 0) + F (0, z.2.1, 0) + F (0, 0, z.2.2) := by
      rw [← map_add, ← map_add, ← split]
    _ = _ := by
      rw [onX, onSq]
      ext <;> simp [part₀_apply, part₁_apply, part₂_apply]

theorem RightLinear.expansion {F : Forms V →ₗ[k] Forms W} (h : RightLinear F) (z : Forms V) :
    F z = (part₀ F z.1, part₁ F z.1 + part₀ F z.2.1,
      part₂ F z.1 + part₁ F z.2.1 + part₀ F z.2.2) := by
  have rule (v : V) (a : Forms k) : F (act (v, 0, 0) a) =
      act (F (v, 0, 0)) a + act ((0 : V →ₗ[k] W) v, 0, 0) (d a) := by
    rw [h]
    ext <;> simp [act]
  simpa using expand F 0 rule z

theorem RightLinear.first {F : Forms V →ₗ[k] Forms W} (h : RightLinear F) (z : Forms V) :
    (F z).1 = part₀ F z.1 := by rw [h.expansion]

theorem RightLinear.second {F : Forms V →ₗ[k] Forms W} (h : RightLinear F) (z : Forms V) :
    (F z).2.1 = part₁ F z.1 + part₀ F z.2.1 := by rw [h.expansion]

variable {G : Twist k} {D : Module.End k (Forms G.V)}

/-- Flat ℤ-connection on the underlying graded space, in Block's convention. -/
structure Differential (G : Twist k) (D : Module.End k (Forms G.V)) : Prop where
  degree : FormDegree G G 1 D
  derivation : ∀ v (a : Forms k), D (act v a) = act (D v) a + act (G.formSign v) (d a)
  square : ∀ v, D (D v) = 0

theorem differential (A : Twist k) : A.Differential A.total :=
  ⟨A.total_degree, A.signed_rule, A.total_sq⟩

/-- Remove the coefficient-degree sign of the one-form component. -/
def normalized (G : Twist k) (D : Module.End k (Forms G.V)) : Module.End k G.V :=
  G.sign.comp (part₁ D)

namespace Differential

variable (h : G.Differential D)
include h

theorem formula (z : Forms G.V) :
    D z = (part₀ D z.1, G.sign (normalized G D z.1) + part₀ D z.2.1,
      part₂ D z.1 + G.sign (normalized G D z.2.1 - z.2.1) + part₀ D z.2.2) := by
  simp only [normalized, LinearMap.comp_apply, map_sub, G.sign_sq]
  apply expand
  intro v a
  simpa [formSign] using h.derivation (v, 0, 0) a

theorem on_coefficients {i : ℤ} {v : G.V} (hv : v ∈ G.piece i) :
    part₀ D v ∈ G.piece (i + 1) ∧ part₁ D v ∈ G.piece i ∧ part₂ D v ∈ G.piece (i - 1) := by
  have e := h.degree i (v, 0, 0) ⟨hv, zero_mem _, zero_mem _⟩
  rw [InDegree, add_sub_cancel_right, show i + 1 - 2 = i - 1 by omega] at e
  exact e

theorem degree₀ : Degree G G 1 (part₀ D) := fun _ _ hv ↦ (h.on_coefficients hv).1

theorem degree₁ : Degree G G 0 (normalized G D) := by
  intro i v hv
  rw [add_zero]
  exact sign_mem (h.on_coefficients hv).2.1

theorem components (v : G.V) :
    part₀ D (part₀ D v) = 0 ∧
    part₀ D (normalized G D v) = normalized G D (part₀ D v) ∧
    part₀ D (part₂ D v) + part₂ D (part₀ D v) =
      normalized G D v - normalized G D (normalized G D v) := by
  let T := normalized G D
  have a (u : G.V) : part₀ D (G.sign u) = -G.sign (part₀ D u) := by
    simpa using (congrArg Neg.neg (h.degree₀.sign u)).symm
  have b (u : G.V) : T (G.sign u) = G.sign (T u) := by
    simpa [T] using (h.degree₁.sign u).symm
  have hh := h.square (v, 0, 0)
  rw [h.formula, h.formula] at hh
  simp only [map_zero, add_zero, sub_zero, Prod.mk_eq_zero, a, map_sub,
    show ∀ u, normalized G D (G.sign u) = G.sign (normalized G D u) from b, G.sign_sq] at hh
  obtain ⟨h₀, h₁, h₂⟩ := hh
  refine ⟨h₀, ?_, ?_⟩
  · apply (show LeftInverse G.sign G.sign from G.sign_sq).injective
    rw [← sub_eq_add_neg, sub_eq_zero] at h₁
    exact h₁.symm
  · rw [← sub_eq_zero]
    linear_combination (norm := abel) h₂

omit h in
/-- Assemble a twist from an arbitrary differential on the graded carrier G. -/
abbrev recover (h : G.Differential D) : Twist k := { G with
  δ := part₀ D
  X := normalized G D
  Y := part₂ D
  δ_mem := h.degree₀
  X_mem := fun i v hv ↦ by simpa using h.degree₁ i v hv
  Y_mem := fun _ _ hv ↦ (h.on_coefficients hv).2.2
  δ_sq := fun v ↦ (h.components v).1
  horizontal := fun v ↦ (h.components v).2.1
  curvature := fun v ↦ (h.components v).2.2 }

theorem recover_total : h.recover.total = D :=
  LinearMap.ext fun v ↦ (h.formula v).symm

end Differential

end CohesiveK.Cubic.Twist
