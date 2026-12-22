module

public import CohesiveK.Bounded
import Mathlib.Tactic.Abel

/-!
# Flatness on the whole right module

Writing M ⊗ A as M × (M ⊗ P), the total connection is triangular in form degree.
The two terms containing da in its square have opposite signs.
-/

@[expose] public section

noncomputable section

namespace CohesiveK

open Module LinearMap TensorProduct

universe u v w

variable {k : Type u} [Field k] {ι : Type v} {J : Type w}

namespace Positive

variable (A : Positive k ι J)

/-- Parity of the positive forms. -/
def parity : Module.End k A.P :=
  A.b.constr k fun a ↦ (-1 : k) ^ (A.drop a + 1) • A.b a

theorem parity_coord (a : ι ⊕ J) (p : A.P) :
    A.b.coord a (A.parity p) = (-1 : k) ^ (A.drop a + 1) * A.b.coord a p := by
  classical
  have he : (A.b.coord a).comp A.parity =
      (-1 : k) ^ (A.drop a + 1) • A.b.coord a := by
    apply A.b.ext
    intro c
    by_cases h : c = a
    · subst c
      simp [parity, Basis.constr_basis]
    · simp [parity, Basis.constr_basis, Basis.coord_apply, h]
  exact DFunLike.congr_fun he p

theorem d_mul (p q : A.P) :
    A.d (A.mul p q) = A.mul (A.d p) q + A.mul (A.parity p) (A.d q) := by
  have he : A.d.comp (A.mul.flip q) =
      (A.mul.flip q).comp A.d + (A.mul.flip (A.d q)).comp A.parity := by
    apply A.b.ext
    intro a
    simp only [LinearMap.comp_apply, flip_apply, LinearMap.add_apply, A.leibniz, parity,
      Basis.constr_basis, map_smul, drop]
  exact DFunLike.congr_fun he p

end Positive

namespace Bounded

variable {A : Positive k ι J} (E : Bounded A)

/-- Total sign on the positive summand. -/
def sign : Module.End k (E.V ⊗[k] A.P) := TensorProduct.map E.M.sign A.parity

theorem component_sign (a : ι ⊕ J) (z : E.V ⊗[k] A.P) :
    A.component a (E.sign z) =
      (-1 : k) ^ (A.drop a + 1) • E.M.sign (A.component a z) := by
  induction z with
  | tmul => simp only [sign, map_tmul, Positive.component_tmul, A.parity_coord, mul_smul, map_smul]
  | add _ _ hx hy => simp only [map_add, hx, hy, smul_add]

/-- The positive-form part of the connection is odd in total degree. -/
theorem sign_θ (x : E.V) : E.sign (E.θ x) = -E.θ (E.M.sign x) := by
  have he : E.sign.comp E.θ = -(E.θ.comp E.M.sign) := by
    apply E.M.on_pieces
    intro i y hy
    apply A.ext
    intro a
    have hs : (-1 : k) ^ (A.drop a + 1) * (-1 : k) ^ (i - A.drop a) = -((-1 : k) ^ i) := by
      rw [← zpow_natCast, ← zpow_add₀ (neg_ne_zero.mpr one_ne_zero),
        show ((A.drop a + 1 : ℕ) : ℤ) + (i - A.drop a) = i + 1 by omega]
      exact Cubic.Twist.sign_succ k i
    change A.component a (E.sign (E.θ y)) = A.component a (-E.θ (E.M.sign y))
    rw [component_sign, E.M.sign_on _ _ (E.degree a i y hy), E.M.sign_on i y hy, smul_smul,
      hs, neg_smul, map_smul, map_neg, map_smul]
  exact DFunLike.congr_fun he x

theorem onForms_right (z : E.V ⊗[k] A.P) (p : A.P) :
    A.onForms E.M E.θ (A.right p z) =
      A.right p (A.onForms E.M E.θ z) + A.right (A.d p) (E.sign z) := by
  induction z with
  | tmul x a =>
    simp only [A.right_tmul, A.onForms_tmul, A.d_mul, tmul_add, map_add, A.right_assoc,
      sign, map_tmul]
    abel
  | add _ _ hx hy =>
    simp only [map_add, hx, hy]
    abel

theorem square_forms (z : E.V ⊗[k] A.P) :
    A.onForms E.M E.θ (A.onForms E.M E.θ z) = 0 := by
  induction z with
  | tmul x a =>
    simp only [A.onForms_tmul, map_add, E.onForms_right, E.M.δ_sq, zero_tmul, A.d_sq,
      tmul_zero, E.M.sign_δ, neg_tmul, E.sign_θ, map_neg, eq_neg_of_add_eq_zero_left (E.flat x)]
    abel
  | add _ _ hx hy => rw [map_add, map_add, hx, hy, zero_add]

/-- The entire differential, in scalar and positive coordinates. -/
def total : Module.End k (E.V × (E.V ⊗[k] A.P)) :=
  (E.M.δ.comp (fst k _ _)).prod (E.θ.coprod (A.onForms E.M E.θ))

theorem total_apply (x : E.V) (z : E.V ⊗[k] A.P) :
    E.total (x, z) = (E.M.δ x, E.θ x + A.onForms E.M E.θ z) := rfl

theorem square_zero (z : E.V × (E.V ⊗[k] A.P)) : E.total (E.total z) = 0 := by
  obtain ⟨x, y⟩ := z
  rw [total_apply, total_apply, E.M.δ_sq, map_add, E.square_forms, add_zero, E.flat]
  rfl

/-- Right multiplication by a positive form in the total module. -/
def act (z : E.V × (E.V ⊗[k] A.P)) (p : A.P) : E.V × (E.V ⊗[k] A.P) :=
  (0, z.1 ⊗ₜ[k] p + A.right p z.2)

/-- Block's signed Leibniz rule, extended by linearity across the grading.
On scalar forms it reduces to linearity. -/
theorem leibniz (z : E.V × (E.V ⊗[k] A.P)) (p : A.P) :
    E.total (E.act z p) =
      E.act (E.total z) p + E.act (E.M.sign z.1, E.sign z.2) (A.d p) := by
  obtain ⟨x, y⟩ := z
  simp only [act, total_apply, map_zero, map_add, A.onForms_tmul, E.onForms_right,
    Prod.mk_add_mk, zero_add]
  congr 1
  abel

end Bounded

end CohesiveK
