module

public import Submersion.Interval.Rational.ComplexStructure
public import Mathlib.Tactic.Module

/-!
# Complementary eigenvalues of a complex orthogonal projection

Write the projection as A + iB. If Av = rv then Bv lies in the
(1−r)-eigenspace of A and B²v = −r(1−r)v.
-/

@[expose] public section

noncomputable section

namespace Submersion.Interval.Local.Rational

open scoped InnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {P : Twin E →ₗ[ℝ] Twin E} {x : E} {r : ℝ}

def diagonal (P : Twin E →ₗ[ℝ] Twin E) := (reL E).comp (P.comp (axis E))
def cross (P : Twin E →ₗ[ℝ] Twin E) := (imL E).comp (P.comp (axis E))

theorem on_axis (P : Twin E →ₗ[ℝ] Twin E) (x : E) :
    P (axis E x) = pair (diagonal P x) (cross P x) := rfl

namespace Invariant

theorem blocks (h : Invariant P) (x y : E) :
    P (pair x y) =
      pair (diagonal P x - cross P y) (cross P x + diagonal P y) := by
  have eq : pair x y = axis E x + turn E (axis E y) := resolve (pair x y)
  rw [eq, map_add, h.rotate, on_axis, on_axis, turn_apply, sub_eq_add_neg]
  rfl

theorem symmetric (h : Invariant P) : (diagonal P).IsSymmetric := by
  intro v w
  have e := h.symm (axis E v) (axis E w)
  rw [on_axis, on_axis, axis_apply, axis_apply] at e
  simpa [pair, WithLp.prod_inner_apply] using e

theorem square (h : Invariant P) (e : diagonal P x = r • x) :
    cross P (cross P x) = -(r*(1-r)) • x := by
  have z := h.idem (axis E x)
  rw [on_axis, h.blocks, e, map_smul, e] at z
  have m := congrArg WithLp.fst z
  change r • r • x - cross P (cross P x) = r • x at m
  rw [show -(r*(1-r)) • x = r • r • x - r • x by module,
    eq_sub_iff_add_eq, add_comm]
  exact (sub_eq_iff_eq_add.mp m).symm

theorem partner (h : Invariant P) (e : diagonal P x = r • x) :
    diagonal P (cross P x) = (1-r) • cross P x := by
  have z := h.idem (axis E x)
  rw [on_axis, h.blocks, e, map_smul, map_smul] at z
  have m := congrArg WithLp.snd z
  change r • cross P x + diagonal P (cross P x) = cross P x at m
  rw [sub_smul, one_smul, eq_sub_iff_add_eq, add_comm]
  exact m

theorem norm_sq (h : Invariant P) (e : diagonal P x = r • x) (u : ‖x‖ = 1) :
    ‖cross P x‖^2 = r*(1-r) := by
  have eq := h.symm (axis E x) (P (axis E x))
  rw [h.idem, on_axis, e, axis_apply] at eq
  simp only [pair, WithLp.prod_inner_apply, real_inner_smul_right, real_inner_self_eq_norm_sq,
    norm_smul, Real.norm_eq_abs, sq_abs, u, one_pow, inner_zero_left, mul_one, add_zero] at eq
  linarith

theorem range (h : Invariant P) (e : diagonal P x = r • x) (u : ‖x‖ = 1) :
    0 ≤ r ∧ r ≤ 1 := by
  have pos : 0 ≤ r*(1-r) := (h.norm_sq e u) ▸ sq_nonneg ‖cross P x‖
  constructor
  · nlinarith [sq_nonneg r]
  · nlinarith [sq_nonneg (1-r)]

end Invariant

end Submersion.Interval.Local.Rational
