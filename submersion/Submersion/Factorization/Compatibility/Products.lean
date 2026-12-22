module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Tactic.Ring

/-!
# Scalar derivatives of a product of three functions
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Factorization.Compatibility

variable {f g h : ℝ → ℝ} {x : ℝ}

theorem first (u : ContDiffAt ℝ ∞ h x) (v : ContDiffAt ℝ ∞ f x)
    (w : ContDiffAt ℝ ∞ g x) :
    iteratedDeriv 1 (fun t ↦ h t * f t * g t) x =
      deriv h x * f x * g x + h x * deriv f x * g x + h x * f x * deriv g x := by
  rw [iteratedDeriv_one]
  have e := (((u.differentiableAt (by simp)).hasDerivAt.fun_mul
    (v.differentiableAt (by simp)).hasDerivAt).fun_mul
      (w.differentiableAt (by simp)).hasDerivAt).deriv
  exact e.trans (by ring)

theorem second_mul (u : ContDiffAt ℝ ∞ f x) (v : ContDiffAt ℝ ∞ g x) :
    iteratedDeriv 2 (fun t ↦ f t * g t) x =
      iteratedDeriv 2 f x * g x + 2 * deriv f x * deriv g x + f x * iteratedDeriv 2 g x := by
  rw [iteratedDeriv_fun_mul (u.of_le (by simp)) (v.of_le (by simp))]
  norm_num [Finset.sum_range_succ, Nat.choose]
  ring

theorem third_mul (u : ContDiffAt ℝ ∞ f x) (v : ContDiffAt ℝ ∞ g x) :
    iteratedDeriv 3 (fun t ↦ f t * g t) x =
      iteratedDeriv 3 f x * g x + 3 * iteratedDeriv 2 f x * deriv g x +
      3 * deriv f x * iteratedDeriv 2 g x + f x * iteratedDeriv 3 g x := by
  rw [iteratedDeriv_fun_mul (u.of_le (by simp)) (v.of_le (by simp))]
  norm_num [Finset.sum_range_succ, Nat.choose]
  ring

theorem second (u : ContDiffAt ℝ ∞ h x) (v : ContDiffAt ℝ ∞ f x)
    (w : ContDiffAt ℝ ∞ g x) :
    iteratedDeriv 2 (fun t ↦ h t * f t * g t) x =
      (iteratedDeriv 2 h x * f x + 2 * deriv h x * deriv f x + h x * iteratedDeriv 2 f x) * g x +
      2 * (deriv h x * f x + h x * deriv f x) * deriv g x + h x * f x * iteratedDeriv 2 g x := by
  rw [second_mul (u.mul v) w, second_mul u v,
    deriv_fun_mul (u.differentiableAt (by simp)) (v.differentiableAt (by simp))]

theorem third (u : ContDiffAt ℝ ∞ h x) (v : ContDiffAt ℝ ∞ f x)
    (w : ContDiffAt ℝ ∞ g x) (a : f x = 0) (b : g x = 0) :
    iteratedDeriv 3 (fun t ↦ h t * f t * g t) x =
      6 * deriv h x * deriv f x * deriv g x +
      3 * h x * iteratedDeriv 2 f x * deriv g x +
      3 * h x * deriv f x * iteratedDeriv 2 g x := by
  rw [third_mul (u.mul v) w, second_mul u v,
    deriv_fun_mul (u.differentiableAt (by simp)) (v.differentiableAt (by simp)), a, b]
  ring

end Submersion.Factorization.Compatibility
