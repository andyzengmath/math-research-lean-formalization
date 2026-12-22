module

public import Submersion.Factorization.Squares
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Division by a linear factor with finite loss

An integral of the derivative defines the divided difference at every
point, including the center. For a smooth dividend any continuous quotient
coincides with this smooth extension.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory
open scoped ContDiff

namespace Submersion.Factorization.Density

def divide (z : ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  ∫ t in Ioc (0:ℝ) 1, deriv f ((x-z)*t+z)

theorem divide_reg {n : ℕ∞} {f : ℝ → ℝ} (s : ContDiff ℝ (↑n+1) f) (z : ℝ) :
    ContDiff ℝ n (divide z f) := by
  have c : ContDiff ℝ n (fun p : ℝ × ℝ ↦ deriv f ((p.1-z)*p.2+z)) :=
    s.deriv'.comp (by fun_prop)
  exact ContDiff.parametric_integral (f := fun x t ↦ deriv f ((x-z)*t+z))
    isCompact_Icc Ioc_subset_Icc_self (measure_Ioc_lt_top.ne) c

theorem divide_finite {m : ℕ} {f : ℝ → ℝ} (s : ContDiff ℝ (↑(m+1)) f) (z : ℝ) :
    ContDiff ℝ m (divide z f) := by
  apply divide_reg (n := m)
  simpa using s

theorem mul_divide {f : ℝ → ℝ} (s : ContDiff ℝ 1 f) (x z : ℝ) :
    (x-z)*divide z f x = f x - f z := by
  by_cases h : x = z
  · simp [h]
  have nz := sub_ne_zero.mpr h
  have d : Continuous (deriv f) := (contDiff_one_iff_deriv.mp s).2
  have e := intervalIntegral.integral_deriv_eq_sub (a := z) (b := x)
    (fun t _ ↦ s.differentiable one_ne_zero t) (d.intervalIntegrable _ _)
  unfold divide
  rw [← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_mul_add (deriv f) nz, mul_zero, zero_add,
    mul_one, sub_add_cancel, smul_eq_mul, mul_inv_cancel_left₀ nz, e]

theorem smooth_cancel {g : ℝ → ℝ} (z : ℝ) (c : Continuous g)
    (h : ContDiff ℝ ∞ (fun x ↦ (x-z) * g x)) : ContDiff ℝ ∞ g := by
  let f (x) := (x-z)*g x
  have d : ContDiff ℝ ∞ (divide z f) := divide_reg (by simpa using h) z
  have eq : g = divide z f := by
    apply Continuous.ext_on (dense_compl_singleton z) c d.continuous
    intro x hx
    apply mul_left_cancel₀ (sub_ne_zero.mpr (show x ≠ z from hx))
    rw [mul_divide (h.of_le (by simp))]
    simp
  exact eq.symm ▸ d

/-- A zero jet of the quotient forces one more zero jet of the product. -/
theorem shift_vanish {g : ℝ → ℝ} (s : ContDiff ℝ ∞ g) {z : ℝ} {m : ℕ}
    (h : ∀ k ≤ m, iteratedDeriv k g z = 0) :
    ∀ k ≤ m+1, iteratedDeriv k (fun x ↦ (x-z)*g x) z = 0 := by
  have d : ContDiff ℝ ∞ (fun x : ℝ ↦ x-z) := contDiff_id.sub contDiff_const
  intro k hk
  rw [iteratedDeriv_fun_mul (d.contDiffAt.of_le (by simp)) (s.contDiffAt.of_le (by simp))]
  apply Finset.sum_eq_zero
  intro i _
  by_cases e : i = 0
  · subst i
    simp
  · rw [h (k-i) (by omega), mul_zero]

end Submersion.Factorization.Density
