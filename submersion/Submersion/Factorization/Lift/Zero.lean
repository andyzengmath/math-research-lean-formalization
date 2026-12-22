module

public import Submersion.Factorization.Lift.Wronskian
public import Mathlib.Tactic.LinearCombination

/-!
# Control from a zero row

Differentiate the minor equations twice and eliminate the other
entries of the velocity. The identity has no denominators.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Factorization.Lift

variable {p q : ℕ} {δ x : ℝ} {F : Fin p → Fin q → ℝ → ℝ}

theorem minor_one (c : RankOneCurve δ F) (hx : x ∈ Ioo 0 δ) (i a j l) :
    vel F i j x * F a l x + F i j x * vel F a l x =
    vel F i l x * F a j x + F i l x * vel F a j x := by
  apply ((df c hx i j).fun_mul (df c hx a l)).unique
  apply ((df c hx i l).fun_mul (df c hx a j)).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
  exact minor c hy i a j l

theorem minor_two (c : RankOneCurve δ F) (hx : x ∈ Ioo 0 δ) (i a j l) :
    vel (vel F) i j x * F a l x + 2 * vel F i j x * vel F a l x +
      F i j x * vel (vel F) a l x =
    vel (vel F) i l x * F a j x + 2 * vel F i l x * vel F a j x +
      F i l x * vel (vel F) a j x := by
  have eq := (((dv c hx i j).fun_mul (df c hx a l)).fun_add
    ((df c hx i j).fun_mul (dv c hx a l))).unique
    ((((dv c hx i l).fun_mul (df c hx a j)).fun_add
      ((df c hx i l).fun_mul (dv c hx a j))).congr_of_eventuallyEq
      (by
        filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
        exact minor_one c hy i a j l))
  linarith only [eq]

theorem zero_row_identity (c : RankOneCurve δ F) (hx : x ∈ Ioo 0 δ) {i}
    (h : ∀ j, F i j x = 0) (a j k l) :
    2 * vel F i j x * wr F a k l x =
      F a j x * (F a k x * vel (vel F) i l x - F a l x * vel (vel F) i k x) := by
  have e := minor_one c hx i a k l
  have ek := minor_two c hx i a j k
  have el := minor_two c hx i a j l
  simp only [h, zero_mul, add_zero] at e ek el
  unfold wr
  linear_combination F a k x * el - F a l x * ek - 2 * vel F a j x * e

theorem zero_row_bound (c : RankOneCurve δ F) (hx : x ∈ Ioo 0 δ) {i}
    (h : ∀ j, F i j x = 0) {b : ℝ} (val : ∀ a j, |F a j x| ≤ b)
    (acc : ∀ a j, |vel (vel F) a j x| ≤ 1) (a j k l) :
    |vel F i j x| * |wr F a k l x| ≤ b ^ 2 := by
  have b0 := (abs_nonneg _).trans (val a j)
  have eq := congrArg abs (zero_row_identity c hx h a j k l)
  simp only [abs_mul, abs_of_pos (show (0 : ℝ) < 2 by norm_num)] at eq
  have bound := mul_le_mul (val a j) (abs_det (val a k) (val a l) (acc i k) (acc i l))
    (abs_nonneg _) b0
  linarith only [eq, bound]

theorem row_or_column (c : RankOneCurve δ F) (hx : x ∈ Ioo 0 δ) {i j}
    (z : F i j x = 0) : (∀ k, F i k x = 0) ∨ (∀ a, rev F j a x = 0) := by
  obtain ⟨n, m, e⟩ := c.outer x hx
  rw [e i j, mul_eq_zero] at z
  rcases z with h | h
  · left
    intro k
    rw [e, h, zero_mul]
  · right
    intro a
    rw [rev, e, h, mul_zero]

end Submersion.Factorization.Lift
