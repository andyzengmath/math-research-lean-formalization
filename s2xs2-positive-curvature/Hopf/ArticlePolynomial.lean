import Hopf.Regular
import Hopf.ArticleAlgebra

/-!
# A common polynomial numerator for the rotation metric
-/

noncomputable section

namespace Hopf.Ambient.Article

open Rationality MvPolynomial

local instance : Fintype Axis := derive_fintype% Axis

/-- The two parameters and the Cartesian coordinates of the point and both vector slots. -/
inductive Var where
  | t | r
  | p (second : Bool) (a : Axis)
  | u (second : Bool) (a : Axis)
  | v (second : Bool) (a : Axis)
  deriving Fintype

theorem variable_count : Fintype.card Var = 20 := by decide

/-- The value of each polynomial variable at an input. -/
def assignment (i : Input) : Var → ℝ
  | .t => i.t
  | .r => i.r
  | .p b a => coordinate b a i.p.val
  | .u b a => coordinate b a i.u
  | .v b a => coordinate b a i.v

/-- The common denominator base, expressed using the six point variables. -/
def denominatorPolynomial : MvPolynomial Var ℚ :=
  let product (a : Axis) : MvPolynomial Var ℚ := X (.p false a) * X (.p true a)
  9 - (product .x + product .y + product .z) ^ 2

theorem aeval_denominatorPolynomial (i : Input) :
    aeval (assignment i) denominatorPolynomial = denominator i.p.val := by
  simp only [denominatorPolynomial, map_sub, map_ofNat, map_pow, map_add, map_mul, aeval_X]
  rfl

/-- Every power used for a common denominator has a uniform positive lower bound. -/
theorem denominator_power_lower_bound (p : E) (hp : unitSphereProduct p) (n : ℕ) :
    (8 : ℝ) ^ n ≤ (9 - dot p.1 p.2 ^ 2) ^ n :=
  pow_le_pow_left₀ (by norm_num) (eight_le_denominator p hp) n

private theorem variable_fraction (v : Var) :
    ∃ (n : ℕ) (P : MvPolynomial Var ℚ), ∀ i : Input,
      assignment i v = aeval (assignment i) P / denominator i.p.val ^ n := by
  exact ⟨0, X v, fun i ↦ by simp⟩

/-- One rational polynomial and one exponent work on the entire input domain. -/
theorem regular_polynomial {f : Input → ℝ} (h : Regular f) :
    ∃ (n : ℕ) (P : MvPolynomial Var ℚ), ∀ i : Input,
      f i = aeval (assignment i) P / denominator i.p.val ^ n := by
  induction h with
  | rat q => exact ⟨0, C q, fun i ↦ by simp⟩
  | t => exact variable_fraction .t
  | r => exact variable_fraction .r
  | p b a => exact variable_fraction (.p b a)
  | u b a => exact variable_fraction (.u b a)
  | v b a => exact variable_fraction (.v b a)
  | recip => exact ⟨1, 1, fun i ↦ by simp [one_div]⟩
  | add _ _ hf hg =>
    obtain ⟨n, P, hP⟩ := hf
    obtain ⟨m, Q, hQ⟩ := hg
    refine ⟨n + m, P * denominatorPolynomial ^ m + denominatorPolynomial ^ n * Q, ?_⟩
    intro i
    have hd := (denominator_pos i.p.val i.p.property).ne'
    simp only [hP, hQ, pow_add, map_add, map_mul, map_pow, aeval_denominatorPolynomial]
    exact div_add_div _ _ (pow_ne_zero n hd) (pow_ne_zero m hd)
  | neg _ hf =>
    obtain ⟨n, P, hP⟩ := hf
    exact ⟨n, -P, fun i ↦ by simp only [hP, map_neg, neg_div]⟩
  | mul _ _ hf hg =>
    obtain ⟨n, P, hP⟩ := hf
    obtain ⟨m, Q, hQ⟩ := hg
    exact ⟨n + m, P * Q, fun i ↦ by simp only [hP, hQ, pow_add, map_mul, div_mul_div_comm]⟩

/-- The same numerator and point-dependent denominator represent every scalar metric value. -/
theorem g_polynomial :
    ∃ (n : ℕ) (P : MvPolynomial Var ℚ), ∀ i : Input,
      g i.t i.r i.p.val i.u i.v =
        aeval (assignment i) P / (9 - dot i.p.val.1 i.p.val.2 ^ 2) ^ n :=
  regular_polynomial g_rational.1

end Hopf.Ambient.Article
