module

public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import SmoothKernels.InfiniteOrder

/-!
# The symbol of a differential operator of infinite order

The symbol of the operator `Q_c = ∑ (-1) ^ k c_k (d/du) ^ (2k)` is the function
`∑ c_k (2πξ) ^ (2k)`. For smooth functions with compact support for which the series `Q_c f`
converges fast enough, the Fourier transform of `Q_c f` is the product of the symbol with the
Fourier transform of `f` (`fourier_evenOp`). For positive numbers `c_k ≤ 1 / (2k)!` the symbol is a
positive continuous function which grows faster than every polynomial. Hence its inverse has a
smooth Fourier transform `fundamentalSolution c`.
-/

@[expose] public section

open Filter MeasureTheory Real Set Topology
open scoped ContDiff FourierTransform

namespace SmoothKernels

/-- The symbol `∑ c_k (2πξ) ^ (2k)` of the operator `Q_c`. If the series does not converge
absolutely, the value is zero by convention. -/
noncomputable def symbol (c : ℕ → ℝ) (ξ : ℝ) : ℝ := ∑' k, c k * (2 * π * ξ) ^ (2 * k)

section Symbol

variable {c : ℕ → ℝ} (hc₀ : ∀ k, 0 < c k) (hc : ∀ k, c k ≤ ((2 * k).factorial : ℝ)⁻¹)
include hc₀ hc

theorem summable_symbol (r : ℝ) : Summable fun k ↦ c k * r ^ (2 * k) := by
  refine .of_norm_bounded ((Real.summable_pow_div_factorial |r|).comp_injective
    (mul_right_injective₀ (two_ne_zero : (2 : ℕ) ≠ 0))) fun k ↦ ?_
  rw [norm_mul, norm_pow, Real.norm_of_nonneg (hc₀ k).le, Real.norm_eq_abs, Function.comp_apply,
    div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_right (hc k) (by positivity)

theorem le_symbol (k : ℕ) (ξ : ℝ) : c k * (2 * π * ξ) ^ (2 * k) ≤ symbol c ξ :=
  (summable_symbol hc₀ hc _).le_tsum k fun j _ ↦
    mul_nonneg (hc₀ j).le ((even_two_mul j).pow_nonneg _)

theorem symbol_pos (ξ : ℝ) : 0 < symbol c ξ := by
  refine (hc₀ 0).trans_le ((le_of_eq ?_).trans (le_symbol hc₀ hc 0 ξ))
  rw [mul_zero, pow_zero, mul_one]

theorem continuous_symbol : Continuous (symbol c) := by
  refine continuous_iff_continuousAt.2 fun x ↦ ?_
  have h : ContinuousOn (symbol c) (Icc (-(|x| + 1)) (|x| + 1)) := by
    refine continuousOn_tsum (u := fun k ↦ c k * (2 * π * (|x| + 1)) ^ (2 * k))
      (fun k ↦ by fun_prop) (summable_symbol hc₀ hc _) fun k ξ hξ ↦ ?_
    rw [norm_mul, Real.norm_of_nonneg (hc₀ k).le, norm_pow, Real.norm_eq_abs, abs_mul,
      abs_of_pos Real.two_pi_pos]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left (abs_le.2 hξ) Real.two_pi_pos.le) _) (hc₀ k).le
  exact h.continuousAt (Icc_mem_nhds (by linarith [neg_abs_le x]) (by linarith [le_abs_self x]))

/-- The symbol grows faster than every polynomial. -/
theorem pow_le_symbol (k : ℕ) (ξ : ℝ) :
    ξ ^ (2 * k) ≤ (c k * (2 * π) ^ (2 * k))⁻¹ * symbol c ξ := by
  have h : 0 < c k * (2 * π) ^ (2 * k) := mul_pos (hc₀ k) (by positivity)
  rw [inv_mul_eq_div, le_div_iff₀ h]
  refine (le_of_eq ?_).trans (le_symbol hc₀ hc k ξ)
  rw [mul_pow (2 * π) ξ]
  ring

theorem continuous_inv_symbol : Continuous fun ξ ↦ ((symbol c ξ)⁻¹ : ℂ) :=
  (Complex.continuous_ofReal.comp (continuous_symbol hc₀ hc)).inv₀ fun ξ ↦
    Complex.ofReal_ne_zero.2 (symbol_pos hc₀ hc ξ).ne'

theorem integrable_pow_mul_inv_symbol (n : ℕ) :
    Integrable fun ξ : ℝ ↦ ‖ξ‖ ^ n * ‖((symbol c ξ)⁻¹ : ℂ)‖ := by
  let D (k : ℕ) : ℝ := (c k * (2 * π) ^ (2 * k))⁻¹
  have h₁ (m : ℕ) (ξ : ℝ) : |ξ| ^ m ≤ (D 0 + D m) * symbol c ξ := by
    have h₂ : |ξ| ^ m ≤ 1 + ξ ^ (2 * m) := by
      have h₃ : ξ ^ (2 * m) = (|ξ| ^ m) ^ 2 := by
        rw [← pow_mul, mul_comm m 2, pow_mul, pow_mul, sq_abs]
      rw [h₃]
      nlinarith [sq_nonneg (|ξ| ^ m - 1 / 2)]
    have h₄ := pow_le_symbol hc₀ hc 0 ξ
    rw [mul_zero, pow_zero] at h₄
    rw [add_mul]
    refine h₂.trans (add_le_add ?_ (pow_le_symbol hc₀ hc m ξ))
    simpa only [D, mul_zero] using h₄
  refine ((integrable_inv_one_add_sq).const_mul (D 0 + D n + (D 0 + D (n + 2)))).mono' ?_ ?_
  · exact ((continuous_norm.pow n).mul (continuous_inv_symbol hc₀ hc).norm).aestronglyMeasurable
  · refine .of_forall fun ξ ↦ ?_
    have hs := symbol_pos hc₀ hc ξ
    rw [Real.norm_of_nonneg (by positivity), norm_inv, Complex.norm_real, Real.norm_of_nonneg hs.le,
      Real.norm_eq_abs, ← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ hs (by positivity)]
    calc |ξ| ^ n * (1 + ξ ^ 2) = |ξ| ^ n + |ξ| ^ (n + 2) := by rw [pow_add, sq_abs]; ring
      _ ≤ (D 0 + D n) * symbol c ξ + (D 0 + D (n + 2)) * symbol c ξ :=
        add_le_add (h₁ n ξ) (h₁ (n + 2) ξ)
      _ = (D 0 + D n + (D 0 + D (n + 2))) * symbol c ξ := by ring

theorem integrable_inv_symbol : Integrable fun ξ : ℝ ↦ ((symbol c ξ)⁻¹ : ℂ) := by
  refine (integrable_norm_iff (continuous_inv_symbol hc₀ hc).aestronglyMeasurable).1 ?_
  simpa only [pow_zero, one_mul] using integrable_pow_mul_inv_symbol hc₀ hc 0

end Symbol

/-- The Fourier transform of the inverse of the symbol of `Q_c`. If `0 < c k ≤ 1 / (2k)!` for all
`k`, it is a smooth function (`contDiff_fundamentalSolution`). In the sense of distributions it is
then a fundamental solution of `Q_c`. This is not proved here. For the use in this library see
`integral_fundamentalSolution_mul_evenOp`. If the inverse of the symbol is not integrable, the value
is zero by convention. -/
noncomputable def fundamentalSolution (c : ℕ → ℝ) : ℝ → ℂ := 𝓕 fun ξ : ℝ ↦ ((symbol c ξ)⁻¹ : ℂ)

theorem contDiff_fundamentalSolution {c : ℕ → ℝ} (hc₀ : ∀ k, 0 < c k)
    (hc : ∀ k, c k ≤ ((2 * k).factorial : ℝ)⁻¹) : ContDiff ℝ ∞ (fundamentalSolution c) :=
  Real.contDiff_fourier fun n _ ↦ integrable_pow_mul_inv_symbol hc₀ hc n

section Transform

variable {c : ℕ → ℝ} {f : ℝ → ℂ} {a : ℝ}

/-- The Fourier transform of `Q_c f` is the product of the symbol of `Q_c` with the Fourier
transform of `f`, if `f` is smooth and vanishes for `|u| > a`, the numbers `c k` are positive, and
the term with the index `k` of the series `Q_c f` is bounded by `(1 / 2) ^ k` for all large `k`,
uniformly in `u`. -/
theorem fourier_evenOp (hf : ContDiff ℝ ∞ f) (hfa : ∀ u, a < |u| → f u = 0) (hc₀ : ∀ k, 0 < c k)
    (hcf : ∀ᶠ k in atTop, ∀ u, c k * ‖iteratedDeriv (2 * k) f u‖ ≤ (1 / 2) ^ k) (ξ : ℝ) :
    𝓕 (evenOp c f) ξ = symbol c ξ * 𝓕 f ξ := by
  have hcont (n : ℕ) : Continuous (iteratedDeriv n f) :=
    hf.continuous_iteratedDeriv n (by exact_mod_cast le_top)
  have hsupp (n : ℕ) : HasCompactSupport (iteratedDeriv n f) :=
    .intro (isCompact_Icc (a := -a) (b := a)) fun u hu ↦ iteratedDeriv_eq_zero hfa n
      (not_le.1 fun h ↦ hu (abs_le.1 h))
  have hint (n : ℕ) : Integrable (iteratedDeriv n f) :=
    (hcont n).integrable_of_hasCompactSupport (hsupp n)
  let T (k : ℕ) (v : ℝ) : ℂ := 𝐞 (-(v * ξ)) • ((-1) ^ k * c k) • iteratedDeriv (2 * k) f v
  have hTint (k : ℕ) : Integrable (T k) := by
    refine ((Real.fourierIntegral_convergent_iff ξ).2
      ((hint (2 * k)).smul ((-1) ^ k * c k))).congr (.of_forall fun v ↦ ?_)
    simp only [T, Pi.smul_apply, RCLike.inner_apply, conj_trivial, mul_comm ξ v]
  have hTn (k : ℕ) (v : ℝ) : ‖T k v‖ = c k * ‖iteratedDeriv (2 * k) f v‖ := by
    rw [Circle.norm_smul, norm_smul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Real.norm_of_nonneg (hc₀ k).le]
  have hTsum : Summable fun k ↦ ∫ v, ‖T k v‖ := by
    refine .of_norm_bounded_eventually_nat
      (summable_geometric_two.mul_right (volume.real (Icc (-a) a))) ?_
    filter_upwards [hcf] with k hk
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc (-a) a) fun v hv ↦ by
      rw [hTn, iteratedDeriv_eq_zero hfa _ (not_le.1 fun h ↦ hv (abs_le.1 h)), norm_zero, mul_zero]]
    refine norm_setIntegral_le_of_norm_le_const measure_Icc_lt_top fun v _ ↦ ?_
    rw [norm_norm, hTn]
    exact hk v
  have hT (k : ℕ) : ∫ v, T k v = ((c k * (2 * π * ξ) ^ (2 * k) : ℝ) : ℂ) * 𝓕 f ξ := by
    have h₁ := congrFun (Real.fourier_iteratedDeriv (N := ⊤) (n := 2 * k) hf (fun n _ ↦ hint n)
      (by exact_mod_cast le_top)) ξ
    rw [Real.fourier_real_eq] at h₁
    simp only [T, smul_comm (𝐞 _) ((-1) ^ k * c k)]
    rw [integral_smul, h₁, Complex.real_smul, smul_eq_mul, ← mul_assoc]
    congr 1
    have h₂ : (2 * π * Complex.I * ξ) ^ (2 * k) = (-1) ^ k * (2 * π * ξ) ^ (2 * k) := by
      rw [pow_mul, pow_mul, ← mul_pow]
      congr 1
      ring_nf
      rw [Complex.I_sq]
      ring
    have h₃ : ((-1) ^ k * (-1) ^ k : ℂ) = 1 := by rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    rw [h₂]
    push_cast
    linear_combination (c k * (2 * π * ξ) ^ (2 * k) : ℂ) * h₃
  have h := (hasSum_integral_of_summable_integral_norm hTint hTsum).tsum_eq
  rw [Real.fourier_real_eq]
  calc ∫ v, 𝐞 (-(v * ξ)) • evenOp c f v = ∫ v, ∑' k, T k v :=
        integral_congr_ae (.of_forall fun v ↦ (tsum_const_smul' _).symm)
    _ = ∑' k, ((c k * (2 * π * ξ) ^ (2 * k) : ℝ) : ℂ) * 𝓕 f ξ := by rw [← h]; exact tsum_congr hT
    _ = symbol c ξ * 𝓕 f ξ := by rw [tsum_mul_right, symbol, Complex.ofReal_tsum]

end Transform

end SmoothKernels
