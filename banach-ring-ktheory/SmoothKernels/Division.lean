module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Fourier.Inversion
public import SmoothKernels.Symbol

/-!
# Division by a smooth kernel with compact support

Let `F i (u, p)` be countably many smooth functions on `ℝ × P` which vanish for `|u| > a`, where `P`
is a real normed space of finite dimension. There are a differential operator `Q_c` of infinite
order and one smooth function `x (u, w)` with compact support such that
`F i (u, p) = ∫ x (u, w) (Q_c F i) (w, p) dw` for all `i`, where the functions `Q_c F i` are smooth
in both variables (`exists_kernel_division`) and vanish for `|u| > a` (`evenOp_eq_zero`). Moreover a
continuous function `g` on the line which vanishes for `|w| > a` is zero if `∫ x (u, w) g(w) dw = 0`
for all `u`.

For the proof let `E` be the Fourier transform of the inverse of the symbol of `Q_c`, which is
called `fundamentalSolution c`. The formula `∫ E (w - u) (Q_c f) (w) dw = f u` holds for the
functions `f u = F i (u, p)`, because the Fourier transform of `Q_c f` is the product of the symbol
with the Fourier transform of `f` (`fourier_evenOp`). The function `x (u, w)` is `E (w - u)`,
multiplied by a cutoff in both variables.
-/

@[expose] public section

open Filter MeasureTheory Metric Real Set Topology
open scoped ContDiff FourierTransform InnerProductSpace

namespace SmoothKernels

theorem continuous_fourier {g : ℝ → ℂ} (hg : Integrable g) : Continuous (𝓕 g) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hg

section Convolution

variable {c : ℕ → ℝ} (hc₀ : ∀ k, 0 < c k) (hc : ∀ k, c k ≤ ((2 * k).factorial : ℝ)⁻¹)
include hc₀ hc

theorem integrable_inv_symbol_mul_fourier {g : ℝ → ℂ} (hg : Integrable g) :
    Integrable fun ξ ↦ ((symbol c ξ)⁻¹ : ℂ) * 𝓕 g ξ :=
  (integrable_inv_symbol hc₀ hc).mul_bdd (continuous_fourier hg).aestronglyMeasurable
    (.of_forall fun ξ ↦ Real.norm_fourier_le_integral_norm g ξ)

/-- The convolution with `fundamentalSolution c` in terms of the Fourier transform, for
`0 < c k ≤ 1 / (2k)!`. -/
theorem integral_fundamentalSolution_mul {g : ℝ → ℂ} (hg : Integrable g) (u : ℝ) :
    ∫ w, fundamentalSolution c (w - u) * g w = 𝓕⁻ (fun ξ ↦ ((symbol c ξ)⁻¹ : ℂ) * 𝓕 g ξ) u := by
  let h (ξ : ℝ) : ℂ := 𝐞 (ξ * u) • ((symbol c ξ)⁻¹ : ℂ)
  have hh : Integrable h := by
    refine ((Real.fourierIntegral_convergent_iff (-u)).2 (integrable_inv_symbol hc₀ hc)).congr
      (.of_forall fun ξ ↦ ?_)
    simp only [h, RCLike.inner_apply, conj_trivial, neg_mul, neg_neg, mul_comm u ξ]
  have h₁ (w : ℝ) : 𝓕 h w = fundamentalSolution c (w - u) := by
    rw [fundamentalSolution, Real.fourier_real_eq, Real.fourier_real_eq]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    change 𝐞 (-(ξ * w)) • 𝐞 (ξ * u) • ((symbol c ξ)⁻¹ : ℂ) =
      𝐞 (-(ξ * (w - u))) • ((symbol c ξ)⁻¹ : ℂ)
    rw [smul_smul, ← AddChar.map_add_eq_mul]
    congr 2
    ring
  have h₂ : ∫ w, 𝓕 h w • g w = ∫ ξ, h ξ • 𝓕 g ξ := by
    simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
      Real.continuous_fourierChar continuous_inner hh hg
  calc ∫ w, fundamentalSolution c (w - u) * g w = ∫ w, 𝓕 h w • g w := by simp only [h₁, smul_eq_mul]
    _ = ∫ ξ, h ξ • 𝓕 g ξ := h₂
    _ = 𝓕⁻ (fun ξ ↦ ((symbol c ξ)⁻¹ : ℂ) * 𝓕 g ξ) u := by
      rw [Real.fourierInv_eq]
      refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
      simp only [h, RCLike.inner_apply, conj_trivial, mul_comm u ξ, smul_eq_mul, smul_mul_assoc]

/-- Let `0 < c k ≤ 1 / (2k)!` for all `k`. A continuous function `g` which vanishes for `|u| > a` is
zero if its convolution with `fundamentalSolution c` vanishes for `|u| ≤ a`. -/
theorem eq_zero_of_integral_fundamentalSolution_mul {g : ℝ → ℂ} (hg : Continuous g) {a : ℝ}
    (hga : ∀ u, a < |u| → g u = 0)
    (h : ∀ u, |u| ≤ a → ∫ w, fundamentalSolution c (w - u) * g w = 0) : g = 0 := by
  have hgi : Integrable g := hg.integrable_of_hasCompactSupport
    (.intro (isCompact_Icc (a := -a) (b := a)) fun u hu ↦ hga u (not_le.1 fun h ↦ hu (abs_le.1 h)))
  have hG := integrable_inv_symbol_mul_fourier hc₀ hc hgi
  -- the integral of `|𝓕 g| ^ 2 / symbol` vanishes
  have h₁ : ∫ ξ, ⟪𝓕 g ξ, ((symbol c ξ)⁻¹ : ℂ) * 𝓕 g ξ⟫_ℂ = 0 := by
    have h₂ : ∫ ξ, ⟪𝓕 g ξ, ((symbol c ξ)⁻¹ : ℂ) * 𝓕 g ξ⟫_ℂ =
        ∫ u, ⟪g u, 𝓕⁻ (fun ξ ↦ ((symbol c ξ)⁻¹ : ℂ) * 𝓕 g ξ) u⟫_ℂ := by
      simpa using! VectorFourier.integral_sesq_fourierIntegral_eq_neg_flip (innerSL ℂ)
        (L := innerₗ ℝ) Real.continuous_fourierChar continuous_inner hgi hG
    rw [h₂]
    refine integral_eq_zero_of_ae (.of_forall fun u ↦ ?_)
    change ⟪g u, 𝓕⁻ (fun ξ ↦ ((symbol c ξ)⁻¹ : ℂ) * 𝓕 g ξ) u⟫_ℂ = 0
    by_cases hu : |u| ≤ a
    · rw [← integral_fundamentalSolution_mul hc₀ hc hgi, h u hu, inner_zero_right]
    · rw [hga u (not_le.1 hu), inner_zero_left]
  have h₃ (ξ : ℝ) : ⟪𝓕 g ξ, ((symbol c ξ)⁻¹ : ℂ) * 𝓕 g ξ⟫_ℂ =
      (((symbol c ξ)⁻¹ * ‖𝓕 g ξ‖ ^ 2 : ℝ) : ℂ) := by
    rw [← smul_eq_mul, inner_smul_right, inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  simp only [h₃] at h₁
  rw [integral_complex_ofReal, Complex.ofReal_eq_zero] at h₁
  -- hence `𝓕 g` vanishes
  have h₄ : 𝓕 g = 0 := by
    have h₅ : Integrable fun ξ ↦ (symbol c ξ)⁻¹ * ‖𝓕 g ξ‖ ^ 2 := by
      refine (hG.norm.mul_bdd (continuous_fourier hgi).norm.aestronglyMeasurable
        (c := ∫ v, ‖g v‖) (.of_forall fun ξ ↦ ?_)).congr (.of_forall fun ξ ↦ ?_)
      · rw [norm_norm]
        exact Real.norm_fourier_le_integral_norm g ξ
      · change ‖((symbol c ξ)⁻¹ : ℂ) * 𝓕 g ξ‖ * ‖𝓕 g ξ‖ = _
        rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (symbol_pos hc₀ hc ξ).le]
        ring
    have h₆ : Continuous fun ξ ↦ (symbol c ξ)⁻¹ * ‖𝓕 g ξ‖ ^ 2 :=
      ((continuous_symbol hc₀ hc).inv₀ fun ξ ↦ (symbol_pos hc₀ hc ξ).ne').mul
        ((continuous_fourier hgi).norm.pow 2)
    have h₇ := (h₆.ae_eq_iff_eq volume continuous_const).1 ((integral_eq_zero_iff_of_nonneg
      (fun ξ ↦ mul_nonneg (inv_nonneg.2 (symbol_pos hc₀ hc ξ).le) (sq_nonneg _)) h₅).1 h₁)
    funext ξ
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1
      (congrFun h₇ ξ)).resolve_left (inv_ne_zero (symbol_pos hc₀ hc ξ).ne')))
  rw [← hg.fourierInv_fourier_eq hgi (by rw [h₄]; exact integrable_zero _ _ _), h₄]
  funext u
  simp [Real.fourierInv_eq]

/-- Let `0 < c k ≤ 1 / (2k)!` for all `k`. The convolution with `fundamentalSolution c` recovers `f`
from `Q_c f`, if `f` is smooth and vanishes for `|u| > a`, and the terms of the series `Q_c f`
satisfy the bound in `fourier_evenOp`. The continuity of `Q_c f` follows from the other hypotheses,
but it is known where the theorem is used. -/
theorem integral_fundamentalSolution_mul_evenOp {f : ℝ → ℂ} {a : ℝ} (hf : ContDiff ℝ ∞ f)
    (hfa : ∀ u, a < |u| → f u = 0) (hcf : ∀ᶠ k in atTop, ∀ u,
      c k * ‖iteratedDeriv (2 * k) f u‖ ≤ (1 / 2) ^ k) (hY : Continuous (evenOp c f)) (u : ℝ) :
    ∫ w, fundamentalSolution c (w - u) * evenOp c f w = f u := by
  have hK {g : ℝ → ℂ} (hg : ∀ u, a < |u| → g u = 0) : HasCompactSupport g :=
    .intro (isCompact_Icc (a := -a) (b := a)) fun u hu ↦ hg u (not_le.1 fun h ↦ hu (abs_le.1 h))
  have h₁ : (fun ξ ↦ ((symbol c ξ)⁻¹ : ℂ) * 𝓕 (evenOp c f) ξ) = 𝓕 f := by
    funext ξ
    rw [fourier_evenOp hf hfa hc₀ hcf, inv_mul_cancel_left₀
      (Complex.ofReal_ne_zero.2 (symbol_pos hc₀ hc ξ).ne')]
  have h₂ : Integrable (𝓕 f) := by
    have h₃ := (𝓕 ((hK hfa).toSchwartzMap hf)).integrable (μ := volume)
    rwa [SchwartzMap.fourier_coe] at h₃
  rw [integral_fundamentalSolution_mul hc₀ hc (hY.integrable_of_hasCompactSupport
    (hK fun u ↦ evenOp_eq_zero c hfa)), h₁, hf.continuous.fourierInv_fourier_eq
      (hf.continuous.integrable_of_hasCompactSupport (hK hfa)) h₂]

end Convolution

/-- **Division by a smooth kernel.** Let `F i (u, p)` be countably many smooth functions on `ℝ × P`
which vanish for `|u| > a`, where `P` has finite dimension. There are a smooth function `x` on
`ℝ × ℝ` with compact support and a sequence `c` such that the functions `Q_c F i` are smooth in both
variables and `∫ x (u, w) (Q_c F i) (w, p) dw = F i (u, p)`. Moreover, a continuous function `g`
which vanishes for `|w| > a` is zero if `∫ x (u, w) g(w) dw = 0` for all `u`.

In the proof the numbers `c k` are positive and the series `Q_c F i` converge absolutely. The
statement does not contain this, because it is not needed later. -/
theorem exists_kernel_division {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] {ι : Type*} [Countable ι] {a : ℝ} {F : ι → ℝ × P → ℂ}
    (hF : ∀ i, ContDiff ℝ ∞ (F i)) (hFa : ∀ i u p, a < |u| → F i (u, p) = 0) :
    ∃ (x : ℝ × ℝ → ℂ) (c : ℕ → ℝ), ContDiff ℝ ∞ x ∧ HasCompactSupport x ∧
      (∀ i, ContDiff ℝ ∞ fun q : ℝ × P ↦ evenOp c (fun u ↦ F i (u, q.2)) q.1) ∧
      (∀ i u p, ∫ w, x (u, w) * evenOp c (fun u ↦ F i (u, p)) w = F i (u, p)) ∧
      ∀ g : ℝ → ℂ, Continuous g → (∀ u, a < |u| → g u = 0) →
        (∀ u, ∫ w, x (u, w) * g w = 0) → g = 0 := by
  obtain ⟨c, hc₀, hc, h⟩ := exists_contDiff_evenOp hF hFa (b := fun k ↦ ((2 * k).factorial : ℝ)⁻¹)
    fun k ↦ by positivity
  -- a cutoff which is `1` for `|u| ≤ a`
  let σ : ContDiffBump (0 : ℝ) := ⟨|a| + 1, |a| + 2, by positivity, by linarith⟩
  have hσ {u : ℝ} (hu : |u| ≤ a) : σ u = 1 := by
    refine σ.one_of_mem_closedBall ?_
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
    exact hu.trans ((le_abs_self a).trans (le_add_of_nonneg_right zero_le_one))
  let x (p : ℝ × ℝ) : ℂ := σ p.1 * fundamentalSolution c (p.2 - p.1) * σ p.2
  have hx (g : ℝ → ℂ) (hg : ∀ u, a < |u| → g u = 0) (u : ℝ) :
      ∫ w, x (u, w) * g w = σ u * ∫ w, fundamentalSolution c (w - u) * g w := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun w ↦ ?_)
    change σ u * fundamentalSolution c (w - u) * σ w * g w =
      σ u * (fundamentalSolution c (w - u) * g w)
    by_cases hw : |w| ≤ a
    · rw [hσ hw, Complex.ofReal_one, mul_one, mul_assoc]
    · rw [hg w (not_le.1 hw), mul_zero, mul_zero, mul_zero]
  have hslice (i : ι) (p : P) : ContDiff ℝ ∞ fun u ↦ F i (u, p) :=
    (hF i).comp (contDiff_id.prodMk contDiff_const)
  refine ⟨x, c, ?_, ?_, fun i ↦ (h i).1, fun i u p ↦ ?_, fun g hg hga h₀ ↦ ?_⟩
  · exact ((Complex.ofRealCLM.contDiff.comp (σ.contDiff.comp contDiff_fst)).mul
      ((contDiff_fundamentalSolution hc₀ hc).comp (contDiff_snd.sub contDiff_fst))).mul
        (Complex.ofRealCLM.contDiff.comp (σ.contDiff.comp contDiff_snd))
  · refine .intro ((isCompact_closedBall (0 : ℝ) (|a| + 2)).prod
      (isCompact_closedBall (0 : ℝ) (|a| + 2))) fun p hp ↦ ?_
    have hz {u : ℝ} (hu : u ∉ closedBall (0 : ℝ) (|a| + 2)) : σ u = 0 :=
      σ.zero_of_le_dist (not_le.1 hu).le
    change σ p.1 * fundamentalSolution c (p.2 - p.1) * σ p.2 = 0
    by_cases h₁ : p.1 ∈ closedBall (0 : ℝ) (|a| + 2)
    · rw [hz fun h₂ ↦ hp ⟨h₁, h₂⟩, Complex.ofReal_zero, mul_zero]
    · rw [hz h₁, Complex.ofReal_zero, zero_mul, zero_mul]
  · rw [hx _ (fun w ↦ evenOp_eq_zero c fun u ↦ hFa i u p) u,
      integral_fundamentalSolution_mul_evenOp hc₀ hc (hslice i p) (fun u ↦ hFa i u p) ((h i).2 p)
        ((h i).1.continuous.comp (continuous_id.prodMk continuous_const))]
    by_cases hu : |u| ≤ a
    · rw [hσ hu, Complex.ofReal_one, one_mul]
    · rw [hFa i u p (not_le.1 hu), mul_zero]
  · refine eq_zero_of_integral_fundamentalSolution_mul hc₀ hc hg hga fun u hu ↦ ?_
    have h₁ := h₀ u
    rwa [hx g hga, hσ hu, Complex.ofReal_one, one_mul] at h₁

end SmoothKernels
