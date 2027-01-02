module

public import Resolution.Analysis.Growth
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Fourier coefficients of smooth functions with parameters

Let `f` be a smooth function with compact support on `X × ℝ` which vanishes for `|s| > a`, where
`a < π`. Its Fourier coefficients in the real variable are smooth functions on `X`, and they decay
rapidly together with all their derivatives (`rapidDecay_fourierCoefficient`). A smooth real
function on the line with support in `[-a, a]` is the sum of its Fourier series on `(-π, π)`
(`hasSum_fourierCoefficient`). The series is written with the frequencies `n ≥ 0` and real parts.
-/

@[expose] public section

noncomputable section

open Function Set
open scoped ContDiff Real

namespace Resolution

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The Fourier coefficient of a function on `[-π, π]` at the frequency `n`, without the factor
`1 / (2 π)`. -/
def fourierCoefficient (f : ℝ → ℂ) (n : ℕ) : ℂ :=
  ∫ s in (-π)..π, f s * Complex.exp (-(n * s * Complex.I))

private theorem contDiff_integrand {f : X × ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (n : ℕ) :
    ContDiff ℝ ∞ fun q : X × ℝ ↦ f q * Complex.exp (-(n * q.2 * Complex.I)) := by
  have real : ContDiff ℝ ∞ fun q : X × ℝ ↦ (q.2 : ℂ) := Complex.ofRealCLM.contDiff.comp contDiff_snd
  exact hf.mul (((contDiff_const.mul real).mul contDiff_const).neg.cexp)

private theorem norm_exp_neg (n : ℕ) (s : ℝ) : ‖Complex.exp (-(n * s * Complex.I))‖ = 1 := by
  rw [show -((n : ℂ) * s * Complex.I) = ((-(n * s) : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- Integration by parts: the coefficient of the derivative is `i n` times the coefficient. -/
private theorem fourierCoefficient_fderiv {f : X × ℝ → ℂ} (hf : ContDiff ℝ ∞ f) {a : ℝ} (ha : a < π)
    (zero : ∀ x s, a < |s| → f (x, s) = 0) (n : ℕ) (x : X) :
    fourierCoefficient (fun s ↦ fderiv ℝ f (x, s) (0, 1)) n =
      (n * Complex.I) * fourierCoefficient (fun s ↦ f (x, s)) n := by
  have diff (s : ℝ) : HasDerivAt (fun s ↦ f (x, s)) (fderiv ℝ f (x, s) (0, 1)) s :=
    ((hf.differentiable (by simp)).differentiableAt.hasFDerivAt (x := (x, s))).comp_hasDerivAt s
      ((hasDerivAt_const s x).prodMk (hasDerivAt_id s))
  have diff' (s : ℝ) : HasDerivAt (fun s : ℝ ↦ Complex.exp (-(n * s * Complex.I)))
      (-(n * Complex.I) * Complex.exp (-(n * s * Complex.I))) s := by
    have := (((Complex.ofRealCLM.hasDerivAt (x := s)).const_mul (n : ℂ)).mul_const
      Complex.I).neg.cexp
    simpa [mul_comm] using this
  have cts : Continuous fun s ↦ fderiv ℝ f (x, s) (0, 1) :=
    ((hf.continuous_fderiv (by simp)).clm_apply continuous_const).comp
      (continuous_const.prodMk continuous_id)
  have parts := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := -π) (b := π)
    (fun s _ ↦ diff s) (fun s _ ↦ diff' s) (cts.intervalIntegrable _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [zero x π (by rwa [abs_of_pos Real.pi_pos]),
    zero x (-π) (by rwa [abs_neg, abs_of_pos Real.pi_pos])] at parts
  simp only [mul_left_comm (f _), intervalIntegral.integral_const_mul] at parts
  rw [fourierCoefficient, fourierCoefficient]
  linear_combination parts

/-- **Rapid decay of Fourier coefficients with parameters.** Let `f` be a smooth function with
compact support on `X × ℝ` which vanishes for `|s| > a`, where `a < π`. Then its Fourier
coefficients in the second variable are smooth functions of the first variable, and they decay
rapidly with all derivatives. -/
theorem rapidDecay_fourierCoefficient {f : X × ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (supp : HasCompactSupport f) {a : ℝ} (ha : a < π) (zero : ∀ x s, a < |s| → f (x, s) = 0) :
    RapidDecay fun n x ↦ fourierCoefficient (fun s ↦ f (x, s)) n := by
  have smooth {f : X × ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (n : ℕ) :
      ContDiff ℝ ∞ fun x ↦ fourierCoefficient (fun s ↦ f (x, s)) n :=
    ContDiff.parametric_intervalIntegral (contDiff_integrand hf n)
  refine ⟨smooth hf, fun k m ↦ ?_⟩
  induction m generalizing f with
  | zero =>
    obtain ⟨C, hC⟩ := (supp.iteratedFDeriv (𝕜 := ℝ) k).exists_bound_of_continuous
      (hf.continuous_iteratedFDeriv (by simp))
    refine ⟨C * |π - -π|, fun n x ↦ ?_⟩
    rw [pow_zero, mul_one]
    refine norm_iteratedFDeriv_intervalIntegral_le (-π) π k (contDiff_integrand hf n)
      fun θ _ ↦ ?_
    have comm : (fun x ↦ f (x, θ) * Complex.exp (-(n * θ * Complex.I))) =
        fun x ↦ Complex.exp (-(n * θ * Complex.I)) • f (x, θ) := by
      ext x
      rw [smul_eq_mul, mul_comm]
    have smooth' : ContDiff ℝ ∞ fun x ↦ f (x, θ) := hf.comp (contDiff_prodMk_left θ)
    change ‖iteratedFDeriv ℝ k (fun x ↦ f (x, θ) * Complex.exp (-(n * θ * Complex.I))) x‖ ≤ C
    rw [comm, iteratedFDeriv_const_smul_apply' (smooth'.of_le (by simp)).contDiffAt, norm_smul,
      norm_exp_neg, one_mul]
    exact (norm_iteratedFDeriv_left_le hf k x θ).trans (hC _)
  | succ m ih =>
    obtain ⟨C, hC⟩ := ih hf supp zero
    have zero' : ∀ x s, a < |s| → fderiv ℝ f (x, s) (0, 1) = 0 := by
      intro x s hs
      have near : f =ᶠ[nhds (x, s)] fun _ ↦ 0 := by
        have op : IsOpen {q : X × ℝ | a < |q.2|} := isOpen_lt continuous_const (by fun_prop)
        filter_upwards [op.mem_nhds hs] with q hq using zero q.1 q.2 hq
      rw [near.fderiv_eq]
      simp
    obtain ⟨C', hC'⟩ := ih (f := fun q ↦ fderiv ℝ f q (0, 1))
      ((hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)
      (supp.fderiv_apply ℝ (0, 1)) zero'
    refine ⟨C + C', fun n x ↦ ?_⟩
    have key : ‖iteratedFDeriv ℝ k (fun x ↦ fourierCoefficient (fun s ↦ fderiv ℝ f (x, s) (0, 1)) n)
        x‖ = n * ‖iteratedFDeriv ℝ k (fun x ↦ fourierCoefficient (fun s ↦ f (x, s)) n) x‖ := by
      have : (fun x ↦ fourierCoefficient (fun s ↦ fderiv ℝ f (x, s) (0, 1)) n) =
          fun x ↦ (n * Complex.I) • fourierCoefficient (fun s ↦ f (x, s)) n := by
        ext x
        rw [fourierCoefficient_fderiv hf ha zero, smul_eq_mul]
      rw [this, iteratedFDeriv_const_smul_apply' ((smooth hf n).of_le (by simp)).contDiffAt,
        norm_smul, norm_mul, Complex.norm_I, mul_one, Complex.norm_natCast]
    have h₁ := hC n x
    have h₂ := hC' n x
    rw [key] at h₂
    rw [pow_succ]
    linarith

/-- **Fourier series of a smooth function with support in `(-π, π)`.** The series runs over the
frequencies `n ≥ 0`; the terms for `n > 0` are counted twice, because the coefficient at `-n` is the
complex conjugate of the coefficient at `n`. -/
theorem hasSum_fourierCoefficient {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) {a : ℝ} (ha : a < π)
    (zero : ∀ s, a < |s| → φ s = 0) {t : ℝ} (ht : |t| < π) :
    HasSum (fun n : ℕ ↦ (if n = 0 then 1 else 2) / (2 * π) *
      (fourierCoefficient (fun s ↦ φ s) n * Complex.exp (n * t * Complex.I)).re) (φ t) := by
  have : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
  have fine : -π + 2 * π = π := by ring
  have right : φ π = 0 := zero π (by rwa [abs_of_pos Real.pi_pos])
  have left : φ (-π) = 0 := zero (-π) (by rwa [abs_neg, abs_of_pos Real.pi_pos])
  have smooth : ContDiff ℝ ∞ fun s ↦ (φ s : ℂ) := Complex.ofRealCLM.contDiff.comp hφ
  let F : C(AddCircle (2 * π), ℂ) := ⟨AddCircle.liftIco (2 * π) (-π) fun s ↦ (φ s : ℂ),
    AddCircle.liftIco_continuous (by rw [fine, left, right]) smooth.continuous.continuousOn⟩
  have value (s : ℝ) (hs : s ∈ Ioo (-π) π) : F (s : AddCircle (2 * π)) = φ s :=
    AddCircle.liftIco_coe_apply (f := fun s ↦ (φ s : ℂ))
      (by rw [fine]; exact Ioo_subset_Ico_self hs)
  have wave (n : ℤ) (s : ℝ) : (AddCircle.fourier n) (s : AddCircle (2 * π)) =
      Complex.exp (n * s * Complex.I) := by
    rw [AddCircle.fourier_coe_apply]
    congr 1
    have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    push_cast
    field_simp
  -- the Fourier coefficients for all integers
  have coeff (n : ℤ) : AddCircle.fourierCoeff F n = (1 / (2 * π) : ℝ) •
      ∫ s in (-π)..π, (φ s : ℂ) * Complex.exp (-(n * s * Complex.I)) := by
    rw [AddCircle.fourierCoeff_eq_intervalIntegral F n (-π), fine]
    congr 1
    refine intervalIntegral.integral_congr_Ioo_of_le (by linarith [Real.pi_pos]) fun s hs ↦ ?_
    simp only [smul_eq_mul]
    rw [value s hs, wave, mul_comm]
    push_cast
    ring_nf
  have coeff_nat (n : ℕ) : AddCircle.fourierCoeff F n =
      (1 / (2 * π) : ℝ) • fourierCoefficient (fun s ↦ φ s) n := by
    rw [coeff, fourierCoefficient]
    simp only [Int.cast_natCast]
  have coeff_neg (n : ℕ) : AddCircle.fourierCoeff F (-n) =
      (starRingEnd ℂ) (AddCircle.fourierCoeff F n) := by
    rw [coeff, coeff, Complex.real_smul, Complex.real_smul, map_mul, Complex.conj_ofReal,
      ← intervalIntegral.intervalIntegral_conj]
    congr 2
    ext s
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_neg, map_mul, map_mul,
      Complex.conj_ofReal, Complex.conj_I, map_intCast]
    push_cast
    ring_nf
  have summable : Summable fun n : ℕ ↦ AddCircle.fourierCoeff F n := by
    have compact : HasCompactSupport fun q : (Fin 0 → ℝ) × ℝ ↦ (φ q.2 : ℂ) := by
      refine HasCompactSupport.intro (K := univ ×ˢ Icc (-a) a)
        (isCompact_univ.prod isCompact_Icc) fun q hq ↦ ?_
      have : a < |q.2| := by
        by_contra! le
        exact hq ⟨mem_univ _, abs_le.mp le⟩
      rw [zero q.2 this, Complex.ofReal_zero]
    have decay := rapidDecay_fourierCoefficient (X := Fin 0 → ℝ) (f := fun q ↦ (φ q.2 : ℂ))
      (smooth.comp contDiff_snd) compact ha fun _ s hs ↦ by rw [zero s hs, Complex.ofReal_zero]
    simp only [coeff_nat]
    exact (decay.summable 0).const_smul _
  have summable' : Summable fun n : ℤ ↦ AddCircle.fourierCoeff F n := by
    refine Summable.of_nat_of_neg summable ?_
    simp only [coeff_neg]
    exact summable.map (starRingEnd ℂ) Complex.continuous_conj
  have series := (AddCircle.hasSum_fourier_series_apply_of_summable summable'
    (t : AddCircle (2 * π))).nat_add_neg
  rw [value t (abs_lt.mp ht)] at series
  have real := (Complex.hasSum_re series).sub
    (hasSum_ite_eq 0 (AddCircle.fourierCoeff F 0).re)
  have limit : ((φ t : ℂ) + AddCircle.fourierCoeff F 0 •
      (AddCircle.fourier 0) (t : AddCircle (2 * π))).re - (AddCircle.fourierCoeff F 0).re =
        φ t := by
    rw [wave]
    simp
  rw [limit] at real
  convert! real using 1
  ext n
  have conj : AddCircle.fourierCoeff F (-n) •
      (AddCircle.fourier (-n)) (t : AddCircle (2 * π)) = (starRingEnd ℂ)
        (AddCircle.fourierCoeff F n • (AddCircle.fourier n) (t : AddCircle (2 * π))) := by
    rw [coeff_neg, wave, wave, smul_eq_mul, smul_eq_mul, map_mul, ← Complex.exp_conj, map_mul,
      map_mul, Complex.conj_ofReal, Complex.conj_I, map_intCast]
    push_cast
    ring_nf
  rw [conj, Complex.add_re, Complex.conj_re, coeff_nat, wave, smul_eq_mul, smul_mul_assoc,
    Complex.smul_re, Int.cast_natCast, smul_eq_mul]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have zeroth := coeff_nat 0
    rw [Nat.cast_zero] at zeroth
    rw [ite_eq_left rfl, ite_eq_left rfl, zeroth, Complex.smul_re, smul_eq_mul]
    simp
  · rw [ite_eq_right hn.ne', ite_eq_right hn.ne']
    ring

end Resolution
