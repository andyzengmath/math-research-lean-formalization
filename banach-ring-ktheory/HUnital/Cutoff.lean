module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-!
# Cutoff functions for a closed set with uniform bounds

Let `B` be a real normed space of finite dimension, let `C` be a subset of `B`, and let `t > 0`.
There is a smooth function `χ ≥ 0` on `B` which is zero at distance at most `t / 2` from `C` and one
at distance at least `3 t / 2`, and whose derivatives of order `j` are bounded by `c j / t ^ j`,
where the constants `c j` depend neither on `C` nor on `t`. If `C` is invariant under the
translation by `v`, then so is `χ`. See `exists_cutoff`. For empty `C` the distance `infDist x C` is
zero by convention, so that `χ = 0`.

The function `χ` is the convolution of an indicator function with a bump function of radius `t / 2`.
-/

@[expose] public section

open MeasureTheory Metric Set
open scoped ContDiff

namespace HUnital

universe u v

variable {B : Type u} [NormedAddCommGroup B] [NormedSpace ℝ B] {G : Type v} [NormedAddCommGroup G]
  [NormedSpace ℝ G]

/-- The average of the translates of `f` with the weight `g`, that is, the convolution of `g` and
`f`. -/
noncomputable def average [MeasurableSpace B] (μ : Measure B) (g : B → ℝ) (f : B → G) (x : B) : G :=
  ∫ y, g y • f (x - y) ∂μ

section Average

variable [MeasurableSpace B] [BorelSpace B] [FiniteDimensional ℝ B] {μ : Measure B}
  [μ.IsAddHaarMeasure] {g : B → ℝ}

omit [FiniteDimensional ℝ B] [μ.IsAddHaarMeasure] in
theorem contDiff_average (hg : LocallyIntegrable g μ) {f : B → G} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) : ContDiff ℝ ∞ (average μ g f) :=
  hc.contDiff_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) hg hf

theorem fderiv_average (hg : LocallyIntegrable g μ) {f : B → G} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) : fderiv ℝ (average μ g f) = average μ g (fderiv ℝ f) := by
  funext x
  refine (hc.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) hg
    (hf.of_le (by simp)) x).fderiv.trans ?_
  exact integral_congr_ae (.of_forall fun y ↦ ContinuousLinearMap.ext fun v ↦ rfl)

theorem norm_average_le (hg₁ : ∀ y, ‖g y‖ ≤ 1) {f : B → G} (hf : Continuous f)
    (hc : HasCompactSupport f) (x : B) : ‖average μ g f x‖ ≤ ∫ y, ‖f y‖ ∂μ := by
  rw [← integral_sub_left_eq_self (fun y ↦ ‖f y‖) μ x]
  refine norm_integral_le_of_norm_le ((hf.integrable_of_hasCompactSupport hc).comp_sub_left x).norm
    (.of_forall fun y ↦ ?_)
  rw [norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hg₁ y)

/-- The derivatives of the average with a weight between `-1` and `1` are bounded by the integrals
of the norms of the derivatives of `f`, independently of the weight. -/
theorem norm_iteratedFDeriv_average_le (hg : LocallyIntegrable g μ) (hg₁ : ∀ y, ‖g y‖ ≤ 1) (j : ℕ)
    {f : B → G} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (x : B) :
    ‖iteratedFDeriv ℝ j (average μ g f) x‖ ≤ ∫ y, ‖iteratedFDeriv ℝ j f y‖ ∂μ := by
  -- the induction needs a class of spaces which contains `B →L[ℝ] E` with every `E`
  have key (j : ℕ) (E : Type (max u v)) [NormedAddCommGroup E] [NormedSpace ℝ E] (f : B → E)
      (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (x : B) :
      ‖iteratedFDeriv ℝ j (average μ g f) x‖ ≤ ∫ y, ‖iteratedFDeriv ℝ j f y‖ ∂μ := by
    induction j generalizing E with
    | zero => simpa only [norm_iteratedFDeriv_zero] using norm_average_le hg₁ hf.continuous hc x
    | succ j ih =>
      rw [← norm_iteratedFDeriv_fderiv, fderiv_average hg hf hc]
      exact (ih _ _ (hf.fderiv_right (by simp)) (hc.fderiv ℝ)).trans_eq
        (integral_congr_ae (.of_forall fun y ↦ norm_iteratedFDeriv_fderiv))
  cases j with
  | zero => simpa only [norm_iteratedFDeriv_zero] using norm_average_le hg₁ hf.continuous hc x
  | succ j =>
    rw [← norm_iteratedFDeriv_fderiv, fderiv_average hg hf hc]
    exact (key j _ _ (hf.fderiv_right (by simp)) (hc.fderiv ℝ) x).trans_eq
      (integral_congr_ae (.of_forall fun y ↦ norm_iteratedFDeriv_fderiv))

end Average

/-- Cutoff functions for a set `C` at distance `t > 0`. The derivatives of order `j` are bounded by
`c j / t ^ j`, where `c j` depends neither on `C` nor on `t`. -/
theorem exists_cutoff (B : Type u) [NormedAddCommGroup B] [NormedSpace ℝ B]
    [FiniteDimensional ℝ B] :
    ∃ c : ℕ → ℝ, ∀ (C : Set B) (t : ℝ), 0 < t → ∃ χ : B → ℝ, ContDiff ℝ ∞ χ ∧ (∀ x, 0 ≤ χ x) ∧
      (∀ x, infDist x C ≤ t / 2 → χ x = 0) ∧ (∀ x, 3 * t / 2 ≤ infDist x C → χ x = 1) ∧
      (∀ j x, ‖iteratedFDeriv ℝ j χ x‖ ≤ c j * t⁻¹ ^ j) ∧
      ∀ v, (∀ x, x + v ∈ C ↔ x ∈ C) → ∀ x, χ (x + v) = χ x := by
  borelize B
  let μ : Measure B := Measure.addHaar
  let φ : ContDiffBump (0 : B) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  have hφ : ContDiff ℝ ∞ (φ.normed μ) := φ.contDiff_normed
  have hφc : HasCompactSupport (φ.normed μ) := φ.hasCompactSupport_normed
  refine ⟨fun j ↦ ∫ y, ‖iteratedFDeriv ℝ j (φ.normed μ) y‖ ∂μ, fun C t ht ↦ ?_⟩
  -- the weight is the indicator function of the points at distance at least `t`, after scaling
  let s : Set B := {y | t ≤ infDist (t • y) C}
  have hs : MeasurableSet s := (isClosed_le continuous_const
    ((continuous_infDist_pt C).comp (continuous_const_smul t))).measurableSet
  let g : B → ℝ := s.indicator fun _ ↦ 1
  have hg : LocallyIntegrable g μ := (locallyIntegrable_const (1 : ℝ)).indicator hs
  have hg₁ (y : B) : ‖g y‖ ≤ 1 := (norm_indicator_le_norm_self _ _).trans (by simp)
  have hg₀ (y : B) : 0 ≤ g y := indicator_nonneg (fun _ _ ↦ zero_le_one) y
  -- the values of the bump function vanish outside the ball of radius `1 / 2`
  have h₀ (x y : B) (hxy : φ.normed μ (t⁻¹ • x - y) ≠ 0) : dist x (t • y) < t / 2 := by
    have h : t⁻¹ • x - y ∈ ball (0 : B) (1 / 2) := by
      rw [← φ.support_normed_eq (μ := μ)]
      exact hxy
    rw [mem_ball_zero_iff] at h
    have h' : x - t • y = t • (t⁻¹ • x - y) := by rw [smul_sub, smul_inv_smul₀ ht.ne']
    rw [dist_eq_norm, h', norm_smul, Real.norm_of_nonneg ht.le]
    calc t * ‖t⁻¹ • x - y‖ < t * (1 / 2) := by gcongr
      _ = t / 2 := by ring
  have hc := contDiff_average hg hφ hφc
  refine ⟨fun x ↦ average μ g (φ.normed μ) (t⁻¹ • x), hc.comp (contDiff_const_smul _), fun x ↦ ?_,
    fun x hx ↦ ?_, fun x hx ↦ ?_, fun j x ↦ ?_, fun v hv x ↦ ?_⟩
  · exact integral_nonneg fun y ↦ mul_nonneg (hg₀ y) (φ.nonneg_normed _)
  · refine integral_eq_zero_of_ae (.of_forall fun y ↦ ?_)
    by_contra h
    have h₁ := h₀ x y (right_ne_zero_of_mul h)
    have h₂ : y ∈ s := by
      by_contra hy
      exact h (by simp [g, indicator_of_notMem hy])
    have h₃ : infDist (t • y) C ≤ infDist x C + dist (t • y) x := infDist_le_infDist_add_dist
    rw [dist_comm] at h₃
    have h₄ : t ≤ infDist (t • y) C := h₂
    linarith
  · have h (y : B) : g y • φ.normed μ (t⁻¹ • x - y) = φ.normed μ (t⁻¹ • x - y) := by
      by_cases h : φ.normed μ (t⁻¹ • x - y) = 0
      · rw [h, smul_zero]
      have h₁ := h₀ x y h
      have h₂ : infDist x C ≤ infDist (t • y) C + dist x (t • y) := infDist_le_infDist_add_dist
      have h₃ : y ∈ s := show t ≤ infDist (t • y) C by linarith
      simp [g, indicator_of_mem h₃]
    change ∫ y, g y • φ.normed μ (t⁻¹ • x - y) ∂μ = 1
    rw [integral_congr_ae (.of_forall h), integral_sub_left_eq_self (φ.normed μ) μ,
      φ.integral_normed]
  · have h : iteratedFDeriv ℝ j (fun x ↦ average μ g (φ.normed μ) (t⁻¹ • x)) x =
        (iteratedFDeriv ℝ j (average μ g (φ.normed μ)) (t⁻¹ • x)).compContinuousLinearMap
          fun _ ↦ t⁻¹ • ContinuousLinearMap.id ℝ B :=
      (t⁻¹ • ContinuousLinearMap.id ℝ B).iteratedFDeriv_comp_right hc x (by exact_mod_cast le_top)
    rw [h]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have h₁ : ‖t⁻¹ • ContinuousLinearMap.id ℝ B‖ ≤ t⁻¹ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ht.le)]
      exact mul_le_of_le_one_right (inv_nonneg.2 ht.le) ContinuousLinearMap.norm_id_le
    have h₂ := norm_iteratedFDeriv_average_le hg hg₁ j hφ hφc (t⁻¹ • x)
    gcongr
  · have h (y : B) : g (y + t⁻¹ • v) = g y := by
      have h₁ : infDist (t • (y + t⁻¹ • v)) C = infDist (t • y) C := by
        rw [smul_add, smul_inv_smul₀ ht.ne']
        have h₂ : C = (fun x ↦ x + v) '' C := by
          ext x
          refine ⟨fun hx ↦ ⟨x - v, (hv _).1 (by rwa [sub_add_cancel]), sub_add_cancel _ _⟩, ?_⟩
          rintro ⟨x, hx, rfl⟩
          exact (hv x).2 hx
        conv_lhs => rw [h₂]
        exact infDist_image (isometry_add_right v)
      have h₂ : y + t⁻¹ • v ∈ s ↔ y ∈ s := by simp only [s, mem_ofPred_eq, h₁]
      by_cases hy : y ∈ s
      · simp only [g, indicator_of_mem hy, indicator_of_mem (h₂.2 hy)]
      · simp only [g, indicator_of_notMem hy, indicator_of_notMem (mt h₂.1 hy)]
    change ∫ y, g y • φ.normed μ (t⁻¹ • (x + v) - y) ∂μ = ∫ y, g y • φ.normed μ (t⁻¹ • x - y) ∂μ
    rw [← integral_add_right_eq_self _ (t⁻¹ • v)]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    change g (y + t⁻¹ • v) • φ.normed μ (t⁻¹ • (x + v) - (y + t⁻¹ • v)) = _
    rw [h, smul_add, add_sub_add_right_eq_sub]

end HUnital
