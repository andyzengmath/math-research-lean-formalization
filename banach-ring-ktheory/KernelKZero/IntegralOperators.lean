module

public import KernelKZero.CompactOperators
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Integral operators with bounded kernels

Let `μ` be an s-finite measure on a measurable space `M`. A kernel is a measurable complex function
`K` on `M × M`. Suppose that it is bounded and vanishes outside `A × A` for a measurable set `A` of
finite measure (`IsBoundedKernel`). Then

`(T f)(u) = ∫ K(u, w) f(w) dμ(w)`

defines a bounded operator `integralOp` on the Hilbert space `L²(M, μ)`, and `‖T‖ ≤ C μ(A)` if
`|K| ≤ C` (`norm_integralOp_le`). If `K`, `L` and `∫ K(u, w) L(w, v) dμ(w)` are three kernels with
these properties, then the operator of the third kernel is the product of the operators of `K` and
`L` (`integralOp_mul`). If such a kernel is a product `f(u) g(v)` with `f` and `g` in `L²`, then its
operator has rank at most one (`integralOp_tensor`).

For a linear space `𝓑` of such kernels the operators define a linear map `kernelOp` on `𝓑`. It is
injective if the kernels are continuous and `μ` is positive on nonempty open sets
(`kernelOp_injective`). The operator of a kernel is compact if the kernel is a uniform limit of
kernels in `𝓑` with compact operators and all differences vanish outside `A × A` for one set `A` of
finite measure (`isCompactOperator_kernelOp`).
-/

@[expose] public section

open InnerProductSpace MeasureTheory Set
open scoped ENNReal

namespace KernelKZero

variable {M : Type*} [MeasurableSpace M] {μ : Measure M}

section Bound

/-- The number `C ≥ 0` is a bound for `|K|`, and the kernel `K` vanishes outside `A × A`, where `A`
is a measurable set of finite measure. -/
structure KernelBound (μ : Measure M) (K : M × M → ℂ) (A : Set M) (C : ℝ) : Prop where
  measurableSet : MeasurableSet A
  measure_ne_top : μ A ≠ ∞
  nonneg : 0 ≤ C
  norm_le (p : M × M) : ‖K p‖ ≤ C
  eq_zero {u w : M} (h : u ∉ A ∨ w ∉ A) : K (u, w) = 0

/-- A measurable and bounded kernel which vanishes outside `A × A` for a measurable set `A` of
finite measure. -/
structure IsBoundedKernel (μ : Measure M) (K : M × M → ℂ) : Prop where
  stronglyMeasurable : StronglyMeasurable K
  exists_bound : ∃ A C, KernelBound μ K A C

variable {A : Set M} {C : ℝ} {K L : M × M → ℂ}

/-- A bounded measurable function which vanishes outside a set of finite measure belongs to `L²`. -/
theorem memLp_of_bound {g : M → ℂ} (hg : AEStronglyMeasurable g μ) (hA : MeasurableSet A)
    (hμA : μ A ≠ ∞) (h : ∀ u, ‖g u‖ ≤ C) (h₀ : ∀ u ∉ A, g u = 0) : MemLp g 2 μ := by
  refine (memLp_indicator_const 2 hA.nullMeasurableSet C (.inr hμA)).mono' hg
    (.of_forall fun u ↦ ?_)
  by_cases hu : u ∈ A
  · rw [indicator_of_mem hu]
    exact h u
  · rw [h₀ u hu, norm_zero, indicator_of_notMem hu]

/-- The bound for the norm in `L²` of a bounded function which vanishes outside a set of finite
measure. -/
theorem norm_toLp_le_of_bound {g : M → ℂ} (hg : MemLp g 2 μ) (hA : MeasurableSet A)
    (hμA : μ A ≠ ∞) (hC : 0 ≤ C) (h : ∀ u, ‖g u‖ ≤ C) (h₀ : ∀ u ∉ A, g u = 0) :
    ‖hg.toLp g‖ ≤ C * √(μ.real A) := by
  have h₁ : ‖hg.toLp g‖ ≤ ‖indicatorConstLp 2 hA hμA C‖ := by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [hg.coeFn_toLp, indicatorConstLp_coeFn (p := 2) (hs := hA) (hμs := hμA) (c := C)]
      with u hu hu'
    rw [hu, hu']
    by_cases hu : u ∈ A
    · rw [indicator_of_mem hu, Real.norm_of_nonneg hC]
      exact h u
    · rw [h₀ u hu, norm_zero]
      exact norm_nonneg _
  refine h₁.trans_eq ?_
  rw [norm_indicatorConstLp (by norm_num) (by norm_num), Real.norm_of_nonneg hC, Real.sqrt_eq_rpow]
  norm_num

end Bound

section Operator

variable {K L : M × M → ℂ} (hK : IsBoundedKernel μ K) (hL : IsBoundedKernel μ L)

include hK in
theorem IsBoundedKernel.memLp_row (u : M) : MemLp (fun w ↦ K (u, w)) 2 μ := by
  obtain ⟨A, C, h⟩ := hK.exists_bound
  exact memLp_of_bound (hK.stronglyMeasurable.comp_measurable
    measurable_prodMk_left).aestronglyMeasurable h.measurableSet h.measure_ne_top
    (fun w ↦ h.norm_le _) fun w hw ↦ h.eq_zero (.inr hw)

include hK in
theorem IsBoundedKernel.integrable_mul (u : M) (f : Lp ℂ 2 μ) :
    Integrable (fun w ↦ K (u, w) * f w) μ :=
  (hK.memLp_row u).integrable_mul (Lp.memLp f)

include hK in
theorem IsBoundedKernel.norm_integral_le {A : Set M} {C : ℝ} (h : KernelBound μ K A C) (u : M)
    (f : Lp ℂ 2 μ) : ‖∫ w, K (u, w) * f w ∂μ‖ ≤ C * √(μ.real A) * ‖f‖ := by
  have hk : MemLp (fun w ↦ star (K (u, w))) 2 μ := (hK.memLp_row u).star
  have h₁ : ∫ w, K (u, w) * f w ∂μ = inner ℂ (hk.toLp _) f := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hk.coeFn_toLp] with w hw
    rw [hw, RCLike.inner_apply, starRingEnd_apply, star_star, mul_comm]
  rw [h₁]
  refine (norm_inner_le_norm _ _).trans ?_
  gcongr
  exact norm_toLp_le_of_bound hk h.measurableSet h.measure_ne_top h.nonneg
    (fun w ↦ by rw [norm_star]; exact h.norm_le _) fun w hw ↦ by
      rw [h.eq_zero (.inr hw), star_zero]

variable [SFinite μ]

include hK in
theorem IsBoundedKernel.memLp_integral (f : Lp ℂ 2 μ) :
    MemLp (fun u ↦ ∫ w, K (u, w) * f w ∂μ) 2 μ := by
  obtain ⟨A, C, h⟩ := hK.exists_bound
  refine memLp_of_bound (C := C * √(μ.real A) * ‖f‖) ?_ h.measurableSet h.measure_ne_top
    (fun u ↦ hK.norm_integral_le h u f) fun u hu ↦ ?_
  · exact (hK.stronglyMeasurable.mul ((Lp.stronglyMeasurable f).comp_measurable
      measurable_snd)).integral_prod_right'.aestronglyMeasurable
  · simp only [h.eq_zero (.inl hu), zero_mul, integral_zero]

/-- The integral operator `(T f)(u) = ∫ K(u, w) f(w) dμ(w)` on `L²(M, μ)`. The equation is true for
almost all `u`, see `integralOp_ae`. -/
noncomputable def integralOp : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  LinearMap.mkContinuousOfExistsBound
    { toFun := fun f ↦ (hK.memLp_integral f).toLp _
      map_add' := fun f g ↦ by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ (.of_forall fun u ↦ ?_)
        rw [Pi.add_apply, ← integral_add (hK.integrable_mul u f) (hK.integrable_mul u g)]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add f g] with w hw
        rw [hw, Pi.add_apply, mul_add]
      map_smul' := fun c f ↦ by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ (.of_forall fun u ↦ ?_)
        rw [Pi.smul_apply, smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c f] with w hw
        rw [hw, Pi.smul_apply, smul_eq_mul, mul_left_comm] } (by
    obtain ⟨A, C, h⟩ := hK.exists_bound
    refine ⟨C * √(μ.real A) * √(μ.real A), fun f ↦ ?_⟩
    refine (norm_toLp_le_of_bound (hK.memLp_integral f) h.measurableSet h.measure_ne_top
      (by have := h.nonneg; positivity) (fun u ↦ hK.norm_integral_le h u f) fun u hu ↦ ?_).trans_eq
        (by ring)
    simp only [h.eq_zero (.inl hu), zero_mul, integral_zero])

theorem integralOp_ae (f : Lp ℂ 2 μ) :
    integralOp hK f =ᵐ[μ] fun u ↦ ∫ w, K (u, w) * f w ∂μ :=
  (hK.memLp_integral f).coeFn_toLp

/-- Let `A` be a measurable set of finite measure. If `|K| ≤ C` for a number `C ≥ 0` and `K`
vanishes outside `A × A`, then the norm of the integral operator is at most `C μ(A)`. -/
theorem norm_integralOp_le {A : Set M} {C : ℝ} (h : KernelBound μ K A C) :
    ‖integralOp hK‖ ≤ C * μ.real A := by
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg h.nonneg measureReal_nonneg) fun f ↦ ?_
  refine (norm_toLp_le_of_bound (hK.memLp_integral f) h.measurableSet h.measure_ne_top
    (by have := h.nonneg; positivity) (fun u ↦ hK.norm_integral_le h u f) fun u hu ↦ ?_).trans_eq ?_
  · simp only [h.eq_zero (.inl hu), zero_mul, integral_zero]
  · have h₀ := Real.mul_self_sqrt (measureReal_nonneg (μ := μ) (s := A))
    linear_combination C * ‖f‖ * h₀

/-- An operator which is given by the integral with the kernel `K` is equal to `integralOp`. -/
theorem eq_integralOp {S : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}
    (h : ∀ f : Lp ℂ 2 μ, S f =ᵐ[μ] fun u ↦ ∫ w, K (u, w) * f w ∂μ) : S = integralOp hK :=
  ContinuousLinearMap.ext fun f ↦ Lp.ext ((h f).trans (integralOp_ae hK f).symm)

include hK hL in
/-- Fubini's theorem for the product of two integral operators. -/
theorem integral_mul_integral (u : M) (f : Lp ℂ 2 μ) :
    ∫ w, K (u, w) * ∫ v, L (w, v) * f v ∂μ ∂μ =
      ∫ v, (∫ w, K (u, w) * L (w, v) ∂μ) * f v ∂μ := by
  obtain ⟨A, C, hA⟩ := hK.exists_bound
  obtain ⟨A', C', hA'⟩ := hL.exists_bound
  -- the function `K(u, w) L(w, v) f(v)` is integrable on the product
  have hf : Integrable (fun v ↦ A'.indicator (fun _ ↦ (1 : ℂ)) v * f v) μ :=
    (memLp_indicator_const 2 hA'.measurableSet.nullMeasurableSet (1 : ℂ)
      (.inr hA'.measure_ne_top)).integrable_mul (Lp.memLp f)
  have h₁ : Integrable (A.indicator fun _ ↦ (1 : ℂ)) μ :=
    (integrable_indicator_iff hA.measurableSet).2 (integrableOn_const hA.measure_ne_top)
  have h₂ : Integrable (Function.uncurry fun w v ↦ K (u, w) * (L (w, v) * f v)) (μ.prod μ) := by
    have h₃ : AEStronglyMeasurable (fun p : M × M ↦ K (u, p.1) * L p) (μ.prod μ) :=
      ((hK.stronglyMeasurable.comp_measurable (measurable_prodMk_left.comp measurable_fst)).mul
        hL.stronglyMeasurable).aestronglyMeasurable
    refine ((h₁.mul_prod hf).bdd_mul (c := C * C') h₃ (.of_forall fun p ↦ ?_)).congr
      (.of_forall fun p ↦ ?_)
    · rw [norm_mul]
      exact mul_le_mul (hA.norm_le _) (hA'.norm_le _) (norm_nonneg _) hA.nonneg
    · obtain ⟨w, v⟩ := p
      change K (u, w) * L (w, v) * (A.indicator (fun _ ↦ (1 : ℂ)) w *
        (A'.indicator (fun _ ↦ (1 : ℂ)) v * f v)) = K (u, w) * (L (w, v) * f v)
      by_cases hw : w ∈ A
      · by_cases hv : v ∈ A'
        · rw [indicator_of_mem hw, indicator_of_mem hv, one_mul, one_mul, mul_assoc]
        · rw [hA'.eq_zero (.inr hv), mul_zero, zero_mul, zero_mul, mul_zero]
      · rw [hA.eq_zero (.inr hw), zero_mul, zero_mul, zero_mul]
  calc ∫ w, K (u, w) * ∫ v, L (w, v) * f v ∂μ ∂μ = ∫ w, ∫ v, K (u, w) * (L (w, v) * f v) ∂μ ∂μ :=
        integral_congr_ae (.of_forall fun w ↦ (integral_const_mul _ _).symm)
    _ = ∫ v, ∫ w, K (u, w) * (L (w, v) * f v) ∂μ ∂μ := integral_integral_swap h₂
    _ = ∫ v, (∫ w, K (u, w) * L (w, v) ∂μ) * f v ∂μ := by
      refine integral_congr_ae (.of_forall fun v ↦ ?_)
      simp only [← mul_assoc, integral_mul_const]

/-- Let `K`, `L` and `P(u, v) = ∫ K(u, w) L(w, v) dμ(w)` be kernels as in `IsBoundedKernel`. Then
the operator of `P` is the product of the operators of `K` and `L`. -/
theorem integralOp_mul {P : M × M → ℂ} (hP : IsBoundedKernel μ P)
    (h : ∀ u v, P (u, v) = ∫ w, K (u, w) * L (w, v) ∂μ) :
    integralOp hK * integralOp hL = integralOp hP := by
  refine eq_integralOp hP fun f ↦ (integralOp_ae hK _).trans (.of_forall fun u ↦ ?_)
  simp only [h]
  rw [← integral_mul_integral hK hL u f]
  refine integral_congr_ae ?_
  filter_upwards [integralOp_ae hL f] with w hw
  exact congrArg (K (u, w) * ·) hw

/-- The integral operator with the kernel `f(u) g(v)` is the operator `φ ↦ ⟪conj g, φ⟫ f`. -/
theorem integralOp_tensor {f g : M → ℂ} (hf : MemLp f 2 μ) (hg : MemLp (fun u ↦ star (g u)) 2 μ)
    (h : ∀ u v, K (u, v) = f u * g v) :
    integralOp hK = rankOne ℂ (hf.toLp f) (hg.toLp _) := by
  refine (eq_integralOp hK fun φ ↦ ?_).symm
  rw [rankOne_apply]
  filter_upwards [Lp.coeFn_smul (inner ℂ (hg.toLp _) φ) (hf.toLp f), hf.coeFn_toLp] with u hu hu'
  rw [hu, Pi.smul_apply, hu', smul_eq_mul, L2.inner_def]
  simp only [h, mul_assoc]
  rw [integral_const_mul, mul_comm]
  refine congrArg (f u * ·) (integral_congr_ae ?_)
  filter_upwards [hg.coeFn_toLp] with w hw
  rw [hw, RCLike.inner_apply, starRingEnd_apply, star_star, mul_comm]

end Operator

section LinearMap

variable [SFinite μ] (𝓑 : Submodule ℂ (M × M → ℂ)) (h𝓑 : ∀ K ∈ 𝓑, IsBoundedKernel μ K)

/-- The integral operators with kernels in a linear space `𝓑` of bounded kernels. -/
noncomputable def kernelOp : 𝓑 →ₗ[ℂ] (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) where
  toFun K := integralOp (h𝓑 K K.2)
  map_add' K L := by
    refine (eq_integralOp (h𝓑 _ (K + L).2) fun f ↦ ?_).symm
    filter_upwards [Lp.coeFn_add (integralOp (h𝓑 K K.2) f) (integralOp (h𝓑 L L.2) f),
      integralOp_ae (h𝓑 K K.2) f, integralOp_ae (h𝓑 L L.2) f] with u h h₁ h₂
    rw [add_apply, h, Pi.add_apply, h₁, h₂, ← integral_add
      ((h𝓑 K K.2).integrable_mul u f) ((h𝓑 L L.2).integrable_mul u f)]
    exact integral_congr_ae (.of_forall fun w ↦ (add_mul _ _ _).symm)
  map_smul' c K := by
    refine (eq_integralOp (h𝓑 _ (c • K).2) fun f ↦ ?_).symm
    filter_upwards [Lp.coeFn_smul c (integralOp (h𝓑 K K.2) f), integralOp_ae (h𝓑 K K.2) f]
      with u h h₁
    rw [RingHom.id_apply, smul_apply, h, Pi.smul_apply, h₁, smul_eq_mul, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun w ↦ (mul_assoc _ _ _).symm)

theorem kernelOp_apply (K : 𝓑) : kernelOp 𝓑 h𝓑 K = integralOp (h𝓑 K K.2) := rfl

theorem kernelOp_ae (K : 𝓑) (f : Lp ℂ 2 μ) :
    kernelOp 𝓑 h𝓑 K f =ᵐ[μ] fun u ↦ ∫ w, K.1 (u, w) * f w ∂μ :=
  integralOp_ae (h𝓑 K K.2) f

/-- If a kernel is a uniform limit of kernels with compact operators, and if the differences vanish
outside `A × A` for a fixed set `A` of finite measure, then its operator is compact. -/
theorem isCompactOperator_kernelOp {K : 𝓑} {A : Set M} (h : ∀ ε > 0, ∃ L : 𝓑,
    IsCompactOperator (kernelOp 𝓑 h𝓑 L) ∧ KernelBound μ (K - L).1 A ε) :
    IsCompactOperator (kernelOp 𝓑 h𝓑 K) := by
  refine isClosed_setOfPred_isCompactOperator.closure_subset
    (Metric.mem_closure_iff.2 fun ε hε ↦ ?_)
  have hA : 0 < μ.real A + 1 := by have := measureReal_nonneg (μ := μ) (s := A); linarith
  obtain ⟨L, hL, hKL⟩ := h (ε / (μ.real A + 1)) (div_pos hε hA)
  refine ⟨kernelOp 𝓑 h𝓑 L, hL, ?_⟩
  rw [dist_eq_norm, ← map_sub]
  refine (norm_integralOp_le (h𝓑 _ (K - L).2) hKL).trans_lt ?_
  rw [div_mul_eq_mul_div, div_lt_iff₀ hA]
  exact mul_lt_mul_of_pos_left (lt_add_one _) hε

/-- The integral operators determine the kernels if the kernels are continuous and the measure is
positive on nonempty open sets. -/
theorem kernelOp_injective [TopologicalSpace M] [FirstCountableTopology M] [OpensMeasurableSpace M]
    [μ.IsOpenPosMeasure] (hc : ∀ K ∈ 𝓑, Continuous K) : Function.Injective (kernelOp 𝓑 h𝓑) := by
  rw [injective_iff_map_eq_zero]
  intro K hK
  have hKc := hc K K.2
  obtain ⟨A, C, hA⟩ := (h𝓑 K K.2).exists_bound
  refine Subtype.ext (funext fun ⟨u₀, w₀⟩ ↦ ?_)
  -- apply the operator to the conjugate of the function `K(u₀, ·)`
  have hk : MemLp (fun w ↦ star (K.1 (u₀, w))) 2 μ := ((h𝓑 K K.2).memLp_row u₀).star
  have h₁ : (fun u ↦ ∫ w, K.1 (u, w) * star (K.1 (u₀, w)) ∂μ) =ᵐ[μ] fun _ ↦ 0 := by
    have h := kernelOp_ae 𝓑 h𝓑 K (hk.toLp _)
    rw [hK] at h
    filter_upwards [h, Lp.coeFn_zero ℂ 2 μ] with u hu hu'
    refine Eq.trans ?_ (hu.symm.trans hu')
    refine integral_congr_ae ?_
    filter_upwards [hk.coeFn_toLp] with w hw
    rw [hw]
  -- the result is a continuous function
  have h₂ : Continuous fun u ↦ ∫ w, K.1 (u, w) * star (K.1 (u₀, w)) ∂μ := by
    refine continuous_of_dominated (bound := A.indicator fun _ ↦ C * C)
      (fun u ↦ Continuous.aestronglyMeasurable (by fun_prop)) (fun u ↦ .of_forall fun w ↦ ?_)
      ((integrable_indicator_iff hA.measurableSet).2 (integrableOn_const hA.measure_ne_top))
      (.of_forall fun w ↦ by fun_prop)
    by_cases hw : w ∈ A
    · rw [indicator_of_mem hw, norm_mul, norm_star]
      exact mul_le_mul (hA.norm_le _) (hA.norm_le _) (norm_nonneg _) hA.nonneg
    · rw [hA.eq_zero (.inr hw), zero_mul, norm_zero, indicator_of_notMem hw]
  have h₃ := congrFun ((h₂.ae_eq_iff_eq μ continuous_const).1 h₁) u₀
  -- its value at `u₀` is the integral of `|K(u₀, ·)|²`
  have h₄ : ∫ w, ‖K.1 (u₀, w)‖ ^ 2 ∂μ = 0 := by
    have h (w : M) : K.1 (u₀, w) * star (K.1 (u₀, w)) = ((‖K.1 (u₀, w)‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_pow]
      exact Complex.mul_conj' _
    simp only [h] at h₃
    rw [integral_complex_ofReal] at h₃
    exact Complex.ofReal_eq_zero.1 h₃
  have h₅ : Integrable (fun w ↦ ‖K.1 (u₀, w)‖ ^ 2) μ :=
    ((h𝓑 K K.2).memLp_row u₀).integrable_norm_pow (by norm_num)
  rw [integral_eq_zero_iff_of_nonneg (fun w ↦ sq_nonneg _) h₅] at h₄
  have h₆ : Continuous fun w ↦ ‖K.1 (u₀, w)‖ ^ 2 := by fun_prop
  have h₇ := congrFun ((h₆.ae_eq_iff_eq μ continuous_const).1 h₄) w₀
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h₇)

end LinearMap

end KernelKZero
