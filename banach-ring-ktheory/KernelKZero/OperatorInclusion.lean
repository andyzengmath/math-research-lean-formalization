module

public import KernelKZero.CircleKernelKZero
public import KernelKZero.IntegralOperators
public import KernelKZero.LineKernelKZero
public import KernelKZero.RelativeClasses

/-!
# The inclusion of the smooth kernels in the compact operators

Let `N` be the line `ℝ` or a circle `S¹ = ℝ ⧸ ℤ T` with Lebesgue measure. A smooth kernel `K` with
compact support on `N × N` defines the operator `(A f)(u) = ∫ K(u, w) f(w) dw` on the Hilbert space
`L²(N)`. This operator is compact. So there are homomorphisms from the algebras of smooth kernels to
the algebras of compact operators, `lineOperator` for the line and `circleOperator` for the circle.
They are injective.

This file proves the second part of Proposition 3.1 of the paper *Negative algebraic K-theory of
smooth kernel algebras*: both homomorphisms induce isomorphisms of the groups `K_{ℂ,0}`
(`scalarRelMap_lineOperator_bijective` and `scalarRelMap_circleOperator_bijective`). Indeed, they
send the kernel `h(u) conj(h(v))` with `∫ |h|² = 1` to the projection to the line spanned by `h`,
and the classes of both idempotents are generators.
-/

@[expose] public section

open InnerProductSpace KernelJets MeasureTheory Set SmoothKernels
open scoped ContDiff

namespace KernelKZero

section Normalized

variable {M : Type*} [MeasurableSpace M] {μ : Measure M}

/-- A function `h` in `L²` with `∫ |h|² = 1` defines a vector of norm `1`. -/
theorem norm_toLp_eq_one {h : M → ℂ} (hh : MemLp h 2 μ) (h₁ : ∫ u, ‖h u‖ ^ 2 ∂μ = 1) :
    ‖hh.toLp h‖ = 1 := by
  have h₂ : inner ℂ (hh.toLp h) (hh.toLp h) = 1 := by
    rw [L2.inner_def]
    have h₃ : ∫ u, inner ℂ (hh.toLp h u) (hh.toLp h u) ∂μ = ∫ u, ((‖h u‖ ^ 2 : ℝ) : ℂ) ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hh.coeFn_toLp] with u hu
      rw [hu, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
      rfl
    rw [h₃, integral_complex_ofReal, h₁, Complex.ofReal_one]
  rw [inner_self_eq_norm_sq_to_K] at h₂
  have h₃ : ‖hh.toLp h‖ ^ 2 = 1 := Complex.ofReal_injective (by
    rw [Complex.ofReal_pow, Complex.ofReal_one]
    exact h₂)
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h₃

end Normalized

section Line

/-- A smooth kernel with compact support on the line is bounded, and it vanishes outside a square.
-/
theorem isBoundedKernel_line {K : ℝ × ℝ → ℂ} (hK : K ∈ lineKernels) : IsBoundedKernel volume K := by
  obtain ⟨R, hR⟩ := hasCompactSupport_iff.1 hK.2
  obtain ⟨C, hC⟩ := hK.1.continuous.bounded_above_of_compact_support hK.2
  exact ⟨hK.1.continuous.stronglyMeasurable, Icc (-R) R, C, measurableSet_Icc,
    measure_Icc_lt_top.ne, (norm_nonneg _).trans (hC 0), hC, fun {u w} h ↦ hR u w
      (h.imp (fun h ↦ not_le.1 fun h' ↦ h (abs_le.1 h')) fun h ↦ not_le.1 fun h' ↦ h (abs_le.1 h'))⟩

/-- A test function belongs to `L²(ℝ)`. -/
theorem memLp_testFunction (f : testFunctions) : MemLp f.1 2 (volume : Measure ℝ) :=
  f.2.1.continuous.memLp_of_hasCompactSupport f.2.2

/-- The operator on `L²(ℝ)` with the kernel `f(u) g(v)`. -/
theorem kernelOp_lineTensor (f g : testFunctions) :
    kernelOp (μ := volume) lineKernels (fun _ ↦ isBoundedKernel_line) (lineTensor f g) =
      rankOne ℂ ((memLp_testFunction f).toLp _)
        ((memLp_testFunction (testFunctions.conj g)).toLp _) :=
  integralOp_tensor (isBoundedKernel_line (lineTensor f g).2) (memLp_testFunction f)
    (memLp_testFunction (testFunctions.conj g)) fun _ _ ↦ rfl

/-- The operator on `L²(ℝ)` with a smooth kernel with compact support is compact. -/
theorem isCompactOperator_line (K : lineKernels) : IsCompactOperator
    (kernelOp (μ := volume) lineKernels (fun _ ↦ isBoundedKernel_line) K) := by
  obtain ⟨R, hR⟩ := lineKernels.exists_bound K
  have hR' (u v : ℝ) (h : |R| < |u| ∨ |R| < |v|) : K.1 (u, v) = 0 :=
    hR u v (h.imp (le_abs_self R).trans_lt (le_abs_self R).trans_lt)
  refine isCompactOperator_kernelOp lineKernels _ (A := Icc (-(|R| + 1)) (|R| + 1)) fun ε hε ↦ ?_
  obtain ⟨m, f, g, hfg, hε'⟩ := exists_sum_lineTensor_near K (abs_nonneg R) hR' hε
  refine ⟨∑ i, lineTensor (f i) (g i), ?_, measurableSet_Icc, measure_Icc_lt_top.ne, hε.le, hε',
    fun {u w} h ↦ ?_⟩
  · rw [map_sum]
    refine sum_mem (S := compactOperator (RingHom.id ℂ) _ _) fun i _ ↦ ?_
    rw [kernelOp_lineTensor]
    exact (operatorTensor _ _).2
  · have h₁ : |R| + 1 < |u| ∨ |R| + 1 < |w| := h.imp (fun h ↦ not_le.1 fun h' ↦ h (abs_le.1 h'))
      fun h ↦ not_le.1 fun h' ↦ h (abs_le.1 h')
    refine (congrArg₂ (· - ·) (hR' u w ?_) (hfg u w h₁)).trans (sub_zero _)
    exact h₁.imp (lt_trans (lt_add_one _)) (lt_trans (lt_add_one _))

/-- The homomorphism from the algebra `C_c^∞(ℝ × ℝ)` of smooth kernels to the algebra of the compact
operators on `L²(ℝ)`, which sends a kernel `K` to the operator `f ↦ ∫ K(·, w) f(w) dw`. -/
noncomputable def lineOperator :
    lineKernels →ₙₐ[ℂ] compactOperators (Lp ℂ 2 (volume : Measure ℝ)) where
  toFun K := ⟨kernelOp lineKernels (fun _ ↦ isBoundedKernel_line) K, isCompactOperator_line K⟩
  map_smul' c K := Subtype.ext (map_smul (kernelOp _ _) c K)
  map_zero' := Subtype.ext (map_zero (kernelOp _ _))
  map_add' K L := Subtype.ext (map_add (kernelOp _ _) K L)
  map_mul' K L := Subtype.ext (integralOp_mul (isBoundedKernel_line K.2) (isBoundedKernel_line L.2)
    (isBoundedKernel_line (K * L).2) fun _ _ ↦ rfl).symm

/-- The formula `(A f)(u) = ∫ K(u, w) f(w) dw` for the operator of a smooth kernel on the line. It
is true for almost all `u`. -/
theorem lineOperator_ae (K : lineKernels) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (lineOperator K).1 f =ᵐ[volume] fun u ↦ ∫ w, K.1 (u, w) * f w :=
  kernelOp_ae lineKernels _ K f

theorem lineOperator_injective : Function.Injective lineOperator := fun _ _ h ↦
  kernelOp_injective lineKernels (fun _ ↦ isBoundedKernel_line) (fun _ hK ↦ hK.1.continuous)
    (congrArg Subtype.val h)

/-- The operator of the kernel `h(u) conj(h(v))` is `φ ↦ ⟪h, φ⟫ h`. -/
theorem lineOperator_rankOneKernel (h : testFunctions) :
    lineOperator (rankOneKernel h) =
      operatorTensor ((memLp_testFunction h).toLp _) ((memLp_testFunction h).toLp _) := by
  refine Subtype.ext ((kernelOp_lineTensor h (testFunctions.conj h)).trans ?_)
  rw [coe_operatorTensor]
  refine congrArg (rankOne ℂ ((memLp_testFunction h).toLp _))
    (MemLp.toLp_congr _ _ (.of_forall fun u ↦ ?_))
  rw [testFunctions.conj_apply, testFunctions.conj_apply, star_star]

/-- There is a test function `h` on the line with `∫ |h|² = 1`. -/
theorem exists_normalized_testFunction : ∃ h : testFunctions, ∫ u, ‖h.1 u‖ ^ 2 = 1 := by
  let χ : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  let f (u : ℝ) : ℂ := χ u
  have hf : ContDiff ℝ ∞ f := Complex.ofRealCLM.contDiff.comp χ.contDiff
  have hf' : HasCompactSupport f := χ.hasCompactSupport.comp_left Complex.ofReal_zero
  have hc : 0 < ∫ u, ‖f u‖ ^ 2 := by
    refine Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := 0)
      (by have := hf.continuous; fun_prop) ?_ (fun u ↦ sq_nonneg _) ?_
    · exact hf'.comp_left (g := fun z : ℂ ↦ ‖z‖ ^ 2) (by simp)
    · have h₁ : χ 0 = 1 := χ.one_of_mem_closedBall (Metric.mem_closedBall_self χ.rIn_pos.le)
      simp [f, h₁]
  refine ⟨(((√(∫ u, ‖f u‖ ^ 2))⁻¹ : ℝ) : ℂ) • ⟨f, hf, hf'⟩, ?_⟩
  have h₁ (u : ℝ) : ‖(((√(∫ u, ‖f u‖ ^ 2))⁻¹ : ℝ) : ℂ) * f u‖ ^ 2 =
      (∫ u, ‖f u‖ ^ 2)⁻¹ * ‖f u‖ ^ 2 := by
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt hc.le]
  change ∫ u, ‖(((√(∫ u, ‖f u‖ ^ 2))⁻¹ : ℝ) : ℂ) * f u‖ ^ 2 = 1
  simp only [h₁]
  rw [integral_const_mul, inv_mul_cancel₀ hc.ne']

/-- **The second part of Proposition 3.1 for the line.** The homomorphism from the algebra
`C_c^∞(ℝ × ℝ)` of smooth kernels to the algebra of the compact operators on `L²(ℝ)` induces an
isomorphism of the groups `K_{ℂ,0}`. -/
theorem scalarRelMap_lineOperator_bijective : Function.Bijective (scalarRelMap lineOperator) := by
  obtain ⟨h, hh⟩ := exists_normalized_testFunction
  exact scalarRelMap_bijective (lineOperator_rankOneKernel h) (zsmul_rankOneKernel_bijective hh)
    (zsmul_operatorTensor_bijective (norm_toLp_eq_one (memLp_testFunction h) hh))

end Line

section Circle

variable {T : ℝ} [hT : Fact (0 < T)]

/-- A smooth kernel on the circle is bounded. -/
theorem isBoundedKernel_circle {K : AddCircle T × AddCircle T → ℂ} (hK : K ∈ circleKernels T) :
    IsBoundedKernel volume K := by
  have hc := continuous_circleKernel ⟨K, hK⟩
  obtain ⟨C, hC⟩ := hc.bounded_above_of_compact_support (.of_compactSpace K)
  exact ⟨hc.stronglyMeasurable, univ, C, .univ, measure_ne_top _ _,
    (norm_nonneg _).trans (hC 0), hC,
    fun h ↦ (h.elim (fun h ↦ h (mem_univ _)) fun h ↦ h (mem_univ _)).elim⟩

/-- A smooth function on the circle belongs to `L²`. -/
theorem memLp_circleFunction (f : circleFunctions T) :
    MemLp f.1 2 (volume : Measure (AddCircle T)) :=
  (continuous_circleFunction f).memLp_of_hasCompactSupport (.of_compactSpace _)

/-- The operator on `L²(S¹)` with the kernel `f(u) g(v)`. -/
theorem kernelOp_circleTensor (f g : circleFunctions T) :
    kernelOp (μ := volume) (circleKernels T) (fun _ ↦ isBoundedKernel_circle) (circleTensor f g) =
      rankOne ℂ ((memLp_circleFunction f).toLp _) ((memLp_circleFunction (circleConj g)).toLp _) :=
  integralOp_tensor (isBoundedKernel_circle (circleTensor f g).2) (memLp_circleFunction f)
    (memLp_circleFunction (circleConj g)) fun _ _ ↦ rfl

/-- The operator on `L²(S¹)` with a smooth kernel is compact. -/
theorem isCompactOperator_circle (K : circleKernels T) : IsCompactOperator
    (kernelOp (μ := volume) (circleKernels T) (fun _ ↦ isBoundedKernel_circle) K) := by
  refine isCompactOperator_kernelOp (circleKernels T) _ (A := univ) fun ε hε ↦ ?_
  obtain ⟨m, f, g, hf, hg, hfg⟩ := exists_sum_mul_near separatesPoints_smoothCircle
    ⟨K.1, continuous_circleKernel K⟩ hε
  let f' (i : Fin m) : circleFunctions T := ⟨f i, hf i⟩
  let g' (i : Fin m) : circleFunctions T := ⟨g i, hg i⟩
  refine ⟨∑ i, circleTensor (f' i) (g' i), ?_, .univ, measure_ne_top _ _, hε.le, fun ⟨u, v⟩ ↦ ?_,
    fun h ↦ (h.elim (fun h ↦ h (mem_univ _)) fun h ↦ h (mem_univ _)).elim⟩
  · rw [map_sum]
    refine sum_mem (S := compactOperator (RingHom.id ℂ) _ _) fun i _ ↦ ?_
    rw [kernelOp_circleTensor]
    exact (operatorTensor _ _).2
  · refine le_trans (le_of_eq ?_) (hfg u v).le
    have h₁ : (∑ i, circleTensor (f' i) (g' i)).1 (u, v) = ∑ i, f i u * g i v :=
      circleKernels.sum_apply _ _ _
    exact congrArg (fun z ↦ ‖K.1 (u, v) - z‖) h₁

variable (T) in
/-- The homomorphism from the algebra `C^∞(S¹ × S¹)` of smooth kernels on the circle to the algebra
of the compact operators on `L²(S¹)`, which sends a kernel `K` to the operator
`f ↦ ∫ K(·, w) f(w) dw`. -/
noncomputable def circleOperator :
    circleKernels T →ₙₐ[ℂ] compactOperators (Lp ℂ 2 (volume : Measure (AddCircle T))) where
  toFun K := ⟨kernelOp (circleKernels T) (fun _ ↦ isBoundedKernel_circle) K,
    isCompactOperator_circle K⟩
  map_smul' c K := Subtype.ext (map_smul (kernelOp _ _) c K)
  map_zero' := Subtype.ext (map_zero (kernelOp _ _))
  map_add' K L := Subtype.ext (map_add (kernelOp _ _) K L)
  map_mul' K L := Subtype.ext (integralOp_mul (isBoundedKernel_circle K.2)
    (isBoundedKernel_circle L.2) (isBoundedKernel_circle (K * L).2) fun _ _ ↦ rfl).symm

/-- The formula `(A f)(u) = ∫ K(u, w) f(w) dw` for the operator of a smooth kernel on the circle. It
is true for almost all `u`. -/
theorem circleOperator_ae (K : circleKernels T) (f : Lp ℂ 2 (volume : Measure (AddCircle T))) :
    (circleOperator T K).1 f =ᵐ[volume] fun u ↦ ∫ w, K.1 (u, w) * f w :=
  kernelOp_ae (circleKernels T) _ K f

theorem circleOperator_injective : Function.Injective (circleOperator T) := fun _ _ h ↦
  kernelOp_injective (circleKernels T) (fun _ ↦ isBoundedKernel_circle)
    (fun K hK ↦ continuous_circleKernel ⟨K, hK⟩) (congrArg Subtype.val h)

/-- The operator of the kernel `h(u) conj(h(v))` on the circle is `φ ↦ ⟪h, φ⟫ h`. -/
theorem circleOperator_circleRankOne (h : circleFunctions T) : circleOperator T (circleRankOne h) =
    operatorTensor ((memLp_circleFunction h).toLp _) ((memLp_circleFunction h).toLp _) := by
  refine Subtype.ext ((kernelOp_circleTensor h (circleConj h)).trans ?_)
  rw [coe_operatorTensor]
  refine congrArg (rankOne ℂ ((memLp_circleFunction h).toLp _))
    (MemLp.toLp_congr _ _ (.of_forall fun u ↦ ?_))
  rw [circleConj_apply, circleConj_apply, star_star]

variable (T) in
/-- There is a smooth function `h` on the circle with `∫ |h|² = 1`, for example a constant. -/
theorem exists_normalized_circleFunction : ∃ h : circleFunctions T, ∫ u, ‖h.1 u‖ ^ 2 = 1 := by
  refine ⟨⟨fun _ ↦ (((√T)⁻¹ : ℝ) : ℂ),
    (contDiff_const : ContDiff ℝ ∞ fun _ : ℝ ↦ (((√T)⁻¹ : ℝ) : ℂ))⟩, ?_⟩
  change ∫ _ : AddCircle T, ‖(((√T)⁻¹ : ℝ) : ℂ)‖ ^ 2 = 1
  rw [integral_const, measureReal_def, AddCircle.measure_univ, ENNReal.toReal_ofReal hT.out.le,
    Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt hT.out.le, smul_eq_mul,
    mul_inv_cancel₀ hT.out.ne']

/-- **The second part of Proposition 3.1 for the circle.** The homomorphism from the algebra
`C^∞(S¹ × S¹)` of smooth kernels to the algebra of the compact operators on `L²(S¹)` induces an
isomorphism of the groups `K_{ℂ,0}`. -/
theorem scalarRelMap_circleOperator_bijective :
    Function.Bijective (scalarRelMap (circleOperator T)) := by
  obtain ⟨h, hh⟩ := exists_normalized_circleFunction T
  exact scalarRelMap_bijective (circleOperator_circleRankOne h) (zsmul_circleRankOne_bijective hh)
    (zsmul_operatorTensor_bijective (norm_toLp_eq_one (memLp_circleFunction h) hh))

end Circle

end KernelKZero
