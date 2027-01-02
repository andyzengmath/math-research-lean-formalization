module

public import KernelKZero.ConstantFamilies
public import KernelKZero.ProductApproximation
public import KernelKZero.RankOne
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# The group `K_{ℂ,0}` of the algebra of smooth kernels on the line

Let `h` be a smooth complex function with compact support on the line and `∫ |h|² = 1`. The kernel
`e_h(u, v) = h(u) conj(h(v))` is an idempotent in the algebra `𝓑 = C_c^∞(ℝ × ℝ)` of smooth kernels.
This file proves Proposition B.3 and the first part of Proposition 3.1 of the paper *Negative
algebraic K-theory of smooth kernel algebras* for the line: the group `K_{ℂ,0}(𝓑)`, which is the
kernel of `K₀(ℂ ⊕ 𝓑) → K₀(ℂ)`, is infinite cyclic, and the class of `e_h` is a generator
(`zsmul_rankOneKernel_bijective`).

For the proof, `e_h` is a minimal idempotent. Every kernel `K` is a uniform limit of finite sums of
kernels `f(u) g(v)`, and all these sums vanish outside one square which depends on `K`. So a square
matrix of kernels is the sum of a matrix of finite rank and a small matrix, and the small matrix is
quasi-regular. Now `zsmul_relCls_bijective` applies.
-/

@[expose] public section

open MeasureTheory Set SmoothKernels
open scoped ContDiff

namespace KernelKZero

section TestFunctions

/-- The smooth complex functions with compact support on the line. -/
def testFunctions : Submodule ℂ (ℝ → ℂ) where
  carrier := {f | ContDiff ℝ ∞ f ∧ HasCompactSupport f}
  add_mem' hf hg := ⟨hf.1.add hg.1, hf.2.add hg.2⟩
  zero_mem' := ⟨contDiff_const, .zero⟩
  smul_mem' c _ hf := ⟨hf.1.const_smul c, hf.2.smul_left⟩

/-- A function on the line has compact support if and only if it vanishes outside a bounded
interval. -/
theorem hasCompactSupport_real_iff {f : ℝ → ℂ} :
    HasCompactSupport f ↔ ∃ R : ℝ, ∀ u, R < |u| → f u = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨R, hR⟩ ↦ .intro (isCompact_Icc (a := -R) (b := R)) fun u hu ↦
    hR u (not_le.1 fun h ↦ hu (abs_le.1 h))⟩
  obtain ⟨R, hR⟩ := h.isBounded.subset_closedBall (0 : ℝ)
  refine ⟨R, fun u hu ↦ image_eq_zero_of_notMem_tsupport fun h ↦ hu.not_ge ?_⟩
  simpa using hR h

namespace testFunctions

/-- The complex conjugate of a test function. -/
def conj (f : testFunctions) : testFunctions :=
  ⟨fun u ↦ star (f.1 u), Complex.conjCLE.contDiff.comp f.2.1, f.2.2.comp_left (star_zero ℂ)⟩

theorem conj_apply (f : testFunctions) (u : ℝ) : (conj f).1 u = star (f.1 u) := rfl

end testFunctions

/-- The kernel `f(u) g(v)`. -/
def lineTensor (f g : testFunctions) : lineKernels := ⟨fun p ↦ f.1 p.1 * g.1 p.2,
  (f.2.1.comp contDiff_fst).mul (g.2.1.comp contDiff_snd), by
    obtain ⟨R, hR⟩ := hasCompactSupport_real_iff.1 f.2.2
    obtain ⟨S, hS⟩ := hasCompactSupport_real_iff.1 g.2.2
    refine hasCompactSupport_iff.2 ⟨max R S, fun u v huv ↦ ?_⟩
    rcases huv with h | h
    · rw [hR u ((le_max_left _ _).trans_lt h), zero_mul]
    · rw [hS v ((le_max_right _ _).trans_lt h), mul_zero]⟩

theorem lineTensor_apply (f g : testFunctions) (p : ℝ × ℝ) :
    (lineTensor f g).1 p = f.1 p.1 * g.1 p.2 := rfl

theorem lineTensor_mul (f g f' g' : testFunctions) :
    lineTensor f g * lineTensor f' g' = (∫ u, g.1 u * f'.1 u) • lineTensor f g' := by
  refine Subtype.ext (funext fun ⟨u, v⟩ ↦ ?_)
  rw [lineKernels.mul_apply]
  change _ = (∫ u, g.1 u * f'.1 u) * (f.1 u * g'.1 v)
  rw [← integral_mul_const]
  refine integral_congr_ae (.of_forall fun w ↦ ?_)
  simp only [lineTensor_apply]
  ring

/-- The function `∫ K(u, w) f(w) dw` for a smooth kernel `K` and a test function `f`. -/
noncomputable def lineApply (K : lineKernels) (f : testFunctions) : testFunctions :=
  ⟨fun u ↦ ∫ w, K.1 (u, w) * f.1 w, by
    obtain ⟨R, hR⟩ := lineKernels.exists_bound K
    refine ⟨contDiff_integral (R := R) ?_ fun u w hw ↦ by rw [hR u w (.inr hw), zero_mul],
      hasCompactSupport_real_iff.2 ⟨R, fun u hu ↦ integral_eq_zero_of_ae (.of_forall fun w ↦ ?_)⟩⟩
    · exact K.2.1.mul (f.2.1.comp contDiff_snd)
    · change K.1 (u, w) * f.1 w = 0
      rw [hR u w (.inl hu), zero_mul]⟩

theorem mul_lineTensor (K : lineKernels) (f g : testFunctions) :
    K * lineTensor f g = lineTensor (lineApply K f) g := by
  refine Subtype.ext (funext fun ⟨u, v⟩ ↦ ?_)
  rw [lineKernels.mul_apply]
  change _ = (∫ w, K.1 (u, w) * f.1 w) * g.1 v
  rw [← integral_mul_const]
  refine integral_congr_ae (.of_forall fun w ↦ ?_)
  simp only [lineTensor_apply]
  ring

/-- The kernel `e_h(u, v) = h(u) conj(h(v))`. -/
def rankOneKernel (h : testFunctions) : lineKernels := lineTensor h (testFunctions.conj h)

theorem rankOneKernel_apply (h : testFunctions) (u v : ℝ) :
    (rankOneKernel h).1 (u, v) = h.1 u * star (h.1 v) := rfl

variable {h : testFunctions}

theorem integral_conj_mul (hh : ∫ u, ‖h.1 u‖ ^ 2 = 1) :
    ∫ u, (testFunctions.conj h).1 u * h.1 u = 1 := integral_star_mul_self hh

theorem rankOneKernel_ne_zero (hh : ∫ u, ‖h.1 u‖ ^ 2 = 1) : rankOneKernel h ≠ 0 := fun h₀ ↦ by
  obtain ⟨u, hu⟩ := exists_mul_star_ne_zero hh
  exact hu (congrFun (congrArg Subtype.val h₀) (u, u))

theorem isIdempotentElem_rankOneKernel (hh : ∫ u, ‖h.1 u‖ ^ 2 = 1) :
    IsIdempotentElem (rankOneKernel h) :=
  isIdempotentElem_tensor (B := fun f g ↦ ∫ u, f.1 u * g.1 u) lineTensor_mul (integral_conj_mul hh)

theorem isMinimalFamily_rankOneKernel (hh : ∫ u, ‖h.1 u‖ ^ 2 = 1) :
    IsMinimalFamily fun _ : Unit ↦ rankOneKernel h :=
  isMinimalFamily_tensor (B := fun f g ↦ ∫ u, f.1 u * g.1 u) lineTensor_mul mul_lineTensor
    (integral_conj_mul hh) (rankOneKernel_ne_zero hh)

theorem lineTensor_mem_finiteRank (hh : ∫ u, ‖h.1 u‖ ^ 2 = 1) (f g : testFunctions) :
    lineTensor f g ∈ finiteRank fun _ : Unit ↦ rankOneKernel h :=
  tensor_mem_finiteRank (B := fun f g ↦ ∫ u, f.1 u * g.1 u) lineTensor_mul
    (integral_conj_mul hh) f g

end TestFunctions

section Approximation

/-- The restrictions of the smooth complex functions on the line to the interval `[a, b]`. -/
def restrictedSmooth (a b : ℝ) : StarSubalgebra ℂ C(Icc a b, ℂ) where
  carrier := {f | ∃ F : ℝ → ℂ, ContDiff ℝ ∞ F ∧ ∀ x : Icc a b, f x = F x}
  mul_mem' := by
    rintro f g ⟨F, hF, hf⟩ ⟨G, hG, hg⟩
    exact ⟨_, hF.mul hG, fun x ↦ congrArg₂ (· * ·) (hf x) (hg x)⟩
  one_mem' := ⟨fun _ ↦ 1, contDiff_const, fun _ ↦ rfl⟩
  add_mem' := by
    rintro f g ⟨F, hF, hf⟩ ⟨G, hG, hg⟩
    exact ⟨_, hF.add hG, fun x ↦ congrArg₂ (· + ·) (hf x) (hg x)⟩
  zero_mem' := ⟨fun _ ↦ 0, contDiff_const, fun _ ↦ rfl⟩
  algebraMap_mem' c := ⟨fun _ ↦ c, contDiff_const, fun _ ↦ rfl⟩
  star_mem' := by
    rintro f ⟨F, hF, hf⟩
    exact ⟨_, Complex.conjCLE.contDiff.comp hF, fun x ↦ congrArg star (hf x)⟩

theorem separatesPoints_restrictedSmooth (a b : ℝ) : (restrictedSmooth a b).SeparatesPoints := by
  intro x y hxy
  refine ⟨_, ⟨⟨fun u ↦ ((u : ℝ) : ℂ), by fun_prop⟩, ⟨fun u ↦ (u : ℂ),
    Complex.ofRealCLM.contDiff, fun _ ↦ rfl⟩, rfl⟩, fun h ↦ hxy (Subtype.ext ?_)⟩
  exact Complex.ofReal_injective h

theorem lineKernels_sum_apply {ι : Type*} (s : Finset ι) (K : ι → lineKernels) (p : ℝ × ℝ) :
    (∑ i ∈ s, K i).1 p = ∑ i ∈ s, (K i).1 p := by
  rw [← Finset.sum_apply]
  exact congrFun (map_sum lineKernels.subtype K s) p

/-- Let `R ≥ 0`. Every smooth kernel which vanishes outside `[-R, R] × [-R, R]` is a uniform limit
of finite sums of kernels `f(u) g(v)`, where `f` and `g` are smooth functions with compact support,
and these sums vanish outside `[-(R + 1), R + 1] × [-(R + 1), R + 1]`. -/
theorem exists_sum_lineTensor_near (K : lineKernels) {R : ℝ} (hR₀ : 0 ≤ R)
    (hR : ∀ u v, R < |u| ∨ R < |v| → K.1 (u, v) = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (f g : Fin m → testFunctions),
      (∀ u v, R + 1 < |u| ∨ R + 1 < |v| → (∑ i, lineTensor (f i) (g i)).1 (u, v) = 0) ∧
        ∀ p, ‖(K - ∑ i, lineTensor (f i) (g i)).1 p‖ ≤ ε := by
  -- approximation on the square with the side `[-(R + 1), R + 1]`
  let k : C(Icc (-(R + 1)) (R + 1) × Icc (-(R + 1)) (R + 1), ℂ) :=
    ⟨fun p ↦ K.1 (p.1, p.2), by have := K.2.1.continuous; fun_prop⟩
  obtain ⟨m, f', g', hf', hg', hk⟩ :=
    exists_sum_mul_near (separatesPoints_restrictedSmooth _ _) k hε
  choose F hF hfF using hf'
  choose G hG hgG using hg'
  -- a cutoff function
  let χ : ContDiffBump (0 : ℝ) := ⟨R + 1 / 2, R + 1, by linarith, by linarith⟩
  have hχ : ContDiff ℝ ∞ fun u ↦ (χ u : ℂ) := Complex.ofRealCLM.contDiff.comp χ.contDiff
  have hχ₀ {u : ℝ} (hu : R + 1 < |u|) : χ u = 0 := χ.zero_of_le_dist (by
    rw [Real.dist_eq, sub_zero]
    exact hu.le)
  have hχ₁ {u : ℝ} (hu : |u| ≤ R) : χ u = 1 := χ.one_of_mem_closedBall (by
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
    change |u| ≤ R + 1 / 2
    linarith)
  have hmem (F : ℝ → ℂ) (hF : ContDiff ℝ ∞ F) : (fun u ↦ (χ u : ℂ) * F u) ∈ testFunctions :=
    ⟨hχ.mul hF, hasCompactSupport_real_iff.2 ⟨R + 1, fun u hu ↦ by
      rw [hχ₀ hu, Complex.ofReal_zero, zero_mul]⟩⟩
  have hsum (u v : ℝ) : (∑ i, lineTensor ⟨_, hmem (F i) (hF i)⟩ ⟨_, hmem (G i) (hG i)⟩).1 (u, v) =
      (χ u : ℂ) * χ v * ∑ i, F i u * G i v := by
    rw [lineKernels_sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [lineTensor_apply]
    ring
  refine ⟨m, fun i ↦ ⟨_, hmem (F i) (hF i)⟩, fun i ↦ ⟨_, hmem (G i) (hG i)⟩, fun u v huv ↦ ?_,
    fun ⟨u, v⟩ ↦ ?_⟩
  · rw [hsum]
    rcases huv with h | h <;> simp [hχ₀ h]
  · have h₁ : (K - ∑ i, lineTensor ⟨_, hmem (F i) (hF i)⟩ ⟨_, hmem (G i) (hG i)⟩).1 (u, v) =
        (χ u : ℂ) * χ v * (K.1 (u, v) - ∑ i, F i u * G i v) := by
      have h₂ : K.1 (u, v) = (χ u : ℂ) * χ v * K.1 (u, v) := by
        by_cases h : |u| ≤ R ∧ |v| ≤ R
        · rw [hχ₁ h.1, hχ₁ h.2, Complex.ofReal_one, one_mul, one_mul]
        · rw [hR u v (by rwa [← not_le, ← not_le, ← not_and_or]), mul_zero]
      rw [mul_sub, ← h₂, ← hsum]
      rfl
    rw [h₁]
    by_cases h : |u| ≤ R + 1 ∧ |v| ≤ R + 1
    · have h₂ := hk ⟨u, abs_le.1 h.1⟩ ⟨v, abs_le.1 h.2⟩
      simp only [hfF, hgG] at h₂
      have h₃ : ‖(χ u : ℂ) * χ v‖ ≤ 1 := by
        rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg χ.nonneg,
          Real.norm_of_nonneg χ.nonneg]
        exact (mul_le_mul χ.le_one χ.le_one χ.nonneg zero_le_one).trans_eq (one_mul 1)
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) h₃).trans h₂.le
    · rw [not_and_or, not_le, not_le] at h
      have h₂ : (χ u : ℂ) * χ v = 0 := by rcases h with h | h <;> simp [hχ₀ h]
      rw [h₂, zero_mul, norm_zero]
      exact hε.le

/-- Every square matrix of smooth kernels on the line is the sum of a quasi-regular matrix and a
matrix whose entries belong to the linear span of the products `x * e_h * y`. -/
theorem hasFiniteRankApproximation_lineKernels {h : testFunctions} (hh : ∫ u, ‖h.1 u‖ ^ 2 = 1) :
    HasFiniteRankApproximation fun _ : Unit ↦ rankOneKernel h := by
  intro n T
  -- a common bound for the supports
  choose R hR using fun k l ↦ lineKernels.exists_bound (T k l)
  let r : ℝ := ∑ k, ∑ l, |R k l|
  have hr (k l : Fin n) : R k l ≤ r := (le_abs_self _).trans
    ((Finset.single_le_sum (f := fun l ↦ |R k l|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_univ l)).trans
      (Finset.single_le_sum (f := fun k ↦ ∑ l, |R k l|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ k)))
  have hr₀ : 0 ≤ r := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hT (k l : Fin n) (u v : ℝ) (huv : r < |u| ∨ r < |v|) : (T k l).1 (u, v) = 0 :=
    hR k l u v (huv.imp (hr k l).trans_lt (hr k l).trans_lt)
  obtain ⟨δ, hδ, hq⟩ := isQuasiregular_lineKernels n (r + 1)
  choose m f g hfg hδfg using fun k l ↦ exists_sum_lineTensor_near (T k l) hr₀ (hT k l) hδ
  refine ⟨Matrix.of fun k l ↦ ∑ i, lineTensor (f k l i) (g k l i),
    fun k l ↦ sum_mem fun i _ ↦ lineTensor_mem_finiteRank hh _ _, hq _ (fun k l u v huv ↦ ?_)
      fun k l p ↦ hδfg k l p⟩
  refine (congrArg₂ (· - ·) (hT k l u v ?_) (hfg k l u v huv)).trans (sub_zero _)
  exact huv.imp (lt_trans (lt_add_one r)) (lt_trans (lt_add_one r))

end Approximation

/-- **Proposition B.3 and the first part of Proposition 3.1 for the line.** Let `h` be a smooth
complex function with compact support on the line and `∫ |h|² = 1`. The group `K_{ℂ,0}(𝓑)` of the
algebra `𝓑 = C_c^∞(ℝ × ℝ)` is infinite cyclic, and the class of the idempotent `h(u) conj(h(v))` is
a generator. -/
theorem zsmul_rankOneKernel_bijective {h : testFunctions} (hh : ∫ u, ‖h.1 u‖ ^ 2 = 1) :
    Function.Bijective fun n : ℤ ↦
      n • relCls (rankOneKernel h) (isIdempotentElem_rankOneKernel hh) :=
  zsmul_relCls_bijective (isMinimalFamily_rankOneKernel hh)
    (hasFiniteRankApproximation_lineKernels hh)

end KernelKZero
