module

public import KernelKZero.CircleKernels
public import KernelKZero.FiniteRankApproximation
public import KernelKZero.ProductApproximation
public import KernelKZero.QuasiInverse
public import Mathlib.Analysis.Fourier.AddCircle

/-!
# The group `K_{ℂ,0}` of the algebra of smooth kernels on a circle

Let `S¹ = ℝ ⧸ ℤ T` be the circle of length `T > 0`, and let `h` be a smooth complex function on `S¹`
with `∫ |h|² = 1`. This file proves Proposition B.3 and the first part of Proposition 3.1 of the
paper *Negative algebraic K-theory of smooth kernel algebras* for the circle: the group
`K_{ℂ,0}(B_{S¹})` of the algebra `B_{S¹} = C^∞(S¹ × S¹)` of smooth kernels is infinite cyclic, and
the class of the idempotent `e_h(u, v) = h(u) conj(h(v))` is a generator
(`zsmul_circleRankOne_bijective`).

As for the line, this follows from `zsmul_relCls_bijective`, see `KernelKZero.LineKernelKZero`. The
quasi-inverse of a small matrix is a solution of an integral equation over the interval `[0, T]`. It
is periodic in `v` because the solution is unique, and then the equation shows that it is periodic
in `u` (`exists_right_quasiInverse_circle`). Every smooth kernel on the circle is a uniform limit of
finite sums of kernels `f(u) g(v)` by the theorem of Stone and Weierstrass for the smooth functions
on the circle.
-/

@[expose] public section

open KernelJets MeasureTheory Set
open scoped ContDiff

namespace KernelKZero

variable {T : ℝ} [hT : Fact (0 < T)]

section QuasiInverse

variable {n : ℕ}

/-- A matrix of kernels on the circle with small row sums has a right quasi-inverse, and there is a
bound for its row sums. -/
theorem exists_right_quasiInverse_circle {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ : θ < 1)
    {S : Matrix (Fin n) (Fin n) (circleKernels T)}
    (hSθ : ∀ u v k, (T - 0) * ∑ l, ‖(S k l).1 (u, v)‖ ≤ θ) :
    ∃ S' : Matrix (Fin n) (Fin n) (circleKernels T), S' + S + S * S' = 0 ∧
      ∀ u v k, (T - 0) * ∑ l, ‖(S' k l).1 (u, v)‖ ≤ θ / (1 - θ) := by
  have hT₀ : 0 < T := hT.out
  -- the integral equation, with a parameter `x` on which nothing depends
  let s (k l : Fin n) (p : ℝ × ℝ × ℝ) : ℂ := (S k l).1 (p.2.1, p.2.2)
  have hs (k l : Fin n) : ContDiff ℝ ∞ (s k l) := (mem_circleKernels.1 (S k l).2).comp contDiff_snd
  have hsθ (x : ℝ) : ∀ u ∈ Icc 0 T, ∀ w ∈ Icc 0 T, ∀ k, (T - 0) * ∑ l, ‖s k l (x, u, w)‖ ≤ θ :=
    fun u _ w _ k ↦ hSθ u w k
  obtain ⟨t, ht, hst⟩ := exists_solution hT₀.le hθ₀ hθ hs hsθ
  have htc (k l : Fin n) := (ht k l).continuous
  -- the solution is periodic
  have hv (k l : Fin n) (u : ℝ) {v₁ v₂ : ℝ} (h : (v₁ : AddCircle T) = v₂) :
      t k l (0, u, v₁) = t k l (0, u, v₂) :=
    solution_congr hθ (fun k l ↦ (hs k l).continuous) htc hsθ hst (fun _ _ _ _ ↦ rfl)
      (fun k l u ↦ congrArg (fun v ↦ (S k l).1 (u, v)) h) k l u
  have hu (k l : Fin n) {u₁ u₂ : ℝ} (h : (u₁ : AddCircle T) = u₂) (v : ℝ) :
      t k l (0, u₁, v) = t k l (0, u₂, v) := by
    have h₁ (k l : Fin n) (w : ℝ) : s k l (0, u₁, w) = s k l (0, u₂, w) :=
      congrArg (fun u : AddCircle T ↦ (S k l).1 (u, w)) h
    have e₁ := hst k l 0 u₁ v
    have e₂ := hst k l 0 u₂ v
    simp only [h₁] at e₁
    linear_combination e₁ - e₂
  -- the solution as a matrix of kernels on the circle
  let S' : Matrix (Fin n) (Fin n) (circleKernels T) := Matrix.of fun k l ↦
    ⟨fun p ↦ t k l (0, p.1.out, p.2.out), by
      have h : (fun p : ℝ × ℝ ↦ t k l (0, (p.1 : AddCircle T).out, (p.2 : AddCircle T).out)) =
          fun p ↦ t k l (0, p.1, p.2) := funext fun p ↦
        (hu k l (QuotientAddGroup.out_eq' _) _).trans (hv k l _ (QuotientAddGroup.out_eq' _))
      exact (congrArg (ContDiff ℝ ∞) h).mpr ((ht k l).comp (contDiff_const.prodMk contDiff_id))⟩
  have hS' (k l : Fin n) (u v : ℝ) : (S' k l).1 (u, v) = t k l (0, u, v) :=
    (hu k l (QuotientAddGroup.out_eq' _) _).trans (hv k l _ (QuotientAddGroup.out_eq' _))
  refine ⟨S', ?_, fun u v k ↦ ?_⟩
  · refine Matrix.ext fun k l ↦ Subtype.ext (funext fun ⟨u, v⟩ ↦ ?_)
    obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective u
    obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective v
    refine Eq.trans ?_ (hst k l 0 u v)
    refine congrArg₂ (· + ·) (congrArg (· + s k l (0, u, v)) (hS' k l u v)) ?_
    refine (congrArg (fun K : circleKernels T ↦ K.1 (u, v)) Matrix.mul_apply).trans ?_
    rw [circleKernels.sum_apply]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [circleKernels.mul_apply, integral_circle]
    exact setIntegral_congr_fun measurableSet_Icc fun w _ ↦ congrArg (s k m (0, u, w) * ·)
      (hS' m l w v)
  · have h₁ : u ∈ ((↑) : ℝ → AddCircle T) '' Icc 0 (0 + T) := by
      rw [AddCircle.coe_image_Icc_eq]
      exact mem_univ u
    rw [zero_add] at h₁
    obtain ⟨u, hu₁, rfl⟩ := h₁
    obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective v
    have hT₁ : 0 < T - 0 := by rwa [sub_zero]
    have h₂ := row_sum_le_of_solution (C := θ / (T - 0)) hθ (s := fun k l p ↦ s k l (0, p))
      (fun k l ↦ (hs k l).continuous.comp (continuous_const.prodMk continuous_id)) (hsθ 0)
      (f := fun k l u ↦ t k l (0, u, v)) (g := fun k l u ↦ -s k l (0, u, v))
      (fun k l ↦ by have := htc k l; fun_prop)
      (fun k l ↦ by have := (hs k l).continuous; fun_prop)
      (fun k l u _ ↦ by linear_combination hst k l 0 u v)
      (fun k u _ ↦ by
        simp only [norm_neg]
        exact (le_div_iff₀' hT₁).2 (hSθ u v k)) k hu₁
    change (T - 0) * ∑ l, ‖(S' k l).1 (u, v)‖ ≤ _
    simp only [hS']
    rw [le_div_iff₀ (sub_pos.2 hθ)]
    rw [le_div_iff₀' hT₁] at h₂
    linarith

variable (T) in
/-- **Small matrices of kernels on the circle are quasi-regular.** For given `n` there is a constant
`δ > 0` such that an `n × n` matrix of smooth kernels on the circle is quasi-regular if the absolute
values of its entries are at most `δ`. -/
theorem isQuasiregular_circleKernels (n : ℕ) :
    ∃ δ > 0, ∀ S : Matrix (Fin n) (Fin n) (circleKernels T), (∀ k l p, ‖(S k l).1 p‖ ≤ δ) →
      IsQuasiregular S := by
  have hT₀ : 0 < T := hT.out
  refine ⟨(4 * T * (n + 1))⁻¹, by positivity, fun S hδ ↦ ?_⟩
  have h₂ : ∀ u v k, (T - 0) * ∑ l, ‖(S k l).1 (u, v)‖ ≤ 1 / 4 := by
    intro u v k
    have h₃ : ∑ l, ‖(S k l).1 (u, v)‖ ≤ n * (4 * T * (n + 1))⁻¹ := by
      refine (Finset.sum_le_card_nsmul _ _ _ fun l _ ↦ hδ k l (u, v)).trans_eq ?_
      rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [sub_zero]
    refine (mul_le_mul_of_nonneg_left h₃ hT₀.le).trans ?_
    rw [← mul_assoc, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  obtain ⟨S', h₃, h₅⟩ := exists_right_quasiInverse_circle (by norm_num) (by norm_num) h₂
  obtain ⟨S'', h₆, -⟩ := exists_right_quasiInverse_circle (by norm_num) (by norm_num) h₅
  exact isQuasiregular_of_right h₃ h₆

end QuasiInverse

section Approximation

variable (T) in
/-- The smooth complex functions on the circle as a star subalgebra of the continuous functions. -/
noncomputable def smoothCircle : StarSubalgebra ℂ C(AddCircle T, ℂ) where
  carrier := {f | ContDiff ℝ ∞ fun x : ℝ ↦ f x}
  mul_mem' {f g} hf hg := (ContDiff.mul hf hg : ContDiff ℝ ∞ fun x : ℝ ↦ f x * g x)
  one_mem' := (contDiff_const : ContDiff ℝ ∞ fun _ : ℝ ↦ (1 : ℂ))
  add_mem' {f g} hf hg := (ContDiff.add hf hg : ContDiff ℝ ∞ fun x : ℝ ↦ f x + g x)
  zero_mem' := (contDiff_const : ContDiff ℝ ∞ fun _ : ℝ ↦ (0 : ℂ))
  algebraMap_mem' c := (contDiff_const : ContDiff ℝ ∞ fun _ : ℝ ↦ c)
  star_mem' {f} hf := (Complex.conjCLE.contDiff.comp hf : ContDiff ℝ ∞ fun x : ℝ ↦ star (f x))

theorem separatesPoints_smoothCircle : (smoothCircle T).SeparatesPoints := by
  intro x y hxy
  refine ⟨_, ⟨AddCircle.fourier 1, ?_, rfl⟩, fun h ↦ hxy ?_⟩
  · change ContDiff ℝ ∞ fun x : ℝ ↦ AddCircle.fourier 1 (x : AddCircle T)
    simp only [AddCircle.fourier_coe_apply]
    have h : ContDiff ℝ ∞ fun x : ℝ ↦ (x : ℂ) := Complex.ofRealCLM.contDiff
    exact ((contDiff_const.mul h).div_const _).cexp
  · simp only [AddCircle.fourier_one] at h
    exact AddCircle.injective_toCircle hT.out.ne' (Circle.coe_inj.1 h)

/-- Every square matrix of smooth kernels on the circle is the sum of a quasi-regular matrix and a
matrix whose entries belong to the linear span of the products `x * e_h * y`. -/
theorem hasFiniteRankApproximation_circleKernels {h : circleFunctions T}
    (hh : ∫ u, ‖h.1 u‖ ^ 2 = 1) :
    HasFiniteRankApproximation fun _ : Unit ↦ circleRankOne h := by
  intro n S
  obtain ⟨δ, hδ, hq⟩ := isQuasiregular_circleKernels T n
  choose m f g hf hg hfg using fun k l ↦ exists_sum_mul_near separatesPoints_smoothCircle
    ⟨(S k l).1, continuous_circleKernel (S k l)⟩ hδ
  let f' (k l : Fin n) (i : Fin (m k l)) : circleFunctions T := ⟨f k l i, hf k l i⟩
  let g' (k l : Fin n) (i : Fin (m k l)) : circleFunctions T := ⟨g k l i, hg k l i⟩
  refine ⟨Matrix.of fun k l ↦ ∑ i, circleTensor (f' k l i) (g' k l i),
    fun k l ↦ sum_mem fun i _ ↦ circleTensor_mem_finiteRank hh _ _, hq _ fun k l ⟨u, v⟩ ↦ ?_⟩
  refine le_trans (le_of_eq ?_) (hfg k l u v).le
  have h₁ : (∑ i, circleTensor (f' k l i) (g' k l i)).1 (u, v) = ∑ i, f k l i u * g k l i v :=
    circleKernels.sum_apply _ _ _
  exact congrArg (fun z ↦ ‖(S k l).1 (u, v) - z‖) h₁

end Approximation

/-- **Proposition B.3 and the first part of Proposition 3.1 for the circle.** Let `h` be a smooth
complex function on the circle `S¹ = ℝ ⧸ ℤ T` with `∫ |h|² = 1`. The group `K_{ℂ,0}(B_{S¹})` of the
algebra `B_{S¹} = C^∞(S¹ × S¹)` of smooth kernels is infinite cyclic, and the class of the
idempotent `h(u) conj(h(v))` is a generator. -/
theorem zsmul_circleRankOne_bijective {h : circleFunctions T} (hh : ∫ u, ‖h.1 u‖ ^ 2 = 1) :
    Function.Bijective fun n : ℤ ↦
      n • relCls (circleRankOne h) (isIdempotentElem_circleRankOne hh) :=
  zsmul_relCls_bijective (isMinimalFamily_circleRankOne hh)
    (hasFiniteRankApproximation_circleKernels hh)

end KernelKZero
