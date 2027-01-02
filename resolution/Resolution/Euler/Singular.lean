module

public import Resolution.Analysis.Matrices
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Submersion.Interval.Slices

/-!
# Singular linear equations with a large constant

If `n` is large compared with `M`, the system `t Δ' + n Δ = M(x, t) Δ + ∑ₗ Nₗ(x, t) gₗ` has at most
one solution on `[0, 1]`: it is the fixed point of a contraction of the space of continuous
functions on `[0, 1]`. The fixed point depends linearly on the `gₗ` and smoothly on `x`.
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ContDiff Matrix unitInterval

namespace Resolution

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {m : ℕ}

section Operators

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The integrand `rⁿ f(r t)` of the mean values is continuous in `(t, r)`. -/
private theorem continuous_average (n : ℕ) (f : C(I, F)) :
    Continuous fun z : ℝ × ℝ ↦ z.2 ^ n • Set.IccExtend zero_le_one f (z.2 * z.1) := by
  have := f.continuous.Icc_extend' (h := zero_le_one)
  fun_prop

/-- The integrand `rⁿ f(r t)` of the mean values is integrable on `[0, 1]`. -/
private theorem intervalIntegrable_average (n : ℕ) (f : C(I, F)) (t : ℝ) :
    IntervalIntegrable (fun r : ℝ ↦ r ^ n • Set.IccExtend zero_le_one f (r * t))
      MeasureTheory.volume 0 1 :=
  ((continuous_average n f).comp (Continuous.prodMk_right t)).intervalIntegrable 0 1

/-- The mean values of `f` are bounded by `‖f‖ / (n + 1)`. -/
private theorem norm_average_le (n : ℕ) (f : C(I, F)) (t : ℝ) :
    ‖∫ r in (0 : ℝ)..1, r ^ n • Set.IccExtend zero_le_one f (r * t)‖ ≤ 1 / (n + 1) * ‖f‖ := by
  have total : ∫ r in (0 : ℝ)..1, r ^ n * ‖f‖ = 1 / (n + 1) * ‖f‖ := by
    rw [intervalIntegral.integral_mul_const, integral_pow]
    simp
  rw [← total]
  refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one (.of_forall fun r hr ↦ ?_)
    ((by fun_prop : Continuous fun r : ℝ ↦ r ^ n * ‖f‖).intervalIntegrable 0 1)
  rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hr.1.le n)]
  exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (pow_nonneg hr.1.le n)

/-- The mean values `∫₀¹ rⁿ f(r t) dr` of a continuous function on `[0, 1]`. -/
private def average (n : ℕ) : C(I, F) →L[ℝ] C(I, F) :=
  LinearMap.mkContinuous
    { toFun f := ⟨fun t ↦ ∫ r in (0 : ℝ)..1, r ^ n • Set.IccExtend zero_le_one f (r * t),
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (f := fun (t : I) r ↦ r ^ n • Set.IccExtend zero_le_one f (r * t))
          ((continuous_average n f).comp (continuous_subtypeVal.prodMap continuous_id)) 0 1⟩
      map_add' f g := by
        ext t
        exact (intervalIntegral.integral_congr fun r _ ↦ smul_add _ _ _).trans
          (intervalIntegral.integral_add (intervalIntegrable_average n f t)
            (intervalIntegrable_average n g t))
      map_smul' a f := by
        ext t
        exact (intervalIntegral.integral_congr fun r _ ↦ smul_comm _ _ _).trans
          (intervalIntegral.integral_smul a _) }
    (1 / (n + 1)) fun f ↦
      (ContinuousMap.norm_le _ (by positivity)).mpr fun t ↦ norm_average_le n f t

/-- The value of `average n f` at `t` is `∫₀¹ rⁿ f(r t) dr`. -/
private theorem average_apply (n : ℕ) (f : C(I, F)) (t : I) :
    average n f t = ∫ r in (0 : ℝ)..1, r ^ n • Set.IccExtend zero_le_one f (r * t) := rfl

/-- The operator norm of `average n` is at most `1 / (n + 1)`. -/
private theorem opNorm_average_le (n : ℕ) :
    ‖(average n : C(I, F) →L[ℝ] C(I, F))‖ ≤ 1 / (n + 1) :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

/-- The pointwise application of a continuous family of linear maps to a continuous function. -/
private def multiply : C(I, F →L[ℝ] F) →L[ℝ] C(I, F) →L[ℝ] C(I, F) :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun A f ↦ ⟨fun t ↦ A t (f t), A.continuous.clm_apply f.continuous⟩)
      (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
      (fun A f g ↦ ContinuousMap.ext fun t ↦ map_add (A t) (f t) (g t))
      (fun r A f ↦ ContinuousMap.ext fun t ↦ map_smul (A t) r (f t)))
    1 fun A f ↦ (ContinuousMap.norm_le _ (by positivity)).mpr fun t ↦ by
      rw [one_mul]
      exact (A t).le_of_opNorm_le_of_le (A.norm_coe_le_norm t) (f.norm_coe_le_norm t)

/-- The operator norm of the pointwise application of `A` is at most `‖A‖`. -/
private theorem opNorm_multiply_le (A : C(I, F →L[ℝ] F)) : ‖multiply A‖ ≤ ‖A‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun f ↦ ?_
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t ↦ ?_
  exact (A t).le_of_opNorm_le_of_le (A.norm_coe_le_norm t) (f.norm_coe_le_norm t)

/-- A solution of `t Δ' + (n + 1) Δ = f` on `[0, 1]` consists of the mean values of `f`. -/
private theorem eq_average [CompleteSpace F] {Δ : ℝ → F} (hΔ : ContDiff ℝ 1 Δ) (n : ℕ)
    (f : C(I, F)) (h : ∀ t : I, (t : ℝ) • deriv Δ t + ((n + 1 : ℕ) : ℝ) • Δ t = f t) (t : I) :
    Δ t = average n f t := by
  have deriv_at (r : ℝ) : HasDerivAt (fun r : ℝ ↦ r ^ (n + 1) • Δ (r * t))
      (r ^ (n + 1) • ((t : ℝ) • deriv Δ (r * t)) + (((n + 1 : ℕ) : ℝ) * r ^ n) • Δ (r * t)) r := by
    have inner : HasDerivAt (fun r : ℝ ↦ r * t) (t : ℝ) r := by
      simpa using (hasDerivAt_id r).mul_const (t : ℝ)
    have outer : HasDerivAt Δ (deriv Δ (r * t)) (r * t) :=
      ((hΔ.differentiable one_ne_zero) _).hasDerivAt
    exact (hasDerivAt_pow (n + 1) r).smul (outer.scomp r inner)
  have cont : Continuous fun r : ℝ ↦
      r ^ (n + 1) • ((t : ℝ) • deriv Δ (r * t)) + (((n + 1 : ℕ) : ℝ) * r ^ n) • Δ (r * t) := by
    have c₀ := hΔ.continuous
    have c₁ := hΔ.continuous_deriv le_rfl
    fun_prop
  have value := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (fun r _ ↦ deriv_at r) (cont.intervalIntegrable 0 1)
  have same : average n f t = ∫ r in (0 : ℝ)..1,
      (r ^ (n + 1) • ((t : ℝ) • deriv Δ (r * t)) + (((n + 1 : ℕ) : ℝ) * r ^ n) • Δ (r * t)) := by
    rw [average_apply]
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hr
    have mem : r * t ∈ Set.Icc (0 : ℝ) 1 := unitInterval.mul_mem hr t.2
    simp only [Set.IccExtend_of_mem zero_le_one f mem, ← h]
    module
  rw [same, value]
  simp

/-- For large `n` the averaged application of a family of linear maps is a contraction. -/
private theorem norm_average_comp_multiply_lt_one {A : C(I, F →L[ℝ] F)} {n : ℕ}
    (h : ‖A‖ < n + 1) : ‖(average n).comp (multiply A)‖ < 1 := by
  have pos : (0 : ℝ) < n + 1 := by positivity
  calc ‖(average n).comp (multiply A)‖
      ≤ 1 / (n + 1) * ‖A‖ := (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
        mul_le_mul (opNorm_average_le n) (opNorm_multiply_le A) (norm_nonneg _) (by positivity)
    _ < 1 := by rwa [one_div_mul_eq_div, div_lt_one pos]

/-- The inverse of `1 - average n ∘ A` depends smoothly on `A` where `n` is large compared with
`A`. -/
private theorem contDiffAt_inverse_average [CompleteSpace F] {A : X → C(I, F →L[ℝ] F)} {n : ℕ}
    {x : X} (hA : ContDiffAt ℝ ∞ A x) (h : ‖A x‖ < n + 1) :
    ContDiffAt ℝ ∞ (fun x ↦ Ring.inverse (1 - (average n).comp (multiply (A x)))) x := by
  have left : ContDiffAt ℝ ∞ (fun x ↦ multiply (A x)) x :=
    (ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := C(I, F →L[ℝ] F))
      (F := C(I, F) →L[ℝ] C(I, F)) multiply).contDiffAt.comp x hA
  have outer := contDiffAt_ringInverse ℝ (n := ∞)
    (Units.oneSub _ (norm_average_comp_multiply_lt_one h))
  exact outer.comp x (contDiffAt_const.sub (contDiffAt_const.clm_comp left))

/-- The linear map that sends `v` to the value at `1` of the fixed point of
`f ↦ average n (A f + B v)`. -/
private def endpoint (n : ℕ) (A B : C(I, F →L[ℝ] F)) : F →L[ℝ] F :=
  (ContinuousMap.evalCLM ℝ (1 : I)).comp
    ((Ring.inverse (1 - (average n).comp (multiply A))).comp
      ((average n).comp (Submersion.Interval.applyFamily B)))

/-- The linear map `endpoint n (A x) (B x)` depends smoothly on `x` where `n` is large compared
with `A x`. -/
private theorem contDiffAt_endpoint [CompleteSpace F] {A B : X → C(I, F →L[ℝ] F)}
    (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B) {n : ℕ} {x : X} (h : ‖A x‖ < n + 1) :
    ContDiffAt ℝ ∞ (fun x ↦ endpoint n (A x) (B x)) x := by
  have right : ContDiff ℝ ∞ fun x ↦ Submersion.Interval.applyFamily (B x) :=
    (ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := C(I, F →L[ℝ] F))
      (F := F →L[ℝ] C(I, F)) Submersion.Interval.applyFamily).comp hB
  exact contDiffAt_const.clm_comp ((contDiffAt_inverse_average hA.contDiffAt h).clm_comp
    (contDiffAt_const.clm_comp right.contDiffAt))

/-- A solution of `t Δ' + (n + 1) Δ = A Δ + ∑ₗ Bₗ gₗ` on `[0, 1]` is a fixed point, and its value at
`1` is the sum of the images of the `gₗ` under the maps `endpoint n A Bₗ`. -/
private theorem eq_sum_endpoint [CompleteSpace F] {k n : ℕ} {A : C(I, F →L[ℝ] F)}
    {B : Fin k → C(I, F →L[ℝ] F)} (h : ‖A‖ < n + 1) {Δ : ℝ → F} (hΔ : ContDiff ℝ 1 Δ)
    (g : Fin k → F) (eq : ∀ t : I, (t : ℝ) • deriv Δ t + ((n + 1 : ℕ) : ℝ) • Δ t =
      A t (Δ t) + ∑ l, B l t (g l)) :
    Δ 1 = ∑ l, endpoint n A (B l) (g l) := by
  let D : C(I, F) := ⟨fun t ↦ Δ t, hΔ.continuous.comp continuous_subtypeVal⟩
  let T : C(I, F) →L[ℝ] C(I, F) := (average n).comp (multiply A)
  let b : C(I, F) := ∑ l, Submersion.Interval.applyFamily (B l) (g l)
  have fixed : D = average n (multiply A D + b) := by
    ext t
    refine eq_average hΔ n _ (fun t ↦ ?_) t
    rw [eq t, add_apply, _root_.sum_apply]
    rfl
  have unit : IsUnit (1 - T) := isUnit_one_sub_of_norm_lt_one (norm_average_comp_multiply_lt_one h)
  have moved : (1 - T) D = average n b := by
    change D - T D = average n b
    rw [sub_eq_iff_eq_add']
    exact fixed.trans (map_add _ _ _)
  have solved : D = Ring.inverse (1 - T) (average n b) := by
    rw [← moved]
    exact (DFunLike.congr_fun (Ring.inverse_mul_cancel _ unit) D).symm
  have value := congrArg (ContinuousMap.evalCLM ℝ (1 : I)) solved
  rw [map_sum, map_sum, map_sum] at value
  exact value

end Operators

/-- A smooth matrix function of `(x, t)` is a smooth family, with parameter `x`, of continuous
functions of `t` with values in the linear maps. -/
private theorem exists_family {M : X × ℝ → Matrix (Fin m) (Fin m) ℝ}
    (hM : ∀ a b, ContDiff ℝ ∞ fun z ↦ M z a b) :
    ∃ A : X → C(I, (Fin m → ℝ) →L[ℝ] Fin m → ℝ), ContDiff ℝ ∞ A ∧
      ∀ x (t : I) v, A x t v = M (x, t) *ᵥ v := by
  let u (z : ℝ × X) : (Fin m → ℝ) →L[ℝ] Fin m → ℝ :=
    (M (z.2, z.1)).mulVecLin.toContinuousLinearMap
  have smooth : ContDiff ℝ ∞ u := by
    refine contDiff_clm_apply_iff.mpr fun v ↦ contDiff_pi.mpr fun a ↦ ?_
    change ContDiff ℝ ∞ fun z : ℝ × X ↦ ∑ b, M (z.2, z.1) a b * v b
    exact ContDiff.sum fun b _ ↦
      ((hM a b).comp (contDiff_snd.prodMk contDiff_fst)).mul contDiff_const
  obtain ⟨A, hA, eq⟩ := Submersion.Interval.smooth_slices isOpen_univ isOpen_univ
    (smooth.contDiffOn (s := Set.univ ×ˢ Set.univ)) (p := fun t : I ↦ (t : ℝ))
    continuous_subtypeVal fun _ ↦ trivial
  exact ⟨A, contDiffOn_univ.mp hA, fun x t v ↦ by rw [eq x trivial t]; rfl⟩

/-- A solution of the singular system `t Δ' + n Δ = M(x, t) Δ + ∑ₗ Nₗ(x, t) gₗ` with a large
constant `n` takes at `t = 1` the value `∑ₗ qₗ(x) gₗ`, where the matrices `qₗ` are smooth in `x` and
do not depend on the solution. If `Nₗ` vanishes for `x = x₀`, so does `qₗ`. -/
theorem exists_singular_value {M : X × ℝ → Matrix (Fin m) (Fin m) ℝ}
    (hM : ∀ a b, ContDiff ℝ ∞ fun z ↦ M z a b) (x₀ : X) :
    ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∀ (k : ℕ) (N : Fin k → X × ℝ → Matrix (Fin m) (Fin m) ℝ),
      (∀ l a b, ContDiff ℝ ∞ fun z ↦ N l z a b) →
        ∃ q : Fin k → X → Matrix (Fin m) (Fin m) ℝ, (∀ l, SmoothMatrix (q l) x₀) ∧
          (∀ l, (∀ t, N l (x₀, t) = 0) → q l x₀ = 0) ∧
          ∀ᶠ x in 𝓝 x₀, ∀ (Δ : ℝ → Fin m → ℝ) (g : Fin k → Fin m → ℝ), ContDiff ℝ 1 Δ →
            (∀ t ∈ Set.Icc (0 : ℝ) 1, t • deriv Δ t + (n : ℝ) • Δ t =
              M (x, t) *ᵥ Δ t + ∑ l, N l (x, t) *ᵥ g l) →
            Δ 1 = ∑ l, q l x *ᵥ g l := by
  obtain ⟨A, hA, eqA⟩ := exists_family hM
  obtain ⟨n₀, large⟩ := exists_nat_gt ‖A x₀‖
  refine ⟨n₀, fun n hn k N hN ↦ ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun zero ↦ ?_
    have none : n₀ = 0 := by lia
    rw [none, Nat.cast_zero] at large
    exact large.not_ge (norm_nonneg _)
  choose B hB eqB using fun l ↦ exists_family (hN l)
  have small : ∀ᶠ x in 𝓝 x₀, ‖A x‖ < n + 1 := by
    refine hA.continuous.norm.continuousAt.eventually_lt continuousAt_const (large.trans_le ?_)
    exact_mod_cast hn
  refine ⟨fun l x ↦ LinearMap.toMatrix' (endpoint n (A x) (B l x) : (Fin m → ℝ) →ₗ[ℝ] Fin m → ℝ),
    fun l a b ↦ ?_, fun l zero ↦ ?_, ?_⟩
  · filter_upwards [small] with x hx
    simp only [LinearMap.toMatrix'_apply]
    exact contDiffAt_pi.mp ((contDiffAt_endpoint hA (hB l) hx).clm_apply contDiffAt_const) a
  · have none : B l x₀ = 0 := by
      ext t v a
      rw [eqB, zero, Matrix.zero_mulVec]
      rfl
    simp only [none, endpoint, map_zero, ContinuousLinearMap.comp_zero]
    exact map_zero _
  · filter_upwards [small] with x hx Δ g hΔ eq
    simp only [LinearMap.toMatrix'_mulVec]
    refine eq_sum_endpoint hx hΔ g fun t ↦ ?_
    rw [eq t t.2, eqA]
    simp only [eqB]

end Resolution
