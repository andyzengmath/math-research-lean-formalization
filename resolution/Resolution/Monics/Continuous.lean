module

public import Resolution.Monics.Bounds
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.ExtendFrom

/-!
# Continuous quotients by separated monics

The common quotient `W = β / P = -α / Q` extends continuously across the zeros of `P` and `Q`.
-/

@[expose] public section

noncomputable section

open Filter Topology Set
open scoped ContDiff

namespace Resolution

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] {u v : X}
  {P Q α β : X → ℝ}

omit [FiniteDimensional ℝ X] in
/-- The derivative of a function along a direction in which it is constant vanishes. -/
private theorem ConstantAlong.fderiv_apply_eq_zero (h : ConstantAlong u Q) {x : X}
    (hQ : DifferentiableAt ℝ Q x) : fderiv ℝ Q x u = 0 := by
  rw [← hQ.lineDeriv_eq_fderiv, lineDeriv]
  simp [h x]

omit [FiniteDimensional ℝ X] in
/-- A function monic along `u` is nonzero at points `x + τ • u` with arbitrarily small `τ > 0`. -/
private theorem MonicAlong.exists_ne_zero {d : ℕ} (h : MonicAlong u d P) (x : X) {δ : ℝ}
    (pos : 0 < δ) : ∃ τ ∈ Ioo 0 δ, P (x + τ • u) ≠ 0 := by
  obtain ⟨q, monic, -, eq⟩ := h x
  obtain ⟨τ, mem, ne⟩ := (Ioo_infinite pos).exists_notMem_finset q.roots.toFinset
  refine ⟨τ, mem, fun zero ↦ ne ?_⟩
  rw [Multiset.mem_toFinset, Polynomial.mem_roots monic.ne_zero, Polynomial.IsRoot, ← eq, zero]

/-- The derivative of `α` along `u` is locally bounded by a multiple of `Q`: it satisfies a relation
of the same kind as `α`, with `P * P` in place of `P`. -/
private theorem exists_fderiv_bound (h : SeparatedMonics u v P Q) (hα : ContDiff ℝ ∞ α)
    (hβ : ContDiff ℝ ∞ β) (rel : ∀ x, P x * α x + Q x * β x = 0) (r : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖x‖ ≤ r → |fderiv ℝ α x u| ≤ C * |Q x| := by
  have along {f : X → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ fun x ↦ fderiv ℝ f x u :=
    (hf.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const
  have diff {f : X → ℝ} (hf : ContDiff ℝ ∞ f) (x : X) : DifferentiableAt ℝ f x :=
    hf.differentiable (by simp) x
  have smooth : ContDiff ℝ ∞ fun x ↦ P x * fderiv ℝ β x u - β x * fderiv ℝ P x u :=
    (h.smooth_left.mul (along hβ)).sub (hβ.mul (along h.smooth_left))
  refine exists_bound h.sq_left (along hα) smooth (fun x ↦ ?_) r
  have hP := diff h.smooth_left x
  have hQ := diff h.smooth_right x
  have zero : fderiv ℝ (fun x ↦ P x * α x + Q x * β x) x u = 0 := by
    simp [funext rel]
  rw [fderiv_fun_add (hP.fun_mul (diff hα x)) (hQ.fun_mul (diff hβ x)),
    fderiv_fun_mul hP (diff hα x), fderiv_fun_mul hQ (diff hβ x)] at zero
  simp only [add_apply, smul_apply, smul_eq_mul, h.constant_right.fderiv_apply_eq_zero hQ,
    mul_zero, add_zero] at zero
  linear_combination P x * zero - fderiv ℝ P x u * rel x

omit [FiniteDimensional ℝ X] in
/-- If the derivative of `α` along `u` is bounded by `C * |Q|` and `Q` is constant along `u`, then
`α / Q` varies by at most `C * τ` between `x` and `x + τ • u`. -/
private theorem abs_div_sub_div_le (h : ConstantAlong u Q) (hα : Differentiable ℝ α) {C r : ℝ}
    (bound : ∀ x, ‖x‖ ≤ r → |fderiv ℝ α x u| ≤ C * |Q x|) {x : X} (ne : Q x ≠ 0)
    (hx : ‖x‖ + ‖u‖ ≤ r) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    |α (x + τ • u) / Q (x + τ • u) - α x / Q x| ≤ C * τ := by
  have der (t : ℝ) : HasDerivAt (fun t : ℝ ↦ α (x + t • u)) (fderiv ℝ α (x + t • u) u) t := by
    have line : HasDerivAt (fun t : ℝ ↦ x + t • u) u t := by
      simpa using ((hasDerivAt_id t).smul_const u).const_add x
    exact (hα (x + t • u)).hasFDerivAt.comp_hasDerivAt t line
  have small (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖x + t • u‖ ≤ r := by
    calc ‖x + t • u‖ ≤ ‖x‖ + ‖t • u‖ := norm_add_le _ _
      _ ≤ ‖x‖ + ‖u‖ := by
        rw [norm_smul, Real.norm_of_nonneg ht.1]
        gcongr
        exact mul_le_of_le_one_left (norm_nonneg u) ht.2
      _ ≤ r := hx
  have mean := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := 1) (C := C * |Q x|)
    (fun t _ ↦ (der t).hasDerivWithinAt)
    (fun t ht ↦ by
      rw [Real.norm_eq_abs, ← h x t]
      exact bound _ (small t (Ico_subset_Icc_self ht))) τ hτ
  rw [h x τ, ← sub_div, abs_div, div_le_iff₀ (abs_pos.mpr ne)]
  simpa [mul_right_comm] using mean

/-- Near every point, the quotient `α / Q` is arbitrarily close to a constant where `Q` is
nonzero. The constant is the value of `-β / P` at a nearby point of the parallel to `u`. -/
private theorem exists_eventually_abs_div_sub_lt (h : SeparatedMonics u v P Q)
    (hα : ContDiff ℝ ∞ α) (hβ : ContDiff ℝ ∞ β) (rel : ∀ x, P x * α x + Q x * β x = 0) (x₀ : X)
    {ε : ℝ} (pos : 0 < ε) : ∃ L : ℝ, ∀ᶠ x in 𝓝 x₀, Q x ≠ 0 → |α x / Q x - L| < ε := by
  obtain ⟨d, hd⟩ := h.monic_left
  obtain ⟨C, hC, bound⟩ := exists_fderiv_bound h hα hβ rel (‖x₀‖ + 1 + ‖u‖)
  obtain ⟨τ, ⟨τ_pos, τ_lt⟩, ne⟩ :=
    hd.exists_ne_zero x₀ (δ := min 1 (ε / (2 * (C + 1)))) (by positivity)
  have small : C * τ ≤ ε / 2 := by
    have := (τ_lt.trans_le (min_le_right _ _)).le
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have shift : Continuous fun x : X ↦ x + τ • u := by fun_prop
  have contP : ContinuousAt (fun x ↦ P (x + τ • u)) x₀ :=
    (h.smooth_left.continuous.comp shift).continuousAt
  have cont : ContinuousAt (fun x ↦ β (x + τ • u) / P (x + τ • u)) x₀ :=
    (hβ.continuous.comp shift).continuousAt.div contP ne
  have near : ∀ᶠ x in 𝓝 x₀,
      |β (x + τ • u) / P (x + τ • u) - β (x₀ + τ • u) / P (x₀ + τ • u)| < ε / 2 :=
    Metric.tendsto_nhds.mp cont (ε / 2) (by positivity)
  have bounded : ∀ᶠ x in 𝓝 x₀, ‖x‖ < ‖x₀‖ + 1 :=
    (continuous_norm.tendsto x₀).eventually_lt_const (lt_add_one _)
  refine ⟨-(β (x₀ + τ • u) / P (x₀ + τ • u)), ?_⟩
  filter_upwards [near, contP.eventually_ne ne, bounded] with x close hP hx hQ
  have var := abs_div_sub_div_le h.constant_right (hα.differentiable (by simp)) bound hQ
    (by linarith) ⟨τ_pos.le, (τ_lt.trans_le (min_le_left _ _)).le⟩
  have swap : α (x + τ • u) / Q (x + τ • u) = -(β (x + τ • u) / P (x + τ • u)) := by
    rw [← neg_div, div_eq_div_iff (by rwa [h.constant_right x τ]) hP]
    linear_combination rel (x + τ • u)
  rw [swap] at var
  rw [abs_lt] at close ⊢
  constructor <;> linarith [abs_le.mp var]

/-- The quotient `α / Q` has a limit at every point within the set where `Q` is nonzero. -/
private theorem exists_tendsto_div (h : SeparatedMonics u v P Q) (hα : ContDiff ℝ ∞ α)
    (hβ : ContDiff ℝ ∞ β) (rel : ∀ x, P x * α x + Q x * β x = 0) (x₀ : X) :
    ∃ y, Tendsto (fun x ↦ α x / Q x) (𝓝[{x | Q x ≠ 0}] x₀) (𝓝 y) := by
  obtain ⟨e, he⟩ := h.monic_right
  have : (𝓝[{x | Q x ≠ 0}] x₀).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (he.dense x₀)
  refine cauchy_map_iff_exists_tendsto.mp (Metric.cauchy_iff.mpr ⟨inferInstance, fun ε pos ↦ ?_⟩)
  obtain ⟨L, close⟩ := exists_eventually_abs_div_sub_lt h hα hβ rel x₀ (half_pos pos)
  refine ⟨Metric.ball L (ε / 2), eventually_nhdsWithin_iff.mpr close, fun a ha b hb ↦ ?_⟩
  linarith [dist_triangle_right a b L, Metric.mem_ball.mp ha, Metric.mem_ball.mp hb]

theorem exists_continuous_quotient (h : SeparatedMonics u v P Q) (hα : ContDiff ℝ ∞ α)
    (hβ : ContDiff ℝ ∞ β) (rel : ∀ x, P x * α x + Q x * β x = 0) :
    ∃ W : X → ℝ, Continuous W ∧ ∀ x, β x = P x * W x ∧ α x = -(Q x * W x) := by
  obtain ⟨e, he⟩ := h.monic_right
  let R : X → ℝ := extendFrom {x | Q x ≠ 0} fun x ↦ α x / Q x
  have contR : Continuous R := continuous_extendFrom he.dense (exists_tendsto_div h hα hβ rel)
  have eqR (x : X) (hx : Q x ≠ 0) : R x = α x / Q x := extendFrom_extends
    (hα.continuous.continuousOn.div h.smooth_right.continuous.continuousOn fun _ hx ↦ hx) x hx
  have eqα : α = fun x ↦ Q x * R x :=
    hα.continuous.ext_on he.dense (h.smooth_right.continuous.mul contR) fun x hx ↦ by
      simp only [eqR x hx, mul_div_cancel₀ (α x) hx]
  have eqβ : β = fun x ↦ -(P x * R x) :=
    hβ.continuous.ext_on he.dense (h.smooth_left.continuous.mul contR).neg fun x hx ↦ by
      refine mul_left_cancel₀ hx ?_
      linear_combination rel x - P x * congrFun eqα x
  exact ⟨fun x ↦ -R x, contR.neg, fun x ↦ ⟨by simp [congrFun eqβ x], by simp [congrFun eqα x]⟩⟩

end Resolution
