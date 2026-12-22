module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Uniform smooth estimates for bounded inputs to a fixed convolution

The derivatives can all be moved onto the one compactly supported
kernel. The constants are independent of the measurable superlevel
set that will be smoothed.
-/

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Submersion.Division

open ContinuousLinearMap ExistsContDiffBumpBase

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

local notation "μ" => Measure.addHaar

theorem convolution_bound {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    (n : ℕ) (L : V →L[ℝ] ℝ →L[ℝ] W) {f : E → V}
    (cf : HasCompactSupport f) (sf : ContDiff ℝ ∞ f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ g : E → ℝ, LocallyIntegrable g μ → (∀ x, ‖g x‖ ≤ 1) →
      ∀ x, ‖iteratedFDeriv ℝ n (convolution f g L μ) x‖ ≤ M := by
  induction n generalizing V W with
  | zero =>
    let C := ∫ t, ‖L‖ * ‖f t‖ ∂μ
    refine ⟨max C 0, le_max_right _ _, fun g _ small x ↦ ?_⟩
    rw [norm_iteratedFDeriv_zero]
    refine le_max_of_le_left ?_
    have hi : Integrable f μ := sf.continuous.integrable_of_hasCompactSupport cf
    have int := hi.norm.const_mul ‖L‖
    apply norm_integral_le_of_norm_le int
    exact Eventually.of_forall fun t ↦ (L.le_opNorm₂ _ _).trans
      (mul_le_of_le_one_right (by positivity) (small (x-t)))
  | succ n ih =>
    obtain ⟨M, p, est⟩ := ih (L.precompL E) (cf.fderiv ℝ) (sf.fderiv_right (by simp))
    refine ⟨M, p, ?_⟩
    intro g lg small x
    have d : fderiv ℝ (convolution f g L μ) =
        convolution (fderiv ℝ f) g (L.precompL E) μ :=
      funext fun y ↦ (cf.hasFDerivAt_convolution_left L (sf.of_le (by simp)) lg y).fderiv
    rw [← norm_iteratedFDeriv_fderiv, d]
    exact est g lg small x

def kernel (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] : E → ℝ := w (1/8)

theorem kernel_smooth (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    ContDiff ℝ ∞ (kernel E) := by
  rw [kernel, w_def]
  have sc : ContDiff ℝ ∞ (fun x : E ↦ (1/8:ℝ)⁻¹ • x) := by fun_prop
  simp only [smul_eq_mul]
  exact contDiff_const.mul ((u_smooth E).comp sc)

theorem kernel_compact (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    HasCompactSupport (kernel E) :=
  w_compact_support E (by norm_num : (0:ℝ) < 1/8)

def blur (g : E → ℝ) := convolution (kernel E) g (lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ) μ

theorem blur_smooth {g : E → ℝ} (hg : LocallyIntegrable g μ) : ContDiff ℝ ∞ (blur g) :=
  (kernel_compact E).contDiff_convolution_left _ (kernel_smooth E) hg

theorem blur_bound (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (n : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ g : E → ℝ, LocallyIntegrable g μ → (∀ x, ‖g x‖ ≤ 1) →
      ∀ x, ‖iteratedFDeriv ℝ n (blur g) x‖ ≤ M :=
  convolution_bound n _ (kernel_compact E) (kernel_smooth E)

theorem blur_nonneg {g : E → ℝ} (h : ∀ x, 0 ≤ g x) (x) : 0 ≤ blur g x :=
  integral_nonneg (fun t ↦ mul_nonneg (w_nonneg (1/8) t) (h (x-t)))

theorem blur_eq {g : E → ℝ} {x : E} {c : ℝ} (h : ∀ y ∈ ball x (1/8), g y = c) :
    blur g x = c := by
  have pos : (0:ℝ) < 1/8 := by norm_num
  have e := h x (mem_ball_self pos)
  unfold blur kernel
  rw [convolution_eq_right' _ (w_support E pos).subset (fun _ hy ↦ (h _ hy).trans e.symm)]
  simp only [lsmul_apply, smul_eq_mul, integral_mul_const, w_integral E pos, e, one_mul]

end Submersion.Division
