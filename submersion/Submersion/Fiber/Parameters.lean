module

public import Submersion.Fiber.Coefficient
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Fourier analysis with smooth parameters

A parameter derivative passes through the Fourier coefficient
map in the corresponding horizontal direction. The frequency
factor is constant during this differentiation.
-/

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Submersion.Fiber

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E × ℝ → ℂ}

def analyze (n : ℤ) (f : E × ℝ → ℂ) (x : E) := coeff n (fun t ↦ f (x,t))

theorem integrand (s : ContDiff ℝ ∞ f) (n : ℤ) :
    ContDiff ℝ ∞ (fun p : E × ℝ ↦ wave (-n) p.2 * f p) :=
  ((smooth_wave _).comp contDiff_snd).mul s

theorem smooth_analyze (s : ContDiff ℝ ∞ f) (n : ℤ) : ContDiff ℝ ∞ (analyze n f) :=
  ContDiff.parametric_integral (f := fun x t ↦ wave (-n) t * f (x,t))
    isCompact_Icc Ioc_subset_Icc_self measure_Ioc_lt_top.ne (integrand s n)

theorem integrand_derivative (s : ContDiff ℝ ∞ f) (n : ℤ) (x : E) (t : ℝ) :
    fderiv ℝ (fun y ↦ wave (-n) t * f (y,t)) x =
      wave (-n) t • (fderiv ℝ f (x,t)).comp (ContinuousLinearMap.inl ℝ E ℝ) :=
  (((s.differentiable (by simp) (x,t)).hasFDerivAt.comp x
    (hasFDerivAt_prodMk_left x t)).const_smul (wave (-n) t)).fderiv

theorem analyze_derivative (s : ContDiff ℝ ∞ f) (n : ℤ) (u : E) :
    (fun x ↦ fderiv ℝ (analyze n f) x u) =
      analyze n (fun p ↦ fderiv ℝ f p (u,0)) := by
  funext x
  have h := hasFDerivAt_integral_of_contDiffOn (𝕜 := ℝ) (s := Ioc (0:ℝ) 1)
    (μ := volume) (f := fun y t ↦ wave (-n) t * f (y,t)) (x₀ := x)
    univ_mem isCompact_Icc measure_Ioc_lt_top.ne Ioc_subset_Icc_self
    ((integrand s n).of_le (by simp)).contDiffOn
  have c : Continuous (fun t : ℝ ↦ wave (-n) t •
      (fderiv ℝ f (x,t)).comp (ContinuousLinearMap.inl ℝ E ℝ)) :=
    (smooth_wave _).continuous.smul
      (((s.continuous_fderiv (by simp)).comp
        ((continuous_const (y := x)).prodMk continuous_id)).clm_comp continuous_const)
  unfold analyze coeff
  rw [h.fderiv]
  simp_rw [integrand_derivative s n x]
  exact ContinuousLinearMap.integral_apply
    (c.integrableOn_Icc.mono_set Ioc_subset_Icc_self) u

theorem last_direction {g : E → ℂ} (s : ContDiff ℝ ∞ g) (x : E) {k : ℕ}
    (v : Fin (k+1) → E) :
    iteratedFDeriv ℝ (k+1) g x v =
      iteratedFDeriv ℝ k (fun y ↦ fderiv ℝ g y (v (Fin.last k))) x (Fin.init v) := by
  rw [iteratedFDeriv_succ_apply_right]
  let L := ContinuousLinearMap.apply ℝ ℂ (v (Fin.last k))
  have d : ContDiff ℝ ∞ (fderiv ℝ g) := s.fderiv_right (by simp)
  change _ = iteratedFDeriv ℝ k (L ∘ fderiv ℝ g) x _
  rw [L.iteratedFDeriv_comp_left d.contDiffAt (by simp)]
  rfl

theorem analyze_jet (s : ContDiff ℝ ∞ f) (n : ℤ) (x : E) (k : ℕ) (v : Fin k → E) :
    iteratedFDeriv ℝ k (analyze n f) x v =
      coeff n (fun t ↦ iteratedFDeriv ℝ k f (x,t) (fun j ↦ (v j,0))) := by
  induction k generalizing f with
  | zero => simp only [iteratedFDeriv_zero_apply]; rfl
  | succ k ih =>
    rw [last_direction (smooth_analyze s n), analyze_derivative s]
    have hs : ContDiff ℝ ∞ (fun p ↦ fderiv ℝ f p (v (Fin.last k),0)) :=
      (s.fderiv_right (by simp)).clm_apply contDiff_const
    rw [ih hs]
    simp_rw [last_direction s]
    rfl

theorem analyze_bound (s : ContDiff ℝ ∞ f) (n : ℤ) (x : E) (k : ℕ)
    {C : ℝ} (hc : 0 ≤ C) (h : ∀ t ∈ Icc (0:ℝ) 1, ‖iteratedFDeriv ℝ k f (x,t)‖ ≤ C) :
    ‖iteratedFDeriv ℝ k (analyze n f) x‖ ≤ C := by
  apply ContinuousMultilinearMap.opNorm_le_bound hc
  intro v
  rw [analyze_jet s]
  apply coeff_bound
  intro t ht
  refine ((iteratedFDeriv ℝ k f (x,t)).le_opNorm _).trans ?_
  simpa only [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)] using
    mul_le_mul_of_nonneg_right (h t ht) (Finset.prod_nonneg fun j _ ↦ norm_nonneg (v j))

end Submersion.Fiber
