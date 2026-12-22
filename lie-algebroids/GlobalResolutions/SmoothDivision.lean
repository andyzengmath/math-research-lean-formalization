module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff

@[expose] public section

/-!
# Smooth division along lines

The same integral computes the coefficients of a derivation in a chart
and divides a smooth function vanishing on the vertical axis by x.
The parameter in the integral always lies in the fixed interval [0,1].
-/

open MeasureTheory Set
open scoped ContDiff

noncomputable section

namespace GlobalResolutions.Smooth

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

def mean (g : E → ℝ) (a v : E) : ℝ := ∫ t in (0 : ℝ)..1, g (a + t • v)

theorem smooth_mean {g : E → ℝ} (hg : ContDiff ℝ ∞ g) {a v : F → E}
    (ha : ContDiff ℝ ∞ a) (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (fun p => mean g (a p) (v p)) := by
  simp only [mean, intervalIntegral.integral_of_le zero_le_one]
  apply ContDiff.parametric_integral (k := Icc (0 : ℝ) 1) isCompact_Icc
    Ioc_subset_Icc_self measure_Ioc_lt_top.ne
  exact hg.comp ((ha.comp contDiff_fst).add (contDiff_snd.smul (hv.comp contDiff_fst)))

theorem smooth_direction {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (v : E) :
    ContDiff ℝ ∞ (fun p => fderiv ℝ f p v) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

theorem line_hasDerivAt {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (a v : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => f (a + s • v)) (fderiv ℝ f (a + t • v) v) t := by
  have hd : HasDerivAt (fun s : ℝ => a + s • v) v t := by
    simpa using ((hasDerivAt_id' t).smul_const v).const_add a
  exact ((hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hd)

theorem sub_eq_mean {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (a v : E) :
    f (a + v) - f a = mean (fun p => fderiv ℝ f p v) a v := by
  have hc : Continuous (fun s : ℝ => fderiv ℝ f (a + s • v) v) :=
    (smooth_direction hf v).continuous.comp (by fun_prop)
  simpa [mean] using (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => line_hasDerivAt hf a v t) (hc.intervalIntegrable 0 1)).symm

/-- Hadamard division, including the limiting value when the scale is zero. -/
theorem sub_eq_mul_mean {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (a v : E) (c : ℝ) :
    f (a + c • v) - f a = c * mean (fun p => fderiv ℝ f p v) a (c • v) := by
  rw [sub_eq_mean hf]
  simp only [mean, map_smul, smul_eq_mul, intervalIntegral.integral_const_mul]

@[simp] theorem mean_zero (g : E → ℝ) (a : E) : mean g a 0 = g a := by
  simp [mean]

end GlobalResolutions.Smooth
