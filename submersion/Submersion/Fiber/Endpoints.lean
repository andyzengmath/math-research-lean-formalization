module

public import Submersion.Fiber.Parameters

/-!
# Matching endpoint germs and integration by parts

The values at the two ends agree after every vertical derivative.
The derivative of a nonzero Fourier mode therefore gives an exact
recurrence, including all derivatives in the base.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Fiber

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E × ℝ → ℂ}

def Joined (f : E × ℝ → ℂ) :=
  ∀ x, (fun t ↦ f (x,t+1)) =ᶠ[𝓝 (0:ℝ)] (fun t ↦ f (x,t))

def vertical (f : E × ℝ → ℂ) (z : E × ℝ) := fderiv ℝ f z (0,1)

theorem vertical_deriv (s : ContDiff ℝ ∞ f) (x : E) (t : ℝ) :
    HasDerivAt (fun r ↦ f (x,r)) (vertical f (x,t)) t :=
  ((s.differentiable (by simp) (x,t)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_const t x).prodMk (hasDerivAt_id' t)))

theorem smooth_vertical (s : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (vertical f) :=
  (s.fderiv_right (by simp)).clm_apply contDiff_const

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem Joined.ends (h : Joined f) (x : E) : f (x,1) = f (x,0) := by
  simpa only [zero_add] using (h x).eq_of_nhds

theorem Joined.vertical (h : Joined f) (s : ContDiff ℝ ∞ f) :
    Joined (Fiber.vertical f) := by
  intro x
  filter_upwards [(h x).deriv] with t ht
  rw [← (vertical_deriv s x (t+1)).deriv, ← (vertical_deriv s x t).deriv,
    ← deriv_comp_add_const]
  exact ht

theorem periodic_derivative (s : ContDiff ℝ ∞ f) (h : Joined f) (n : ℤ) (hn : n ≠ 0) :
    analyze n (vertical f) = speed n • analyze n f := by
  funext x
  have a : Continuous (fun t ↦ vertical f (x,t)) :=
    (smooth_vertical s).continuous.comp ((continuous_const (y := x)).prodMk continuous_id)
  have eq := AddCircle.fourierCoeffOn_of_hasDerivAt (by norm_num : (0:ℝ) < 1) hn
    (f := fun t ↦ f (x,t)) (f' := fun t ↦ vertical f (x,t))
    (fun t _ ↦ vertical_deriv s x t) (a.intervalIntegrable _ _)
  simp only [h.ends, sub_self, mul_zero, Complex.ofReal_zero, Complex.ofReal_one,
    sub_zero, one_mul, zero_sub] at eq
  rw [Pi.smul_apply, smul_eq_mul, analyze, analyze, coeff_eq, coeff_eq, eq, speed]
  have pi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have ni : (n:ℂ) ≠ 0 := by exact_mod_cast hn
  field_simp [Complex.I_ne_zero]

theorem gain (s : ContDiff ℝ ∞ f) (h : Joined f) (n : ℤ) (hn : n ≠ 0) (x : E) (k : ℕ) :
    freq n * ‖iteratedFDeriv ℝ k (analyze n f) x‖ ≤
      ‖iteratedFDeriv ℝ k (analyze n (vertical f)) x‖ := by
  rw [periodic_derivative s h _ hn,
    iteratedFDeriv_const_smul_apply ((smooth_analyze s n).contDiffAt.of_le (by simp)), norm_smul]
  exact mul_le_mul_of_nonneg_right (freq_le hn) (norm_nonneg _)

end Submersion.Fiber
