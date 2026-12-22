module

public import Submersion.Factorization.Density.Linear
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# A finite-order approximation with a real smoothing parameter

The derivative of the smooth transition has integral one. At parameter
zero we recover the input, every nonzero parameter gives a smooth slice,
and the joint family has the full available finite regularity.
-/

@[expose] public section

noncomputable section

open Filter Set Topology MeasureTheory Function Real
open scoped ContDiff

namespace Submersion.Factorization.Density

def kernel : ℝ → ℝ := deriv smoothTransition

theorem kernel_smooth : ContDiff ℝ ∞ kernel :=
  (contDiff_infty_iff_deriv.mp smoothTransition.contDiff).2

theorem kernel_support : support kernel ⊆ Icc 0 1 := by
  intro x hx
  by_contra off
  apply hx
  rcases not_and_or.mp off with h | h
  · have eq : smoothTransition =ᶠ[𝓝 x] (fun _ ↦ (0 : ℝ)) := by
      filter_upwards [gt_mem_nhds (not_le.mp h)] with t ht
      exact smoothTransition.zero_of_nonpos ht.le
    exact eq.deriv_eq.trans (deriv_const _ _)
  · have eq : smoothTransition =ᶠ[𝓝 x] (fun _ ↦ (1 : ℝ)) := by
      filter_upwards [lt_mem_nhds (not_le.mp h)] with t ht
      exact smoothTransition.one_of_one_le ht.le
    exact eq.deriv_eq.trans (deriv_const _ _)

theorem kernel_integral : (∫ t in Icc 0 1, kernel t) = 1 := by
  have h : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  have e := intervalIntegral.integral_deriv_eq_sub (a := 0) (b := 1)
    (fun t _ ↦ h.differentiable (by simp) t) (kernel_smooth.continuous.intervalIntegrable _ _)
  simpa [kernel] using e

def average (f : ℝ → ℝ) (e x : ℝ) := ∫ t in Icc 0 1, kernel t * f (x - e*t)

theorem average_zero (f : ℝ → ℝ) : average f 0 = f := by
  funext x
  simp only [average, zero_mul, sub_zero, integral_mul_const, kernel_integral, one_mul]

theorem average_joint {f : ℝ → ℝ} {m : ℕ} (s : ContDiff ℝ m f) :
    ContDiff ℝ m (fun z : ℝ × ℝ ↦ average f z.1 z.2) := by
  apply ContDiff.parametric_integral
    (f := fun (z : ℝ × ℝ) t ↦ kernel t * f (z.2-z.1*t))
    isCompact_Icc Subset.rfl isCompact_Icc.measure_lt_top.ne
  exact ((kernel_smooth.of_le (by simp)).comp contDiff_snd).mul (s.comp (by fun_prop))

theorem average_smooth {f : ℝ → ℝ} (s : Continuous f) {e : ℝ} (ne : e ≠ 0) :
    ContDiff ℝ ∞ (average f e) := by
  let k (t : ℝ) := kernel (e⁻¹ * t)
  have sk : ContDiff ℝ ∞ k := kernel_smooth.comp (contDiff_const.mul contDiff_id)
  have ck : HasCompactSupport k := by
    apply HasCompactSupport.of_support_subset_isCompact
      ((isCompact_Icc (a := (0:ℝ)) (b := 1)).image
        (show Continuous (fun t : ℝ ↦ e * t) by fun_prop))
    intro t ht
    exact ⟨e⁻¹ * t, kernel_support ht, mul_inv_cancel_left₀ ne _⟩
  let g (x : ℝ) := convolution k f (ContinuousLinearMap.lsmul ℝ ℝ) volume x
  have sg : ContDiff ℝ ∞ g :=
    ck.contDiff_convolution_left _ sk (s.locallyIntegrable)
  have eq : average f e = fun x ↦ |e⁻¹| * g x := by
    funext x
    rw [average, setIntegral_eq_integral_of_forall_compl_eq_zero]
    · have a := Measure.integral_comp_smul (volume : Measure ℝ) (fun t ↦ k t * f (x-t)) e
      simpa only [g, convolution, ContinuousLinearMap.lsmul_apply, k, smul_eq_mul,
        inv_mul_cancel_left₀ ne, Module.finrank_self, pow_one] using a
    · intro t ht
      rw [show kernel t = 0 from notMem_support.mp (mt (@kernel_support t) ht), zero_mul]
  rw [eq]
  exact contDiff_const.mul sg

end Submersion.Factorization.Density
