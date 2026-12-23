import Hopf.Analysis

/-! # Second derivatives at a local minimum and along a curve through a critical point -/

namespace Hopf.Ambient.Deformation

open Filter Set
open scoped ContDiff Topology

/-- At a local minimum the second derivative of a smooth real function is nonnegative. -/
theorem second_nonneg_min {f : ℝ → ℝ} (hf : ContDiffAt ℝ ∞ f 0)
    (h : IsLocalMin f 0) : 0 ≤ deriv (deriv f) 0 := by
  by_contra! hneg
  have hd := (hf.derivWithin (m := 1) (by simp)).differentiableAt_one.hasDerivAt
  have right : ∀ᶠ t in 𝓝[>] (0 : ℝ), deriv f t < 0 := by
    filter_upwards [hd.tendsto_slope_zero_right.eventually_lt_const hneg,
      self_mem_nhdsWithin] with t hs ht
    change 0 < t at ht
    have hprod : t⁻¹ * deriv f t < 0 := by
      simpa only [zero_add, h.deriv_eq_zero, sub_zero, smul_eq_mul] using hs
    exact lt_of_not_ge fun hn ↦ (not_lt_of_ge (mul_nonneg (inv_nonneg.mpr ht.le) hn)) hprod
  have hmin : ∀ᶠ t in 𝓝 0, f 0 ≤ f t := h
  have good : ∀ᶠ t in 𝓝 0,
      (0 < t → deriv f t < 0) ∧ ContDiffAt ℝ 1 f t ∧ f 0 ≤ f t :=
    (eventually_nhdsWithin_iff.mp right).and
      (((hf.of_le (m := 1) (by simp)).eventually (by simp)).and hmin)
  obtain ⟨r, hr, hgood⟩ := Metric.eventually_nhds_iff.mp good
  have hr' : 0 < r / 2 := by positivity
  have near {t : ℝ} (ht : t ∈ Icc 0 (r / 2)) : dist t 0 < r := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    linarith only [ht.2, hr]
  obtain ⟨c, hc, heq⟩ := exists_deriv_eq_slope f hr'
    (fun t ht ↦ (hgood (near ht)).2.1.continuousAt.continuousWithinAt)
    (fun t ht ↦ (hgood (near (Ioo_subset_Icc_self ht))).2.1.differentiableAt_one
      |>.differentiableWithinAt)
  have hcneg := (hgood (near (Ioo_subset_Icc_self hc))).1 hc.1
  have hinc := (hgood (near (right_mem_Icc.mpr hr'.le))).2.2
  exact hcneg.not_ge (heq ▸ div_nonneg (sub_nonneg.mpr hinc) (sub_nonneg.mpr hr'.le))

/-- At a critical point the second derivative along a curve is the Hessian on its velocity. -/
theorem critical_curve_second {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → ℝ} {x : ℝ → X} (hf : ContDiffAt ℝ ∞ f 0) (hg : fderiv ℝ f 0 = 0)
    (hx : ContDiffAt ℝ ∞ x 0) (he : x 0 = 0) :
    deriv (deriv (fun s ↦ f (x s))) 0 =
      fderiv ℝ (fderiv ℝ f) 0 (deriv x 0) (deriv x 0) := by
  have hfAt : ContDiffAt ℝ ∞ f (x 0) := by simpa only [he] using hf
  have chain : deriv (fun s ↦ f (x s)) =ᶠ[𝓝 0] fun s ↦ fderiv ℝ f (x s) (deriv x s) := by
    filter_upwards [((hx.of_le (m := 1) (by simp)).eventually (by simp)),
      hx.continuousAt.eventually ((hfAt.of_le (m := 1) (by simp)).eventually (by simp))]
      with s hxs hfs
    exact (hfs.differentiableAt_one.hasFDerivAt.comp_hasDerivAt s
      hxs.differentiableAt_one.hasDerivAt).deriv
  have ddf := (hfAt.fderiv_right (m := 1) (by simp)).differentiableAt_one.hasFDerivAt
  have dx := (hx.differentiableAt (by simp)).hasDerivAt
  have ddx := (hx.derivWithin (m := 1) (by simp)).differentiableAt_one.hasDerivAt
  rw [chain.deriv_eq]
  simpa [he, hg] using
    ((ddf.comp_hasDerivAt 0 dx).clm_apply ddx).deriv

end Hopf.Ambient.Deformation
