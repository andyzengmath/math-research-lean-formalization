import Hopf.Analysis

/-! # Local injectivity and neighborhood images of an angular parameter -/

namespace Hopf.Ambient.Deformation

open Filter Set
open scoped Topology ContDiff

/-- A smooth angular parameter with unit derivative at zero is injective on some interval
about zero, and the image of every neighborhood of zero contains a neighborhood of zero. -/
theorem angular_interval {f : ℝ → ℝ} (hs : ContDiffAt ℝ ∞ f 0)
    (he : f 0 = 0) (hd : deriv f 0 = 1) :
    ∃ d : ℝ, 0 < d ∧ Set.InjOn f (Set.Ioo (-d) d) ∧
      ∀ u ∈ 𝓝 (0 : ℝ), ∀ᶠ y in 𝓝 (0 : ℝ), ∃ s ∈ u, f s = y := by
  have pos : ∀ᶠ x in 𝓝 (0 : ℝ), 0 < deriv f x :=
    (hs.derivWithin (m := 1) (by simp)).continuousAt.tendsto.eventually_const_lt
      (by simpa only [hd] using (zero_lt_one : (0 : ℝ) < 1))
  obtain ⟨d, hd₀, hpos⟩ := Metric.nhds_basis_ball.eventually_iff.mp pos
  rw [Real.ball_eq_Ioo, zero_sub, zero_add] at hpos
  have hc : ContinuousOn f (Ioo (-d) d) := fun x hx ↦
    (differentiableAt_of_deriv_ne_zero (hpos hx).ne').continuousAt.continuousWithinAt
  have hm := strictMonoOn_of_deriv_pos (convex_Ioo (-d) d) hc
    (fun x hx ↦ hpos (interior_subset hx))
  refine ⟨d, hd₀, hm.injOn, ?_⟩
  intro u hu
  have near : u ∩ Ioo (-d) d ∈ 𝓝 (0 : ℝ) :=
    inter_mem hu (Ioo_mem_nhds (neg_lt_zero.mpr hd₀) hd₀)
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp near
  rw [Real.closedBall_eq_Icc, zero_sub, zero_add] at hsub
  have hends : -r ≤ r := (neg_lt_zero.mpr hr).le.trans hr.le
  have hzero : (0 : ℝ) ∈ Ioo (-d) d := ⟨neg_lt_zero.mpr hd₀, hd₀⟩
  have hleft := hm (hsub (left_mem_Icc.mpr hends)).2 hzero (neg_lt_zero.mpr hr)
  have hright := hm hzero (hsub (right_mem_Icc.mpr hends)).2 hr
  rw [he] at hleft hright
  filter_upwards [Icc_mem_nhds hleft hright] with y hy
  obtain ⟨s, hs', hsy⟩ :=
    intermediate_value_Icc hends (hc.mono fun x hx ↦ (hsub hx).2) hy
  exact ⟨s, (hsub hs').1, hsy⟩

end Hopf.Ambient.Deformation
