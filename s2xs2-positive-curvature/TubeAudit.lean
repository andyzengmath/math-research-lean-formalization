import Hopf

/-!
# The smooth minimizing section, its reduced value and the normal Hessian
-/

#print Hopf.Tube.Dual
#print Hopf.Tube.Form
#print Hopf.Tube.SmoothNear
#print Hopf.Tube.hess
#print Hopf.Tube.PosHess
#print Hopf.Tube.StrongBall
#print Hopf.Tube.RootIn
#print Hopf.Tube.gradient
#print Hopf.Tube.fiberHessian
#print Hopf.Tube.Family
#print Hopf.Tube.Section
#print Hopf.Tube.BundleChart
#print Hopf.Tube.BundleChart.value
#print Hopf.Tube.BundleChart.motion
#print Hopf.Tube.BundleChart.patch
#print Hopf.Tube.TubeData
#print Hopf.Tube.verticalD
#print Hopf.Tube.TubeData.Controlled
#print Hopf.Tube.Minimizer
#print Hopf.Tube.radialMean
#print Hopf.Tube.timeStep
#print Hopf.Tube.TimeExpansion
#print Hopf.Tube.Leading
#print Hopf.Tube.errorTerm
#print Hopf.Tube.BaseEstimate
#print Hopf.Tube.meanForm
#print Hopf.Tube.response
#print Hopf.Tube.coefficient
#print Hopf.Tube.Scalar
#print Hopf.Tube.TaylorData
#print Hopf.Tube.displacement
#print Hopf.Tube.fourth
#print Hopf.Tube.reduced
#print Hopf.Tube.BundleChart.scalar
#print Hopf.Tube.BundleChart.components
#print Hopf.Tube.BundleChart.minimum
#print Hopf.Tube.ChartBounds
#print Hopf.Tube.BundleChart.originalError
#print Hopf.Tube.tubeImage

#check Hopf.Tube.BundleChart.value_motion
#print axioms Hopf.Tube.BundleChart.value_motion
#check Hopf.Tube.TubeData.patch_center
#print axioms Hopf.Tube.TubeData.patch_center
#check Hopf.Tube.TubeData.smooth_near
#print axioms Hopf.Tube.TubeData.smooth_near
#check Hopf.Tube.TubeData.chart_min
#print axioms Hopf.Tube.TubeData.chart_min
#check Hopf.Tube.hess_isometry
#print axioms Hopf.Tube.hess_isometry
#check Hopf.Tube.strongBall_isometry
#print axioms Hopf.Tube.strongBall_isometry
#check Hopf.Tube.rootIn_isometry
#print axioms Hopf.Tube.rootIn_isometry
#check Hopf.Tube.posHess_isometry
#print axioms Hopf.Tube.posHess_isometry
#check Hopf.Tube.smooth_verticalD
#print axioms Hopf.Tube.smooth_verticalD
#check Hopf.Tube.verticalD_eq
#print axioms Hopf.Tube.verticalD_eq
#check Hopf.Tube.smooth_gradient
#print axioms Hopf.Tube.smooth_gradient
#check Hopf.Tube.smooth_fiberHessian
#print axioms Hopf.Tube.smooth_fiberHessian
#check Hopf.Tube.fiber_smooth
#print axioms Hopf.Tube.fiber_smooth
#check Hopf.Tube.positive_invertible
#print axioms Hopf.Tube.positive_invertible
#check Hopf.Tube.PosHess.invertible
#print axioms Hopf.Tube.PosHess.invertible
#check Hopf.Tube.StrongBall.positive
#print axioms Hopf.Tube.StrongBall.positive
#check Hopf.Tube.StrongBall.shrink
#print axioms Hopf.Tube.StrongBall.shrink
#check Hopf.Tube.prod_radius
#print axioms Hopf.Tube.prod_radius
#check Hopf.Tube.compact_radius
#print axioms Hopf.Tube.compact_radius
#check Hopf.Tube.outside
#print axioms Hopf.Tube.outside
#check Hopf.Tube.positive_neighborhood
#print axioms Hopf.Tube.positive_neighborhood
#check Hopf.Tube.stable_hessian
#print axioms Hopf.Tube.stable_hessian
#check Hopf.Tube.strong_near
#print axioms Hopf.Tube.strong_near
#check Hopf.Tube.BundleChart.strong
#print axioms Hopf.Tube.BundleChart.strong
#check Hopf.Tube.BundleChart.root
#print axioms Hopf.Tube.BundleChart.root
#check Hopf.Tube.TubeData.chart_pos
#print axioms Hopf.Tube.TubeData.chart_pos
#check Hopf.Tube.TubeData.Controlled.shrink
#print axioms Hopf.Tube.TubeData.Controlled.shrink
#check Hopf.Tube.TubeData.chart_control
#print axioms Hopf.Tube.TubeData.chart_control
#check Hopf.Tube.TubeData.uniform_control
#print axioms Hopf.Tube.TubeData.uniform_control
#check Hopf.Tube.quadratic_growth
#print axioms Hopf.Tube.quadratic_growth
#check Hopf.Tube.root_unique
#print axioms Hopf.Tube.root_unique
#check Hopf.Tube.implicit_root
#print axioms Hopf.Tube.implicit_root
#check Hopf.Tube.smooth_root
#print axioms Hopf.Tube.smooth_root
#check Hopf.Tube.TubeData.center_root
#print axioms Hopf.Tube.TubeData.center_root
#check Hopf.Tube.TubeData.chart_roots
#print axioms Hopf.Tube.TubeData.chart_roots
#check Hopf.Tube.TubeData.uniform_roots
#print axioms Hopf.Tube.TubeData.uniform_roots
#check Hopf.Tube.Minimizer.tube
#print axioms Hopf.Tube.Minimizer.tube
#check Hopf.Tube.Minimizer.unique
#print axioms Hopf.Tube.Minimizer.unique
#check Hopf.Tube.Minimizer.growth
#print axioms Hopf.Tube.Minimizer.growth
#check Hopf.Tube.TubeData.smooth_motion
#print axioms Hopf.Tube.TubeData.smooth_motion
#check Hopf.Tube.TubeData.minimizing_section
#print axioms Hopf.Tube.TubeData.minimizing_section
#check Hopf.Tube.eventually_contDiffAt_radial
#print axioms Hopf.Tube.eventually_contDiffAt_radial
#check Hopf.Tube.smooth_radialMean
#print axioms Hopf.Tube.smooth_radialMean
#check Hopf.Tube.radialMean_zero
#print axioms Hopf.Tube.radialMean_zero
#check Hopf.Tube.radialMean_id_zero
#print axioms Hopf.Tube.radialMean_id_zero
#check Hopf.Tube.smooth_timeStep
#print axioms Hopf.Tube.smooth_timeStep
#check Hopf.Tube.timeStep_zero
#print axioms Hopf.Tube.timeStep_zero
#check Hopf.Tube.timeStep_eq
#print axioms Hopf.Tube.timeStep_eq
#check Hopf.Tube.factor_time
#print axioms Hopf.Tube.factor_time
#check Hopf.Tube.time_coefficients
#print axioms Hopf.Tube.time_coefficients
#check Hopf.Tube.contDiffAt_iteratedFDeriv_slice
#print axioms Hopf.Tube.contDiffAt_iteratedFDeriv_slice
#check Hopf.Tube.exists_uniform_iteratedFDeriv_bound
#print axioms Hopf.Tube.exists_uniform_iteratedFDeriv_bound
#check Hopf.Tube.exists_uniform_norm_bound
#print axioms Hopf.Tube.exists_uniform_norm_bound
#check Hopf.Tube.exists_bound_sum_base_derivatives
#print axioms Hopf.Tube.exists_bound_sum_base_derivatives
#check Hopf.Tube.fixed_base_bounds
#print axioms Hopf.Tube.fixed_base_bounds
#check Hopf.Tube.Leading.smooth
#print axioms Hopf.Tube.Leading.smooth
#check Hopf.Tube.Leading.remainder
#print axioms Hopf.Tube.Leading.remainder
#check Hopf.Tube.leading_bounds
#print axioms Hopf.Tube.leading_bounds
#check Hopf.Tube.jets_near
#print axioms Hopf.Tube.jets_near
#check Hopf.Tube.second_factor
#print axioms Hopf.Tube.second_factor
#check Hopf.Tube.fourth_factor
#print axioms Hopf.Tube.fourth_factor
#check Hopf.Tube.fiber_factor
#print axioms Hopf.Tube.fiber_factor
#check Hopf.Tube.center_factor
#print axioms Hopf.Tube.center_factor
#check Hopf.Tube.gradient_leading
#print axioms Hopf.Tube.gradient_leading
#check Hopf.Tube.gradient_moment
#print axioms Hopf.Tube.gradient_moment
#check Hopf.Tube.stationary_moment
#print axioms Hopf.Tube.stationary_moment
#check Hopf.Tube.meanForm_smooth
#print axioms Hopf.Tube.meanForm_smooth
#check Hopf.Tube.meanForm_center
#print axioms Hopf.Tube.meanForm_center
#check Hopf.Tube.meanForm_half
#print axioms Hopf.Tube.meanForm_half
#check Hopf.Tube.stationary_identities
#print axioms Hopf.Tube.stationary_identities
#check Hopf.Tube.response_isometry
#print axioms Hopf.Tube.response_isometry
#check Hopf.Tube.coefficient_hessian
#print axioms Hopf.Tube.coefficient_hessian
#check Hopf.Tube.coefficient_isometry
#print axioms Hopf.Tube.coefficient_isometry
#check Hopf.Tube.motion_leading
#print axioms Hopf.Tube.motion_leading
#check Hopf.Tube.reduced_leading
#print axioms Hopf.Tube.reduced_leading
#check Hopf.Tube.local_reduction
#print axioms Hopf.Tube.local_reduction
#check Hopf.Tube.TaylorData.chart_expansion
#print axioms Hopf.Tube.TaylorData.chart_expansion
#check Hopf.Tube.Minimizer.chart_root
#print axioms Hopf.Tube.Minimizer.chart_root
#check Hopf.Tube.Minimizer.smooth_minimum
#print axioms Hopf.Tube.Minimizer.smooth_minimum
#check Hopf.Tube.Minimizer.initial_smooth
#print axioms Hopf.Tube.Minimizer.initial_smooth
#check Hopf.Tube.Minimizer.component_response
#print axioms Hopf.Tube.Minimizer.component_response
#check Hopf.Tube.Minimizer.component_coefficient
#print axioms Hopf.Tube.Minimizer.component_coefficient
#check Hopf.Tube.Minimizer.chart_factors
#print axioms Hopf.Tube.Minimizer.chart_factors
#check Hopf.Tube.global_bound
#print axioms Hopf.Tube.global_bound
#check Hopf.Tube.BaseEstimate.norm_bound
#print axioms Hopf.Tube.BaseEstimate.norm_bound
#check Hopf.Tube.Minimizer.chart_bounds
#print axioms Hopf.Tube.Minimizer.chart_bounds
#check Hopf.Tube.Minimizer.norm_bound
#print axioms Hopf.Tube.Minimizer.norm_bound
#check Hopf.Tube.Minimizer.displacement_bound
#print axioms Hopf.Tube.Minimizer.displacement_bound
#check Hopf.Tube.Minimizer.reduced_bound
#print axioms Hopf.Tube.Minimizer.reduced_bound
#check Hopf.Tube.time_coefficients_smooth
#print axioms Hopf.Tube.time_coefficients_smooth
#check Hopf.Tube.taylor_remainder_factor
#print axioms Hopf.Tube.taylor_remainder_factor
#check Hopf.Tube.taylor_base_bounds
#print axioms Hopf.Tube.taylor_base_bounds
#check Hopf.Tube.Minimizer.original_bounds
#print axioms Hopf.Tube.Minimizer.original_bounds
#check Hopf.Tube.complement_normal_equation
#print axioms Hopf.Tube.complement_normal_equation
#check Hopf.Tube.complement_inverse_pairing_eq
#print axioms Hopf.Tube.complement_inverse_pairing_eq
#check Hopf.Tube.complement_quartic_coefficient_eq
#print axioms Hopf.Tube.complement_quartic_coefficient_eq
#check Hopf.Tube.complement_invertible_of_pos
#print axioms Hopf.Tube.complement_invertible_of_pos
#check Hopf.Tube.hess_comp_of_critical
#print axioms Hopf.Tube.hess_comp_of_critical
#check Hopf.Tube.fderiv_comp_at_zero
#print axioms Hopf.Tube.fderiv_comp_at_zero
#check Hopf.Tube.tangent_annihilation_of_curves
#print axioms Hopf.Tube.tangent_annihilation_of_curves
#check Hopf.Tube.vertical_quartic_coefficient_eq
#print axioms Hopf.Tube.vertical_quartic_coefficient_eq
#check Hopf.Tube.complement_independence
#print axioms Hopf.Tube.complement_independence
#check Hopf.Tube.exterior_lower_bound
#print axioms Hopf.Tube.exterior_lower_bound
#check Hopf.Tube.minimizing_on_ambient
#print axioms Hopf.Tube.minimizing_on_ambient
#check Hopf.Tube.minimizing_on_ambient_cases
#print axioms Hopf.Tube.minimizing_on_ambient_cases
#check Hopf.Tube.Minimizer.zero_of_critical
#print axioms Hopf.Tube.Minimizer.zero_of_critical
#check Hopf.Tube.Minimizer.uniform_bounds
#print axioms Hopf.Tube.Minimizer.uniform_bounds
#check Hopf.Tube.lemma22
#print axioms Hopf.Tube.lemma22

/-! The same section works in the closed inner region of the Taylor estimates.
The new time interval fits inside the original one for every derivative order. -/

namespace Hopf.Tube

example {Z B V : Type} [TopologicalSpace Z] [CompactSpace Z]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {E : Z → Type} [∀ z, NormedAddCommGroup (E z)] [∀ z, NormedSpace ℝ (E z)]
    {F : Family E} {A : TubeData B V E F} {s : Section E} {r d : ℝ}
    (h : Minimizer A r d s) : ∃ δ : ℝ, δ ≤ d / 2 ∧ Minimizer A (r / 2) δ s := by
  have hr := h.time.trans_le h.size
  have hr' := (half_lt_self hr).le
  obtain ⟨b, hb, he⟩ := A.uniform_roots (half_pos hr)
  have hd := (half_lt_self h.time).le
  refine ⟨min (d / 2) b, min_le_left _ _, lt_min (half_pos h.time) hb,
    (min_le_left _ _).trans (div_le_div_of_nonneg_right h.size (by norm_num)),
    fun z ↦ (h.control z).shrink hr', ?_, h.center, ?_⟩
  · intro z t ht
    obtain ⟨ht₁, ht₂⟩ := lt_min_iff.mp ht
    obtain ⟨w, hw⟩ := he z t ht₂
    have eq := h.unique z (ht₁.trans_le hd) (w := w) ⟨hw.1.trans_le hr', hw.2⟩
    exact eq ▸ hw
  · intro c hc x hx t ht
    exact h.smooth c hc x hx t ((lt_min_iff.mp ht).1.trans_le hd)

end Hopf.Tube

/-! Regression checks for the zero-dimensional normal model. -/

noncomputable section

namespace Hopf.Tube

private abbrev ZeroModel := Fin 0 → ℝ

example {Z B : Type} [TopologicalSpace Z] [CompactSpace Z]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    {E : Z → Type} [∀ z, NormedAddCommGroup (E z)] [∀ z, NormedSpace ℝ (E z)]
    {F : Family E} (A : TubeData B ZeroModel E F) :
    ∃ r d : ℝ, 0 < r ∧ 0 < d ∧ Minimizer A r d (fun _ _ ↦ 0) ∧
      ∀ z t, |t| < d → ∀ w : E z, F z t 0 + r * ‖w‖ ^ 2 ≤ F z t w := by
  obtain ⟨r, d, s, h⟩ := A.minimizing_section
  have fiber_zero (z : Z) (w : E z) : w = 0 := by
    obtain ⟨c, _, _⟩ := A.cover z
    exact (c.frame z).symm.injective (Subsingleton.elim _ _)
  have hs : s = (fun _ _ ↦ 0) := by
    funext z t
    exact fiber_zero z (s z t)
  rw [hs] at h
  have hr := h.time.trans_le h.size
  refine ⟨r, d, hr, h.time, h, ?_⟩
  intro z t ht w
  have hw : ‖w‖ < r := by rwa [fiber_zero z w, norm_zero]
  simpa using h.growth z ht hw

example :
    ∃ (A : TubeData ZeroModel ZeroModel (fun _ : ZeroModel ↦ ZeroModel) (fun _ _ _ ↦ 0))
      (r d : ℝ), Minimizer A r d (fun _ _ ↦ 0) := by
  let c : BundleChart ZeroModel ZeroModel (fun _ : ZeroModel ↦ ZeroModel) :=
    ⟨.refl _, fun _ ↦ .refl ℝ _⟩
  let A : TubeData ZeroModel ZeroModel (fun _ : ZeroModel ↦ ZeroModel) (fun _ _ _ ↦ 0) := {
    charts := {c}
    cover := fun z ↦ ⟨c, Set.mem_singleton c, Set.mem_univ z⟩
    domain := fun _ ↦ Set.univ
    center := fun _ ↦ Set.mem_univ _
    isOpen := by
      intro c' hc
      obtain rfl := Set.mem_singleton_iff.mp hc
      simp [BundleChart.patch, c]
    smooth := fun _ _ _ _ ↦ contDiffAt_const
    zero := fun _ ↦ rfl
    nonneg := fun _ _ _ ↦ le_rfl
    positive := fun _ v hv ↦ (hv (Subsingleton.elim v 0)).elim
  }
  obtain ⟨r, d, s, h⟩ := A.minimizing_section
  exact ⟨A, r, d, (Subsingleton.elim s (fun _ _ ↦ 0)) ▸ h⟩

end Hopf.Tube
