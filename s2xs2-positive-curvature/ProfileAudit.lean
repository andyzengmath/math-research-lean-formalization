import Hopf

/-!
# The curvature profile, normal charts and the lower bound in Theorem II
-/

#print Hopf.Ambient.Reduction.orbitC
#print Hopf.Ambient.Reduction.orbitS
#print Hopf.Ambient.Reduction.orbitA1
#print Hopf.Ambient.Reduction.orbitA2
#print Hopf.Ambient.Reduction.orbitLen1
#print Hopf.Ambient.Reduction.orbitLen2
#print Hopf.Ambient.Reduction.orbitChi
#print Hopf.Ambient.Reduction.ShapeCalculation.n
#print Hopf.Ambient.Reduction.ShapeCalculation.l
#print Hopf.Ambient.Reduction.ShapeCalculation.k₀
#print Hopf.Ambient.Reduction.QuarticChoice.Coefficients
#print Hopf.Ambient.Reduction.QuarticChoice.quartic
#print Hopf.Ambient.Reduction.QuarticChoice.coefficientChange
#print Hopf.Ambient.Reduction.QuarticChoice.fixedPlane
#print Hopf.Ambient.Reduction.polar
#print Hopf.Ambient.Reduction.velocityValue
#print Hopf.Ambient.Reduction.normalProfile
#print Hopf.Ambient.Reduction.origin
#print Hopf.Ambient.Reduction.center
#print Hopf.Ambient.Reduction.planeJet
#print Hopf.Ambient.Reduction.rightLift
#print Hopf.Ambient.Reduction.screenRate
#print Hopf.Ambient.Reduction.normalLift
#print Hopf.Ambient.Reduction.slopeTerm
#print Hopf.Ambient.Reduction.Transverse
#print Hopf.Ambient.Reduction.Vertical
#print Hopf.Ambient.Reduction.atZero
#print Hopf.Ambient.Reduction.atSecond
#print Hopf.Ambient.Reduction.transverseValue
#print Hopf.Ambient.Reduction.smoothValue
#print Hopf.Ambient.Reduction.secondValue
#print Hopf.Ambient.Reduction.thirdValue
#print Hopf.Ambient.Reduction.fourthValue
#print Hopf.Ambient.Reduction.shifted
#print Hopf.Ambient.Reduction.twice
#print Hopf.Ambient.Reduction.pulled
#print Hopf.Ambient.Reduction.pullScalar
#print Hopf.Ambient.Reduction.Presentation
#print Hopf.Ambient.Reduction.incidence
#print Hopf.Ambient.Reduction.Axes
#print Hopf.Ambient.Reduction.AxisChart
#print Hopf.Ambient.Reduction.AxisBundle
#print Hopf.Ambient.Reduction.axisFrame
#print Hopf.Ambient.Reduction.axisCharts
#print Hopf.Ambient.Reduction.Lifts
#print Hopf.Ambient.Reduction.NormalDirections
#print Hopf.Ambient.Reduction.normalMap
#print Hopf.Ambient.Reduction.family
#print Hopf.Ambient.Reduction.window
#print Hopf.Ambient.Reduction.Window
#print Hopf.Ambient.Reduction.data
#print Hopf.Ambient.Reduction.flipAxis
#print Hopf.Ambient.Reduction.flipFrame
#print Hopf.Ambient.Reduction.flipFour
#print Hopf.Ambient.Reduction.reverseAxis
#print Hopf.Ambient.Reduction.directions
#print Hopf.Ambient.Reduction.anchorPlane
#print Hopf.Ambient.Reduction.Points
#print Hopf.Ambient.Reduction.displaced
#print Hopf.Ambient.Reduction.normalFrame
#print Hopf.Ambient.Reduction.project
#print Hopf.Ambient.Reduction.reversal
#print Hopf.Ambient.Reduction.Parameters
#print Hopf.Ambient.Reduction.locate
#print Hopf.Ambient.Reduction.localColumns
#print Hopf.Ambient.Reduction.baseLine
#print Hopf.Ambient.Reduction.Recovered
#print Hopf.Ambient.Reduction.ChartAt
#print Hopf.Ambient.Reduction.domainTube
#print Hopf.Ambient.Reduction.Motion
#print Hopf.Ambient.Reduction.error
#print Hopf.Ambient.Reduction.NormalDisk
#print Hopf.Ambient.Reduction.curvature
#print Hopf.Ambient.Reduction.movingPlane
#print Hopf.Ambient.Reduction.FlatLocus
#print Hopf.Ambient.Reduction.orient
#print Hopf.Ambient.Reduction.onFlat
#print Hopf.Ambient.Reduction.coefficientOn
#print Hopf.Ambient.Reduction.minimizingPlane
#print Hopf.Ambient.Reduction.remainderOn
#print Hopf.Ambient.Reduction.Bounds
#print Hopf.Ambient.Reduction.Bernstein.positiveRow
#print Hopf.Ambient.Reduction.Bernstein.negativeRow
#print Hopf.Ambient.Reduction.Bernstein.powerCoefficients
#print Hopf.Ambient.Reduction.Bernstein.convertedCoefficient
#print Hopf.Ambient.Reduction.Bernstein.weight
#print Hopf.Ambient.Reduction.Bernstein.combination
#print Hopf.Ambient.Reduction.ProfileLaw
#print Hopf.Ambient.Reduction.recenter
#print Hopf.Ambient.Reduction.centeredMap
#print Hopf.Ambient.Reduction.sixSquares

#check Hopf.Ambient.Reduction.orbit_angle
#print axioms Hopf.Ambient.Reduction.orbit_angle
#check Hopf.Ambient.Reduction.orbit_chi_formula
#print axioms Hopf.Ambient.Reduction.orbit_chi_formula
#check Hopf.Ambient.Reduction.orbit_normal_entries
#print axioms Hopf.Ambient.Reduction.orbit_normal_entries
#check Hopf.Ambient.Reduction.orbit_q11
#print axioms Hopf.Ambient.Reduction.orbit_q11
#check Hopf.Ambient.Reduction.orbit_q12
#print axioms Hopf.Ambient.Reduction.orbit_q12
#check Hopf.Ambient.Reduction.orbit_q12_summands
#print axioms Hopf.Ambient.Reduction.orbit_q12_summands
#check Hopf.Ambient.Reduction.orbit_q22
#print axioms Hopf.Ambient.Reduction.orbit_q22
#check Hopf.Ambient.Reduction.ShapeCalculation.shape_rows
#print axioms Hopf.Ambient.Reduction.ShapeCalculation.shape_rows
#check Hopf.Ambient.Reduction.ShapeCalculation.codazzi_coefficients
#print axioms Hopf.Ambient.Reduction.ShapeCalculation.codazzi_coefficients
#check Hopf.Ambient.Reduction.ShapeCalculation.second_cos_comp
#print axioms Hopf.Ambient.Reduction.ShapeCalculation.second_cos_comp
#check Hopf.Ambient.Reduction.ShapeCalculation.psi_second
#print axioms Hopf.Ambient.Reduction.ShapeCalculation.psi_second
#check Hopf.Ambient.Reduction.ShapeCalculation.fixed_plane_coefficient
#print axioms Hopf.Ambient.Reduction.ShapeCalculation.fixed_plane_coefficient
#check Hopf.Ambient.Reduction.QuarticChoice.coefficientChange_high
#print axioms Hopf.Ambient.Reduction.QuarticChoice.coefficientChange_high
#check Hopf.Ambient.Reduction.QuarticChoice.eval_coefficientChange
#print axioms Hopf.Ambient.Reduction.QuarticChoice.eval_coefficientChange
#check Hopf.Ambient.Reduction.QuarticChoice.fixedPlane_perturbation
#print axioms Hopf.Ambient.Reduction.QuarticChoice.fixedPlane_perturbation
#check Hopf.Ambient.Reduction.QuarticChoice.schur_perturbation
#print axioms Hopf.Ambient.Reduction.QuarticChoice.schur_perturbation
#check Hopf.Ambient.Reduction.line_lower
#print axioms Hopf.Ambient.Reduction.line_lower
#check Hopf.Ambient.Reduction.line_kernel
#print axioms Hopf.Ambient.Reduction.line_kernel
#check Hopf.Ambient.Reduction.polar_pole
#print axioms Hopf.Ambient.Reduction.polar_pole
#check Hopf.Ambient.Reduction.polar_laws
#print axioms Hopf.Ambient.Reduction.polar_laws
#check Hopf.Ambient.Reduction.polar_injective
#print axioms Hopf.Ambient.Reduction.polar_injective
#check Hopf.Ambient.Reduction.adapted_chart
#print axioms Hopf.Ambient.Reduction.adapted_chart
#check Hopf.Ambient.Reduction.velocity_square
#print axioms Hopf.Ambient.Reduction.velocity_square
#check Hopf.Ambient.Reduction.velocity_minimum
#print axioms Hopf.Ambient.Reduction.velocity_minimum
#check Hopf.Ambient.Reduction.center_columns
#print axioms Hopf.Ambient.Reduction.center_columns
#check Hopf.Ambient.Reduction.origin_smooth
#print axioms Hopf.Ambient.Reduction.origin_smooth
#check Hopf.Ambient.Reduction.center_aligned
#print axioms Hopf.Ambient.Reduction.center_aligned
#check Hopf.Ambient.Reduction.center_flat
#print axioms Hopf.Ambient.Reduction.center_flat
#check Hopf.Ambient.Reduction.origin_usable
#print axioms Hopf.Ambient.Reduction.origin_usable
#check Hopf.Ambient.Reduction.phase_eq
#print axioms Hopf.Ambient.Reduction.phase_eq
#check Hopf.Ambient.Reduction.cosine_le
#print axioms Hopf.Ambient.Reduction.cosine_le
#check Hopf.Ambient.Reduction.profile_lower
#print axioms Hopf.Ambient.Reduction.profile_lower
#check Hopf.Ambient.Reduction.profile_smooth
#print axioms Hopf.Ambient.Reduction.profile_smooth
#check Hopf.Ambient.Reduction.rightLift_apply
#print axioms Hopf.Ambient.Reduction.rightLift_apply
#check Hopf.Ambient.Reduction.rightLift_smooth
#print axioms Hopf.Ambient.Reduction.rightLift_smooth
#check Hopf.Ambient.Reduction.screen_surjective
#print axioms Hopf.Ambient.Reduction.screen_surjective
#check Hopf.Ambient.Reduction.screen_kernel
#print axioms Hopf.Ambient.Reduction.screen_kernel
#check Hopf.Ambient.Reduction.screen_smooth
#print axioms Hopf.Ambient.Reduction.screen_smooth
#check Hopf.Ambient.Reduction.normalLift_smooth
#print axioms Hopf.Ambient.Reduction.normalLift_smooth
#check Hopf.Ambient.Reduction.screen_lift
#print axioms Hopf.Ambient.Reduction.screen_lift
#check Hopf.Ambient.Reduction.screen_fst
#print axioms Hopf.Ambient.Reduction.screen_fst
#check Hopf.Ambient.Reduction.normalLift_mem
#print axioms Hopf.Ambient.Reduction.normalLift_mem
#check Hopf.Ambient.Reduction.lift_transverse
#print axioms Hopf.Ambient.Reduction.lift_transverse
#check Hopf.Ambient.Reduction.lift_covers
#print axioms Hopf.Ambient.Reduction.lift_covers
#check Hopf.Ambient.Reduction.hessian_curve
#print axioms Hopf.Ambient.Reduction.hessian_curve
#check Hopf.Ambient.Reduction.response_curve
#print axioms Hopf.Ambient.Reduction.response_curve
#check Hopf.Ambient.Reduction.hessian_pos
#print axioms Hopf.Ambient.Reduction.hessian_pos
#check Hopf.Ambient.Reduction.vanish_tangent
#print axioms Hopf.Ambient.Reduction.vanish_tangent
#check Hopf.Ambient.Reduction.slope_split
#print axioms Hopf.Ambient.Reduction.slope_split
#check Hopf.Ambient.Reduction.slope_minimum
#print axioms Hopf.Ambient.Reduction.slope_minimum
#check Hopf.Ambient.Reduction.endpoint_values
#print axioms Hopf.Ambient.Reduction.endpoint_values
#check Hopf.Ambient.Reduction.hessian_symmetric
#print axioms Hopf.Ambient.Reduction.hessian_symmetric
#check Hopf.Ambient.Reduction.jet_eq
#print axioms Hopf.Ambient.Reduction.jet_eq
#check Hopf.Ambient.Reduction.slope_tangent
#print axioms Hopf.Ambient.Reduction.slope_tangent
#check Hopf.Ambient.Reduction.slope_jet
#print axioms Hopf.Ambient.Reduction.slope_jet
#check Hopf.Ambient.Reduction.jet_minimum_interior
#print axioms Hopf.Ambient.Reduction.jet_minimum_interior
#check Hopf.Ambient.Reduction.normal_transverse
#print axioms Hopf.Ambient.Reduction.normal_transverse
#check Hopf.Ambient.Reduction.transverse_of_rank
#print axioms Hopf.Ambient.Reduction.transverse_of_rank
#check Hopf.Ambient.Reduction.Transverse.positive
#print axioms Hopf.Ambient.Reduction.Transverse.positive
#check Hopf.Ambient.Reduction.Transverse.values
#print axioms Hopf.Ambient.Reduction.Transverse.values
#check Hopf.Ambient.Reduction.normal_vertical
#print axioms Hopf.Ambient.Reduction.normal_vertical
#check Hopf.Ambient.Reduction.zero_smooth
#print axioms Hopf.Ambient.Reduction.zero_smooth
#check Hopf.Ambient.Reduction.zero_critical
#print axioms Hopf.Ambient.Reduction.zero_critical
#check Hopf.Ambient.Reduction.second_smooth
#print axioms Hopf.Ambient.Reduction.second_smooth
#check Hopf.Ambient.Reduction.Vertical.hessian
#print axioms Hopf.Ambient.Reduction.Vertical.hessian
#check Hopf.Ambient.Reduction.Vertical.positive
#print axioms Hopf.Ambient.Reduction.Vertical.positive
#check Hopf.Ambient.Reduction.Vertical.jet
#print axioms Hopf.Ambient.Reduction.Vertical.jet
#check Hopf.Ambient.Reduction.Vertical.minimum
#print axioms Hopf.Ambient.Reduction.Vertical.minimum
#check Hopf.Ambient.Reduction.value_smooth
#print axioms Hopf.Ambient.Reduction.value_smooth
#check Hopf.Ambient.Reduction.smoothValue_interior
#print axioms Hopf.Ambient.Reduction.smoothValue_interior
#check Hopf.Ambient.Reduction.smoothValue_eq
#print axioms Hopf.Ambient.Reduction.smoothValue_eq
#check Hopf.Ambient.Reduction.jet_minimum
#print axioms Hopf.Ambient.Reduction.jet_minimum
#check Hopf.Ambient.Reduction.Vertical.coefficient
#print axioms Hopf.Ambient.Reduction.Vertical.coefficient
#check Hopf.Ambient.Reduction.time_expansion
#print axioms Hopf.Ambient.Reduction.time_expansion
#check Hopf.Ambient.Reduction.fixed_values
#print axioms Hopf.Ambient.Reduction.fixed_values
#check Hopf.Ambient.Reduction.twice_plane
#print axioms Hopf.Ambient.Reduction.twice_plane
#check Hopf.Ambient.Reduction.shifted_zero
#print axioms Hopf.Ambient.Reduction.shifted_zero
#check Hopf.Ambient.Reduction.actual_frame
#print axioms Hopf.Ambient.Reduction.actual_frame
#check Hopf.Ambient.Reduction.Vertical.at_center
#print axioms Hopf.Ambient.Reduction.Vertical.at_center
#check Hopf.Ambient.Reduction.Vertical.vanishing
#print axioms Hopf.Ambient.Reduction.Vertical.vanishing
#check Hopf.Ambient.Reduction.initial_function
#print axioms Hopf.Ambient.Reduction.initial_function
#check Hopf.Ambient.Reduction.second_function
#print axioms Hopf.Ambient.Reduction.second_function
#check Hopf.Ambient.Reduction.Vertical.fourth
#print axioms Hopf.Ambient.Reduction.Vertical.fourth
#check Hopf.Ambient.Reduction.Vertical.valid
#print axioms Hopf.Ambient.Reduction.Vertical.valid
#check Hopf.Ambient.Reduction.Presentation.taylor
#print axioms Hopf.Ambient.Reduction.Presentation.taylor
#check Hopf.Ambient.Reduction.Presentation.profile
#print axioms Hopf.Ambient.Reduction.Presentation.profile
#check Hopf.Ambient.Reduction.Presentation.expansion
#print axioms Hopf.Ambient.Reduction.Presentation.expansion
#check Hopf.Ambient.Reduction.incidence_zero
#print axioms Hopf.Ambient.Reduction.incidence_zero
#check Hopf.Ambient.Reduction.incidence_smooth
#print axioms Hopf.Ambient.Reduction.incidence_smooth
#check Hopf.Ambient.Reduction.incidence_derivative
#print axioms Hopf.Ambient.Reduction.incidence_derivative
#check Hopf.Ambient.Reduction.incidence_submersion
#print axioms Hopf.Ambient.Reduction.incidence_submersion
#check Hopf.Ambient.Reduction.level_chart
#print axioms Hopf.Ambient.Reduction.level_chart
#check Hopf.Ambient.Reduction.axes_compact
#print axioms Hopf.Ambient.Reduction.axes_compact
#check Hopf.Ambient.Reduction.axis_chart
#print axioms Hopf.Ambient.Reduction.axis_chart
#check Hopf.Ambient.Reduction.axis_cover
#print axioms Hopf.Ambient.Reduction.axis_cover
#check Hopf.Ambient.Reduction.NormalDirections.vertical
#print axioms Hopf.Ambient.Reduction.NormalDirections.vertical
#check Hopf.Ambient.Reduction.NormalDirections.radius
#print axioms Hopf.Ambient.Reduction.NormalDirections.radius
#check Hopf.Ambient.Reduction.NormalDirections.shift_smooth
#print axioms Hopf.Ambient.Reduction.NormalDirections.shift_smooth
#check Hopf.Ambient.Reduction.NormalDirections.twice_smooth
#print axioms Hopf.Ambient.Reduction.NormalDirections.twice_smooth
#check Hopf.Ambient.Reduction.open_patch
#print axioms Hopf.Ambient.Reduction.open_patch
#check Hopf.Ambient.Reduction.NormalDirections.chart
#print axioms Hopf.Ambient.Reduction.NormalDirections.chart
#check Hopf.Ambient.Reduction.presentation
#print axioms Hopf.Ambient.Reduction.presentation
#check Hopf.Ambient.Reduction.flipFrame_apply
#print axioms Hopf.Ambient.Reduction.flipFrame_apply
#check Hopf.Ambient.Reduction.flipFour_apply
#print axioms Hopf.Ambient.Reduction.flipFour_apply
#check Hopf.Ambient.Reduction.flip_mem
#print axioms Hopf.Ambient.Reduction.flip_mem
#check Hopf.Ambient.Reduction.origin_flip
#print axioms Hopf.Ambient.Reduction.origin_flip
#check Hopf.Ambient.Reduction.screen_flip
#print axioms Hopf.Ambient.Reduction.screen_flip
#check Hopf.Ambient.Reduction.flipAxis_twice
#print axioms Hopf.Ambient.Reduction.flipAxis_twice
#check Hopf.Ambient.Reduction.flipFrame_twice
#print axioms Hopf.Ambient.Reduction.flipFrame_twice
#check Hopf.Ambient.Reduction.flipFour_twice
#print axioms Hopf.Ambient.Reduction.flipFour_twice
#check Hopf.Ambient.Reduction.flipFour_norm
#print axioms Hopf.Ambient.Reduction.flipFour_norm
#check Hopf.Ambient.Reduction.flipAxis_smooth
#print axioms Hopf.Ambient.Reduction.flipAxis_smooth
#check Hopf.Ambient.Reduction.reverse_continuous
#print axioms Hopf.Ambient.Reduction.reverse_continuous
#check Hopf.Ambient.Reduction.reverse_twice
#print axioms Hopf.Ambient.Reduction.reverse_twice
#check Hopf.Ambient.Reduction.profile_flip
#print axioms Hopf.Ambient.Reduction.profile_flip
#check Hopf.Ambient.Reduction.directions_apply
#print axioms Hopf.Ambient.Reduction.directions_apply
#check Hopf.Ambient.Reduction.directions_flip
#print axioms Hopf.Ambient.Reduction.directions_flip
#check Hopf.Ambient.Reduction.directions_screen
#print axioms Hopf.Ambient.Reduction.directions_screen
#check Hopf.Ambient.Reduction.directions_normal
#print axioms Hopf.Ambient.Reduction.directions_normal
#check Hopf.Ambient.Reduction.anchorPlane_iff
#print axioms Hopf.Ambient.Reduction.anchorPlane_iff
#check Hopf.Ambient.Reduction.anchorPlane_eq
#print axioms Hopf.Ambient.Reduction.anchorPlane_eq
#check Hopf.Ambient.Reduction.anchorPlane_continuous
#print axioms Hopf.Ambient.Reduction.anchorPlane_continuous
#check Hopf.Ambient.Reduction.frame_eq
#print axioms Hopf.Ambient.Reduction.frame_eq
#check Hopf.Ambient.Reduction.frame_at_zero
#print axioms Hopf.Ambient.Reduction.frame_at_zero
#check Hopf.Ambient.Reduction.project_zero
#print axioms Hopf.Ambient.Reduction.project_zero
#check Hopf.Ambient.Reduction.project_curvature
#print axioms Hopf.Ambient.Reduction.project_curvature
#check Hopf.Ambient.Reduction.reversal_continuous
#print axioms Hopf.Ambient.Reduction.reversal_continuous
#check Hopf.Ambient.Reduction.shift_flip
#print axioms Hopf.Ambient.Reduction.shift_flip
#check Hopf.Ambient.Reduction.displaced_flip
#print axioms Hopf.Ambient.Reduction.displaced_flip
#check Hopf.Ambient.Reduction.frame_flip
#print axioms Hopf.Ambient.Reduction.frame_flip
#check Hopf.Ambient.Reduction.project_flip
#print axioms Hopf.Ambient.Reduction.project_flip
#check Hopf.Ambient.Reduction.displaced_continuous
#print axioms Hopf.Ambient.Reduction.displaced_continuous
#check Hopf.Ambient.Reduction.project_continuous
#print axioms Hopf.Ambient.Reduction.project_continuous
#check Hopf.Ambient.Reduction.local_zero
#print axioms Hopf.Ambient.Reduction.local_zero
#check Hopf.Ambient.Reduction.local_smooth
#print axioms Hopf.Ambient.Reduction.local_smooth
#check Hopf.Ambient.Reduction.local_continuous
#print axioms Hopf.Ambient.Reduction.local_continuous
#check Hopf.Ambient.Reduction.local_coordinates
#print axioms Hopf.Ambient.Reduction.local_coordinates
#check Hopf.Ambient.Reduction.baseLine_zero
#print axioms Hopf.Ambient.Reduction.baseLine_zero
#check Hopf.Ambient.Reduction.baseLine_anchors
#print axioms Hopf.Ambient.Reduction.baseLine_anchors
#check Hopf.Ambient.Reduction.baseLine_smooth
#print axioms Hopf.Ambient.Reduction.baseLine_smooth
#check Hopf.Ambient.Reduction.baseLine_injective
#print axioms Hopf.Ambient.Reduction.baseLine_injective
#check Hopf.Ambient.Reduction.local_derivative
#print axioms Hopf.Ambient.Reduction.local_derivative
#check Hopf.Ambient.Reduction.anchor_immersion
#print axioms Hopf.Ambient.Reduction.anchor_immersion
#check Hopf.Ambient.Reduction.anchor_velocity
#print axioms Hopf.Ambient.Reduction.anchor_velocity
#check Hopf.Ambient.Reduction.normalize_fderiv_apply
#print axioms Hopf.Ambient.Reduction.normalize_fderiv_apply
#check Hopf.Ambient.Reduction.normalize_kernel
#print axioms Hopf.Ambient.Reduction.normalize_kernel
#check Hopf.Ambient.Reduction.plane_local
#print axioms Hopf.Ambient.Reduction.plane_local
#check Hopf.Ambient.Reduction.chart_transfer
#print axioms Hopf.Ambient.Reduction.chart_transfer
#check Hopf.Ambient.Reduction.local_kernel
#print axioms Hopf.Ambient.Reduction.local_kernel
#check Hopf.Ambient.Reduction.local_regular
#print axioms Hopf.Ambient.Reduction.local_regular
#check Hopf.Ambient.Reduction.project_local
#print axioms Hopf.Ambient.Reduction.project_local
#check Hopf.Ambient.Reduction.normalized_smooth
#print axioms Hopf.Ambient.Reduction.normalized_smooth
#check Hopf.Ambient.Reduction.recovered_near
#print axioms Hopf.Ambient.Reduction.recovered_near
#check Hopf.Ambient.Reduction.chart_near
#print axioms Hopf.Ambient.Reduction.chart_near
#check Hopf.Ambient.Reduction.chart_radius
#print axioms Hopf.Ambient.Reduction.chart_radius
#check Hopf.Ambient.Reduction.smooth_recovery
#print axioms Hopf.Ambient.Reduction.smooth_recovery
#check Hopf.Ambient.Reduction.compact_tube
#print axioms Hopf.Ambient.Reduction.compact_tube
#check Hopf.Ambient.Reduction.tube_eq
#print axioms Hopf.Ambient.Reduction.tube_eq
#check Hopf.Ambient.Reduction.flat_inside
#print axioms Hopf.Ambient.Reduction.flat_inside
#check Hopf.Ambient.Reduction.anchor_fibers
#print axioms Hopf.Ambient.Reduction.anchor_fibers
#check Hopf.Ambient.Reduction.normal_tube
#print axioms Hopf.Ambient.Reduction.normal_tube
#check Hopf.Ambient.Reduction.restrict_radius
#print axioms Hopf.Ambient.Reduction.restrict_radius
#check Hopf.Ambient.Reduction.axis_member
#print axioms Hopf.Ambient.Reduction.axis_member
#check Hopf.Ambient.Reduction.fourth_eq
#print axioms Hopf.Ambient.Reduction.fourth_eq
#check Hopf.Ambient.Reduction.reduced_factor
#print axioms Hopf.Ambient.Reduction.reduced_factor
#check Hopf.Ambient.Reduction.reduced_uniform
#print axioms Hopf.Ambient.Reduction.reduced_uniform
#check Hopf.Ambient.Reduction.reduced_derivatives
#print axioms Hopf.Ambient.Reduction.reduced_derivatives
#check Hopf.Ambient.Reduction.recover_center
#print axioms Hopf.Ambient.Reduction.recover_center
#check Hopf.Ambient.Reduction.disk_radius
#print axioms Hopf.Ambient.Reduction.disk_radius
#check Hopf.Ambient.Reduction.common_disk
#print axioms Hopf.Ambient.Reduction.common_disk
#check Hopf.Ambient.Reduction.axis_at_equator
#print axioms Hopf.Ambient.Reduction.axis_at_equator
#check Hopf.Ambient.Reduction.north_axis
#print axioms Hopf.Ambient.Reduction.north_axis
#check Hopf.Ambient.Reduction.angular_chart
#print axioms Hopf.Ambient.Reduction.angular_chart
#check Hopf.Ambient.Reduction.anchor_height
#print axioms Hopf.Ambient.Reduction.anchor_height
#check Hopf.Ambient.Reduction.full_critical
#print axioms Hopf.Ambient.Reduction.full_critical
#check Hopf.Ambient.Reduction.family_eq
#print axioms Hopf.Ambient.Reduction.family_eq
#check Hopf.Ambient.Reduction.time_valid
#print axioms Hopf.Ambient.Reduction.time_valid
#check Hopf.Ambient.Reduction.profile_nonneg
#print axioms Hopf.Ambient.Reduction.profile_nonneg
#check Hopf.Ambient.Reduction.profile_zero
#print axioms Hopf.Ambient.Reduction.profile_zero
#check Hopf.Ambient.Reduction.center_value
#print axioms Hopf.Ambient.Reduction.center_value
#check Hopf.Ambient.Reduction.critical_vertical
#print axioms Hopf.Ambient.Reduction.critical_vertical
#check Hopf.Ambient.Reduction.centered_minimum
#print axioms Hopf.Ambient.Reduction.centered_minimum
#check Hopf.Ambient.Reduction.error_upper
#print axioms Hopf.Ambient.Reduction.error_upper
#check Hopf.Ambient.Reduction.weighted_error
#print axioms Hopf.Ambient.Reduction.weighted_error
#check Hopf.Ambient.Reduction.weighted_chart_error
#print axioms Hopf.Ambient.Reduction.weighted_chart_error
#check Hopf.Ambient.Reduction.error_smooth
#print axioms Hopf.Ambient.Reduction.error_smooth
#check Hopf.Ambient.Reduction.error_critical
#print axioms Hopf.Ambient.Reduction.error_critical
#check Hopf.Ambient.Reduction.weighted_remainder
#print axioms Hopf.Ambient.Reduction.weighted_remainder
#check Hopf.Ambient.Reduction.reduced_lower
#print axioms Hopf.Ambient.Reduction.reduced_lower
#check Hopf.Ambient.Reduction.fiber_lower
#print axioms Hopf.Ambient.Reduction.fiber_lower
#check Hopf.Ambient.Reduction.lower_zero
#print axioms Hopf.Ambient.Reduction.lower_zero
#check Hopf.Ambient.Reduction.value_flip
#print axioms Hopf.Ambient.Reduction.value_flip
#check Hopf.Ambient.Reduction.section_flip
#print axioms Hopf.Ambient.Reduction.section_flip
#check Hopf.Ambient.Reduction.reduced_flip
#print axioms Hopf.Ambient.Reduction.reduced_flip
#check Hopf.Ambient.Reduction.curvature_continuous
#print axioms Hopf.Ambient.Reduction.curvature_continuous
#check Hopf.Ambient.Reduction.curvature_positive
#print axioms Hopf.Ambient.Reduction.curvature_positive
#check Hopf.Ambient.Reduction.equatorial_curvature
#print axioms Hopf.Ambient.Reduction.equatorial_curvature
#check Hopf.Ambient.Reduction.outside_tube
#print axioms Hopf.Ambient.Reduction.outside_tube
#check Hopf.Ambient.Reduction.at_minimum
#print axioms Hopf.Ambient.Reduction.at_minimum
#check Hopf.Ambient.Reduction.actual_growth
#print axioms Hopf.Ambient.Reduction.actual_growth
#check Hopf.Ambient.Reduction.actual_lower
#print axioms Hopf.Ambient.Reduction.actual_lower
#check Hopf.Ambient.Reduction.actual_zero
#print axioms Hopf.Ambient.Reduction.actual_zero
#check Hopf.Ambient.Reduction.orient_eq
#print axioms Hopf.Ambient.Reduction.orient_eq
#check Hopf.Ambient.Reduction.orient_cases
#print axioms Hopf.Ambient.Reduction.orient_cases
#check Hopf.Ambient.Reduction.coefficient_eq
#print axioms Hopf.Ambient.Reduction.coefficient_eq
#check Hopf.Ambient.Reduction.minimizingPlane_eq
#print axioms Hopf.Ambient.Reduction.minimizingPlane_eq
#check Hopf.Ambient.Reduction.minimizingPlane_zero
#print axioms Hopf.Ambient.Reduction.minimizingPlane_zero
#check Hopf.Ambient.Reduction.reduced_eq
#print axioms Hopf.Ambient.Reduction.reduced_eq
#check Hopf.Ambient.Reduction.motion_smooth
#print axioms Hopf.Ambient.Reduction.motion_smooth
#check Hopf.Ambient.Reduction.minimizingPlane_smooth
#print axioms Hopf.Ambient.Reduction.minimizingPlane_smooth
#check Hopf.Ambient.Reduction.actual_derivatives
#print axioms Hopf.Ambient.Reduction.actual_derivatives
#check Hopf.Ambient.Reduction.short_time
#print axioms Hopf.Ambient.Reduction.short_time
#check Hopf.Ambient.Reduction.common_time
#print axioms Hopf.Ambient.Reduction.common_time
#check Hopf.Ambient.Reduction.Bernstein.power_expansion
#print axioms Hopf.Ambient.Reduction.Bernstein.power_expansion
#check Hopf.Ambient.Reduction.Bernstein.coefficient_rows
#print axioms Hopf.Ambient.Reduction.Bernstein.coefficient_rows
#check Hopf.Ambient.Reduction.Bernstein.weight_nonneg
#print axioms Hopf.Ambient.Reduction.Bernstein.weight_nonneg
#check Hopf.Ambient.Reduction.Bernstein.weight_sum
#print axioms Hopf.Ambient.Reduction.Bernstein.weight_sum
#check Hopf.Ambient.Reduction.Bernstein.positive_identity
#print axioms Hopf.Ambient.Reduction.Bernstein.positive_identity
#check Hopf.Ambient.Reduction.Bernstein.negative_identity
#print axioms Hopf.Ambient.Reduction.Bernstein.negative_identity
#check Hopf.Ambient.Reduction.Bernstein.row_bounds
#print axioms Hopf.Ambient.Reduction.Bernstein.row_bounds
#check Hopf.Ambient.Reduction.polynomial_lower
#print axioms Hopf.Ambient.Reduction.polynomial_lower
#check Hopf.Ambient.Reduction.rational_lower
#print axioms Hopf.Ambient.Reduction.rational_lower
#check Hopf.Ambient.Reduction.profile_law
#print axioms Hopf.Ambient.Reduction.profile_law
#check Hopf.Ambient.Reduction.ProfileLaw.inside
#print axioms Hopf.Ambient.Reduction.ProfileLaw.inside
#check Hopf.Ambient.Reduction.ProfileLaw.expansion
#print axioms Hopf.Ambient.Reduction.ProfileLaw.expansion
#check Hopf.Ambient.Reduction.ProfileLaw.growth
#print axioms Hopf.Ambient.Reduction.ProfileLaw.growth
#check Hopf.Ambient.Reduction.ProfileLaw.lower
#print axioms Hopf.Ambient.Reduction.ProfileLaw.lower
#check Hopf.Ambient.Reduction.ProfileLaw.zero
#print axioms Hopf.Ambient.Reduction.ProfileLaw.zero
#check Hopf.Ambient.Reduction.proposition31
#print axioms Hopf.Ambient.Reduction.proposition31
#check Hopf.Ambient.Reduction.recenter_smooth
#print axioms Hopf.Ambient.Reduction.recenter_smooth
#check Hopf.Ambient.Reduction.recovered_recenter
#print axioms Hopf.Ambient.Reduction.recovered_recenter
#check Hopf.Ambient.Reduction.ProfileLaw.slice_smooth
#print axioms Hopf.Ambient.Reduction.ProfileLaw.slice_smooth
#check Hopf.Ambient.Reduction.ProfileLaw.center_chart
#print axioms Hopf.Ambient.Reduction.ProfileLaw.center_chart
#check Hopf.Ambient.Reduction.sixSquares_zero
#print axioms Hopf.Ambient.Reduction.sixSquares_zero
#check Hopf.Ambient.Reduction.sixSquares_le
#print axioms Hopf.Ambient.Reduction.sixSquares_le
#check Hopf.Ambient.Reduction.ProfileLaw.shifted_lower
#print axioms Hopf.Ambient.Reduction.ProfileLaw.shifted_lower
#check Hopf.Ambient.Reduction.ProfileLaw.global
#print axioms Hopf.Ambient.Reduction.ProfileLaw.global
#check Hopf.Ambient.Reduction.ProfileLaw.six_normal
#print axioms Hopf.Ambient.Reduction.ProfileLaw.six_normal
#check Hopf.Ambient.Reduction.Recovered.domain_near
#print axioms Hopf.Ambient.Reduction.Recovered.domain_near
#check Hopf.Ambient.Reduction.Recovered.curvature_smooth
#print axioms Hopf.Ambient.Reduction.Recovered.curvature_smooth
#check Hopf.Ambient.Reduction.sixSquares_line
#print axioms Hopf.Ambient.Reduction.sixSquares_line
#check Hopf.Ambient.Reduction.six_hessian
#print axioms Hopf.Ambient.Reduction.six_hessian
#check Hopf.Ambient.Reduction.ProfileLaw.hessian
#print axioms Hopf.Ambient.Reduction.ProfileLaw.hessian
#check Hopf.Ambient.Reduction.theoremII_reduced
#print axioms Hopf.Ambient.Reduction.theoremII_reduced
