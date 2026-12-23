import Hopf

/-!
# Statements and dependencies for the surface calculation and Theorem I
-/

#print Hopf.Ambient.E
#print Hopf.Ambient.Frame
#print Hopf.Ambient.Independent
#print Hopf.Ambient.tangentAt
#print Hopf.Ambient.unitSphereProduct
#print Hopf.Ambient.Admissible
#print Hopf.Ambient.initial
#print Hopf.Ambient.g
#print Hopf.Ambient.gForm
#print Hopf.Ambient.sectionValue
#print Hopf.Ambient.sec
#print Hopf.Ambient.sheared
#print Hopf.Ambient.linearValue
#print Hopf.Ambient.quadraticValue
#print Hopf.Ambient.CurvatureConclusion
#print Hopf.Ambient.Rationality.Regular
#print Hopf.Ambient.Deformation.RotationJets
#print Hopf.Ambient.Deformation.DirectionalJets
#print Hopf.Ambient.Deformation.jetZero
#print Hopf.Ambient.Surface.Param
#print Hopf.Ambient.Surface.eU
#print Hopf.Ambient.Surface.eV
#print Hopf.Ambient.Surface.d
#print Hopf.Ambient.Surface.entry
#print Hopf.Ambient.Surface.curl
#print Hopf.Ambient.Surface.bend
#print Hopf.Ambient.Surface.centered
#print Hopf.Ambient.Surface.induced
#print Hopf.Ambient.Surface.covariant
#print Hopf.Ambient.Surface.surfaceNum
#print Hopf.Ambient.Surface.surfaceArea
#print Hopf.Ambient.Surface.metricOn
#print Hopf.Ambient.Surface.speed
#print Hopf.Ambient.Surface.entryRate
#print Hopf.Ambient.Surface.speedPair
#print Hopf.Ambient.Surface.belt
#print Hopf.Ambient.Surface.vert
#print Hopf.Ambient.Surface.latitude
#print Hopf.Ambient.Surface.liftData
#print Hopf.Ambient.Surface.baseCols
#print Hopf.Ambient.Surface.phase
#print Hopf.Ambient.Surface.displaced
#print Hopf.Ambient.Surface.moving
#print Hopf.Ambient.Surface.angularFrame
#print Hopf.Ambient.Surface.rotationField
#print Hopf.Ambient.Surface.variation
#print Hopf.Ambient.Surface.perturb
#print Hopf.Ambient.Surface.lieInitial
#print Hopf.Ambient.Surface.loweredShape
#print Hopf.Ambient.Surface.normalShape
#print Hopf.Ambient.Surface.shapeX
#print Hopf.Ambient.Surface.shapeY
#print Hopf.Ambient.Surface.shapeZ
#print Hopf.Ambient.Surface.angularCurl
#print Hopf.Ambient.Surface.labelShape
#print Hopf.Ambient.Surface.loweredRate
#print Hopf.Ambient.Surface.ShearLaw
#print Hopf.Ambient.Surface.HasTimeFactor

#check Hopf.Ambient.Surface.d_d
#print axioms Hopf.Ambient.Surface.d_d
#check Hopf.Ambient.Surface.d_comm
#print axioms Hopf.Ambient.Surface.d_comm
#check Hopf.Ambient.Surface.dd_chain
#print axioms Hopf.Ambient.Surface.dd_chain
#check Hopf.Ambient.Surface.d_triple
#print axioms Hopf.Ambient.Surface.d_triple
#check Hopf.Ambient.Surface.d2_entry
#print axioms Hopf.Ambient.Surface.d2_entry
#check Hopf.Ambient.Surface.gauss
#print axioms Hopf.Ambient.Surface.gauss
#check Hopf.Ambient.Surface.centered_value
#print axioms Hopf.Ambient.Surface.centered_value
#check Hopf.Ambient.Surface.centered_d
#print axioms Hopf.Ambient.Surface.centered_d
#check Hopf.Ambient.Surface.centered_entry
#print axioms Hopf.Ambient.Surface.centered_entry
#check Hopf.Ambient.Surface.centered_dd
#print axioms Hopf.Ambient.Surface.centered_dd
#check Hopf.Ambient.Surface.surface_tangent
#print axioms Hopf.Ambient.Surface.surface_tangent
#check Hopf.Ambient.Surface.surface_num
#print axioms Hopf.Ambient.Surface.surface_num
#check Hopf.Ambient.Surface.surface_section
#print axioms Hopf.Ambient.Surface.surface_section
#check Hopf.Ambient.Surface.gamma_lower
#print axioms Hopf.Ambient.Surface.gamma_lower
#check Hopf.Ambient.Surface.accel_lower
#print axioms Hopf.Ambient.Surface.accel_lower
#check Hopf.Ambient.Surface.d_swap
#print axioms Hopf.Ambient.Surface.d_swap
#check Hopf.Ambient.Surface.d_dd_swap
#print axioms Hopf.Ambient.Surface.d_dd_swap
#check Hopf.Ambient.Surface.dd_d_swap
#print axioms Hopf.Ambient.Surface.dd_d_swap
#check Hopf.Ambient.Surface.dd_swap
#print axioms Hopf.Ambient.Surface.dd_swap
#check Hopf.Ambient.Surface.dd_pair_zero
#print axioms Hopf.Ambient.Surface.dd_pair_zero
#check Hopf.Ambient.Surface.dd_div_zero
#print axioms Hopf.Ambient.Surface.dd_div_zero
#check Hopf.Ambient.Surface.dd_mul
#print axioms Hopf.Ambient.Surface.dd_mul
#check Hopf.Ambient.Surface.circle_angle
#print axioms Hopf.Ambient.Surface.circle_angle
#check Hopf.Ambient.Surface.exists_belt
#print axioms Hopf.Ambient.Surface.exists_belt
#check Hopf.Ambient.Surface.dot_belt
#print axioms Hopf.Ambient.Surface.dot_belt
#check Hopf.Ambient.Surface.cross_belt
#print axioms Hopf.Ambient.Surface.cross_belt
#check Hopf.Ambient.Surface.L_belt
#print axioms Hopf.Ambient.Surface.L_belt
#check Hopf.Ambient.Surface.d_latitude_zero
#print axioms Hopf.Ambient.Surface.d_latitude_zero
#check Hopf.Ambient.Surface.d_d_belt
#print axioms Hopf.Ambient.Surface.d_d_belt
#check Hopf.Ambient.Surface.proj_d_d_belt
#print axioms Hopf.Ambient.Surface.proj_d_d_belt
#check Hopf.Ambient.Surface.smooth_metricOn
#print axioms Hopf.Ambient.Surface.smooth_metricOn
#check Hopf.Ambient.Surface.smooth_covariant
#print axioms Hopf.Ambient.Surface.smooth_covariant
#check Hopf.Ambient.Surface.surfaceArea_belt
#print axioms Hopf.Ambient.Surface.surfaceArea_belt
#check Hopf.Ambient.Surface.covariant_belt
#print axioms Hopf.Ambient.Surface.covariant_belt
#check Hopf.Ambient.Surface.dd_curl
#print axioms Hopf.Ambient.Surface.dd_curl
#check Hopf.Ambient.Surface.dd_section
#print axioms Hopf.Ambient.Surface.dd_section
#check Hopf.Ambient.Surface.spin_unit
#print axioms Hopf.Ambient.Surface.spin_unit
#check Hopf.Ambient.Surface.spin3_cross
#print axioms Hopf.Ambient.Surface.spin3_cross
#check Hopf.Ambient.Surface.spin_hasDerivAt
#print axioms Hopf.Ambient.Surface.spin_hasDerivAt
#check Hopf.Ambient.Surface.spin_star
#print axioms Hopf.Ambient.Surface.spin_star
#check Hopf.Ambient.Surface.spin_initial
#print axioms Hopf.Ambient.Surface.spin_initial
#check Hopf.Ambient.Surface.lieInitial_eq
#print axioms Hopf.Ambient.Surface.lieInitial_eq
#check Hopf.Ambient.Surface.perturb_apply
#print axioms Hopf.Ambient.Surface.perturb_apply
#check Hopf.Ambient.Surface.perturb_zero
#print axioms Hopf.Ambient.Surface.perturb_zero
#check Hopf.Ambient.Surface.lie_slots
#print axioms Hopf.Ambient.Surface.lie_slots
#check Hopf.Ambient.Surface.lowerL_form
#print axioms Hopf.Ambient.Surface.lowerL_form
#check Hopf.Ambient.Surface.pullRate_eq
#print axioms Hopf.Ambient.Surface.pullRate_eq
#check Hopf.Ambient.Surface.crossRate_eq
#print axioms Hopf.Ambient.Surface.crossRate_eq
#check Hopf.Ambient.Surface.crossRate_orbit
#print axioms Hopf.Ambient.Surface.crossRate_orbit
#check Hopf.Ambient.Surface.innerL_orbit
#print axioms Hopf.Ambient.Surface.innerL_orbit
#check Hopf.Ambient.Surface.moving_smooth
#print axioms Hopf.Ambient.Surface.moving_smooth
#check Hopf.Ambient.Surface.moving_unit
#print axioms Hopf.Ambient.Surface.moving_unit
#check Hopf.Ambient.Surface.d_eU_moving_center
#print axioms Hopf.Ambient.Surface.d_eU_moving_center
#check Hopf.Ambient.Surface.d_eV_moving_center
#print axioms Hopf.Ambient.Surface.d_eV_moving_center
#check Hopf.Ambient.Surface.d_eU_moving_external
#print axioms Hopf.Ambient.Surface.d_eU_moving_external
#check Hopf.Ambient.Surface.d_eV_moving_external
#print axioms Hopf.Ambient.Surface.d_eV_moving_external
#check Hopf.Ambient.Surface.baseCols_smooth
#print axioms Hopf.Ambient.Surface.baseCols_smooth
#check Hopf.Ambient.Surface.deriv_baseCols
#print axioms Hopf.Ambient.Surface.deriv_baseCols
#check Hopf.Ambient.Surface.baseCols_frames
#print axioms Hopf.Ambient.Surface.baseCols_frames
#check Hopf.Ambient.Surface.shearedSurface_linear
#print axioms Hopf.Ambient.Surface.shearedSurface_linear
#check Hopf.Ambient.Surface.shearedSurface_mixed
#print axioms Hopf.Ambient.Surface.shearedSurface_mixed
#check Hopf.Ambient.Surface.shearedSurface_quadratic
#print axioms Hopf.Ambient.Surface.shearedSurface_quadratic
#check Hopf.Ambient.Surface.shearedSurface_stationary
#print axioms Hopf.Ambient.Surface.shearedSurface_stationary
#check Hopf.Ambient.Surface.sheared_eq_moving
#print axioms Hopf.Ambient.Surface.sheared_eq_moving
#check Hopf.Ambient.Surface.small_shear_window
#print axioms Hopf.Ambient.Surface.small_shear_window
#check Hopf.Ambient.Surface.variation_coefficients
#print axioms Hopf.Ambient.Surface.variation_coefficients
#check Hopf.Ambient.Surface.angularCurl_first
#print axioms Hopf.Ambient.Surface.angularCurl_first
#check Hopf.Ambient.Surface.angularCurl_second
#print axioms Hopf.Ambient.Surface.angularCurl_second
#check Hopf.Ambient.Surface.angle_paired
#print axioms Hopf.Ambient.Surface.angle_paired
#check Hopf.Ambient.Surface.angle_cubic
#print axioms Hopf.Ambient.Surface.angle_cubic
#check Hopf.Ambient.Surface.d_turn
#print axioms Hopf.Ambient.Surface.d_turn
#check Hopf.Ambient.Surface.d_turn_column
#print axioms Hopf.Ambient.Surface.d_turn_column
#check Hopf.Ambient.Surface.dd_rotation_center
#print axioms Hopf.Ambient.Surface.dd_rotation_center
#check Hopf.Ambient.Surface.d_onFamily
#print axioms Hopf.Ambient.Surface.d_onFamily
#check Hopf.Ambient.Surface.d_oneForm
#print axioms Hopf.Ambient.Surface.d_oneForm
#check Hopf.Ambient.Surface.base_shear
#print axioms Hopf.Ambient.Surface.base_shear
#check Hopf.Ambient.Surface.base_rate
#print axioms Hopf.Ambient.Surface.base_rate
#check Hopf.Ambient.Surface.rate_formula
#print axioms Hopf.Ambient.Surface.rate_formula
#check Hopf.Ambient.Surface.pullRate_perturb
#print axioms Hopf.Ambient.Surface.pullRate_perturb
#check Hopf.Ambient.Surface.mixed_entry
#print axioms Hopf.Ambient.Surface.mixed_entry
#check Hopf.Ambient.Surface.shear_entry
#print axioms Hopf.Ambient.Surface.shear_entry
#check Hopf.Ambient.Surface.turn_pullRate
#print axioms Hopf.Ambient.Surface.turn_pullRate
#check Hopf.Ambient.Surface.turn_crossRate
#print axioms Hopf.Ambient.Surface.turn_crossRate
#check Hopf.Ambient.Surface.perturb_uu
#print axioms Hopf.Ambient.Surface.perturb_uu
#check Hopf.Ambient.Surface.perturb_uv
#print axioms Hopf.Ambient.Surface.perturb_uv
#check Hopf.Ambient.Surface.perturb_vv
#print axioms Hopf.Ambient.Surface.perturb_vv
#check Hopf.Ambient.Surface.lowerL_altitude
#print axioms Hopf.Ambient.Surface.lowerL_altitude
#check Hopf.Ambient.Surface.perturb_altitude
#print axioms Hopf.Ambient.Surface.perturb_altitude
#check Hopf.Ambient.Surface.perturb_symm
#print axioms Hopf.Ambient.Surface.perturb_symm
#check Hopf.Ambient.Surface.mixed_curl
#print axioms Hopf.Ambient.Surface.mixed_curl
#check Hopf.Ambient.Surface.quadratic_curl
#print axioms Hopf.Ambient.Surface.quadratic_curl
#check Hopf.Ambient.Surface.labelShape_lieInitial_uu
#print axioms Hopf.Ambient.Surface.labelShape_lieInitial_uu
#check Hopf.Ambient.Surface.labelShape_lieInitial_uv
#print axioms Hopf.Ambient.Surface.labelShape_lieInitial_uv
#check Hopf.Ambient.Surface.labelShape_lieInitial_vv
#print axioms Hopf.Ambient.Surface.labelShape_lieInitial_vv
#check Hopf.Ambient.Surface.normalShape_eq
#print axioms Hopf.Ambient.Surface.normalShape_eq
#check Hopf.Ambient.Surface.normalShape_uv
#print axioms Hopf.Ambient.Surface.normalShape_uv
#check Hopf.Ambient.Surface.normalShape_vv
#print axioms Hopf.Ambient.Surface.normalShape_vv
#check Hopf.Ambient.Surface.normalFlux_eq
#print axioms Hopf.Ambient.Surface.normalFlux_eq
#check Hopf.Ambient.Surface.cubic_rotation
#print axioms Hopf.Ambient.Surface.cubic_rotation
#check Hopf.Ambient.Surface.curl_mixed_time
#print axioms Hopf.Ambient.Surface.curl_mixed_time
#check Hopf.Ambient.Surface.curl_rotation_time
#print axioms Hopf.Ambient.Surface.curl_rotation_time
#check Hopf.Ambient.Surface.curl_quadratic_time
#print axioms Hopf.Ambient.Surface.curl_quadratic_time
#check Hopf.Ambient.Surface.speed_smooth
#print axioms Hopf.Ambient.Surface.speed_smooth
#check Hopf.Ambient.Surface.speed_time
#print axioms Hopf.Ambient.Surface.speed_time
#check Hopf.Ambient.Surface.speed_congr
#print axioms Hopf.Ambient.Surface.speed_congr
#check Hopf.Ambient.Surface.speed_rotation_zero
#print axioms Hopf.Ambient.Surface.speed_rotation_zero
#check Hopf.Ambient.Surface.speed_shear_tangent
#print axioms Hopf.Ambient.Surface.speed_shear_tangent
#check Hopf.Ambient.Surface.speed_shear_lower
#print axioms Hopf.Ambient.Surface.speed_shear_lower
#check Hopf.Ambient.Surface.loweredRate_uu
#print axioms Hopf.Ambient.Surface.loweredRate_uu
#check Hopf.Ambient.Surface.loweredRate_uv
#print axioms Hopf.Ambient.Surface.loweredRate_uv
#check Hopf.Ambient.Surface.loweredRate_vv
#print axioms Hopf.Ambient.Surface.loweredRate_vv
#check Hopf.Ambient.Surface.loweredRate_time
#print axioms Hopf.Ambient.Surface.loweredRate_time
#check Hopf.Ambient.Surface.shear_law
#print axioms Hopf.Ambient.Surface.shear_law
#check Hopf.Ambient.Surface.bend_mixed
#print axioms Hopf.Ambient.Surface.bend_mixed
#check Hopf.Ambient.Surface.bend_quadratic
#print axioms Hopf.Ambient.Surface.bend_quadratic
#check Hopf.Ambient.Surface.bend_tilt
#print axioms Hopf.Ambient.Surface.bend_tilt
#check Hopf.Ambient.Surface.mixed_factor
#print axioms Hopf.Ambient.Surface.mixed_factor
#check Hopf.Ambient.Surface.rotation_factor
#print axioms Hopf.Ambient.Surface.rotation_factor
#check Hopf.Ambient.Surface.quadratic_factor
#print axioms Hopf.Ambient.Surface.quadratic_factor
#check Hopf.Ambient.Surface.HasTimeFactor.jetZero
#print axioms Hopf.Ambient.Surface.HasTimeFactor.jetZero
#check Hopf.Ambient.Surface.rotationJets_of_factors
#print axioms Hopf.Ambient.Surface.rotationJets_of_factors
#check Hopf.Ambient.Surface.rotation_identities
#print axioms Hopf.Ambient.Surface.rotation_identities
#check Hopf.Ambient.power_window
#print axioms Hopf.Ambient.power_window
#check Hopf.Ambient.theoremI
#print axioms Hopf.Ambient.theoremI
#check Hopf.Ambient.sharp_minimum
#print axioms Hopf.Ambient.sharp_minimum
#check Hopf.Ambient.power_examples
#print axioms Hopf.Ambient.power_examples
#check Hopf.Ambient.positive_metric
#print axioms Hopf.Ambient.positive_metric
