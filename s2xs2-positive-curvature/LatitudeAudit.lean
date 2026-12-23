import Hopf

/-!
# The equatorial chart, the two rotations and the uniform center estimates
-/

#print Hopf.Ambient.Surface.Param
#print Hopf.Ambient.Surface.eU
#print Hopf.Ambient.Surface.eV
#print Hopf.Ambient.Surface.d
#print Hopf.Ambient.Surface.angularCurl
#print Hopf.Ambient.Surface.flux2
#print Hopf.Ambient.Latitude.chart
#print Hopf.Ambient.Latitude.Nonpolar
#print Hopf.Ambient.Latitude.sphereVelocity
#print Hopf.Ambient.Latitude.radiusSq
#print Hopf.Ambient.Latitude.visible
#print Hopf.Ambient.Latitude.inside
#print Hopf.Ambient.Latitude.periodic
#print Hopf.Ambient.Latitude.pull
#print Hopf.Ambient.Latitude.metric
#print Hopf.Ambient.Latitude.M
#print Hopf.Ambient.Latitude.P
#print Hopf.Ambient.Latitude.secondForm
#print Hopf.Ambient.Latitude.Q
#print Hopf.Ambient.Latitude.W
#print Hopf.Ambient.Latitude.D₁
#print Hopf.Ambient.Latitude.D₃
#print Hopf.Ambient.Latitude.D₄
#print Hopf.Ambient.Latitude.bStar
#print Hopf.Ambient.Latitude.I
#print Hopf.Ambient.Latitude.path
#print Hopf.Ambient.Latitude.column
#print Hopf.Ambient.Latitude.drift
#print Hopf.Ambient.Latitude.weight
#print Hopf.Ambient.Latitude.factor
#print Hopf.Ambient.Latitude.normalize
#print Hopf.Ambient.Latitude.parameters
#print Hopf.Ambient.Latitude.heightsMap
#print Hopf.Ambient.Latitude.graphCols
#print Hopf.Ambient.Latitude.frame
#print Hopf.Ambient.Latitude.sharp
#print Hopf.Ambient.Latitude.first
#print Hopf.Ambient.Latitude.second
#print Hopf.Ambient.Latitude.longitude
#print Hopf.Ambient.Latitude.recover
#print Hopf.Ambient.Latitude.lat
#print Hopf.Ambient.Latitude.latitudeSq
#print Hopf.Ambient.Latitude.extend
#print Hopf.Ambient.Latitude.Supported

#check Hopf.Ambient.Surface.rotation_liftData
#print axioms Hopf.Ambient.Surface.rotation_liftData
#check Hopf.Ambient.Latitude.chart_hor
#print axioms Hopf.Ambient.Latitude.chart_hor
#check Hopf.Ambient.Latitude.unit
#print axioms Hopf.Ambient.Latitude.unit
#check Hopf.Ambient.Latitude.smooth_chart
#print axioms Hopf.Ambient.Latitude.smooth_chart
#check Hopf.Ambient.Latitude.d_hor
#print axioms Hopf.Ambient.Latitude.d_hor
#check Hopf.Ambient.Latitude.d_ver
#print axioms Hopf.Ambient.Latitude.d_ver
#check Hopf.Ambient.Latitude.dd_hor
#print axioms Hopf.Ambient.Latitude.dd_hor
#check Hopf.Ambient.Latitude.dd_mixed
#print axioms Hopf.Ambient.Latitude.dd_mixed
#check Hopf.Ambient.Latitude.nonpolar_hor
#print axioms Hopf.Ambient.Latitude.nonpolar_hor
#check Hopf.Ambient.Latitude.chart_velocity
#print axioms Hopf.Ambient.Latitude.chart_velocity
#check Hopf.Ambient.Latitude.tangent
#print axioms Hopf.Ambient.Latitude.tangent
#check Hopf.Ambient.Latitude.injective
#print axioms Hopf.Ambient.Latitude.injective
#check Hopf.Ambient.Latitude.onto
#print axioms Hopf.Ambient.Latitude.onto
#check Hopf.Ambient.Latitude.inside_zero
#print axioms Hopf.Ambient.Latitude.inside_zero
#check Hopf.Ambient.Latitude.inside_near
#print axioms Hopf.Ambient.Latitude.inside_near
#check Hopf.Ambient.Latitude.inside.cos
#print axioms Hopf.Ambient.Latitude.inside.cos
#check Hopf.Ambient.Latitude.radius_circle
#print axioms Hopf.Ambient.Latitude.radius_circle
#check Hopf.Ambient.Latitude.visible_chart
#print axioms Hopf.Ambient.Latitude.visible_chart
#check Hopf.Ambient.Latitude.pull_apply
#print axioms Hopf.Ambient.Latitude.pull_apply
#check Hopf.Ambient.Latitude.smooth_pull
#print axioms Hopf.Ambient.Latitude.smooth_pull
#check Hopf.Ambient.Latitude.pull_sym
#print axioms Hopf.Ambient.Latitude.pull_sym
#check Hopf.Ambient.Latitude.pull_derivative
#print axioms Hopf.Ambient.Latitude.pull_derivative
#check Hopf.Ambient.Latitude.pull_lower
#print axioms Hopf.Ambient.Latitude.pull_lower
#check Hopf.Ambient.Latitude.second_apply
#print axioms Hopf.Ambient.Latitude.second_apply
#check Hopf.Ambient.Latitude.varied_eq
#print axioms Hopf.Ambient.Latitude.varied_eq
#check Hopf.Ambient.Latitude.smooth_metric
#print axioms Hopf.Ambient.Latitude.smooth_metric
#check Hopf.Ambient.Latitude.symmetric_metric
#print axioms Hopf.Ambient.Latitude.symmetric_metric
#check Hopf.Ambient.Latitude.regular_M
#print axioms Hopf.Ambient.Latitude.regular_M
#check Hopf.Ambient.Latitude.vanish
#print axioms Hopf.Ambient.Latitude.vanish
#check Hopf.Ambient.Latitude.tangentZero
#print axioms Hopf.Ambient.Latitude.tangentZero
#check Hopf.Ambient.Latitude.regular_Q
#print axioms Hopf.Ambient.Latitude.regular_Q
#check Hopf.Ambient.Latitude.angular_velocity
#print axioms Hopf.Ambient.Latitude.angular_velocity
#check Hopf.Ambient.Latitude.angular_metric
#print axioms Hopf.Ambient.Latitude.angular_metric
#check Hopf.Ambient.Latitude.vertical_metric
#print axioms Hopf.Ambient.Latitude.vertical_metric
#check Hopf.Ambient.Latitude.orthogonal
#print axioms Hopf.Ambient.Latitude.orthogonal
#check Hopf.Ambient.Latitude.acceleration_zero
#print axioms Hopf.Ambient.Latitude.acceleration_zero
#check Hopf.Ambient.Latitude.positive
#print axioms Hopf.Ambient.Latitude.positive
#check Hopf.Ambient.Latitude.invertible
#print axioms Hopf.Ambient.Latitude.invertible
#check Hopf.Ambient.Latitude.parallel
#print axioms Hopf.Ambient.Latitude.parallel
#check Hopf.Ambient.Latitude.adapted
#print axioms Hopf.Ambient.Latitude.adapted
#check Hopf.Ambient.Latitude.smooth_comp
#print axioms Hopf.Ambient.Latitude.smooth_comp
#check Hopf.Ambient.Latitude.column_comp
#print axioms Hopf.Ambient.Latitude.column_comp
#check Hopf.Ambient.Latitude.covariant_lower
#print axioms Hopf.Ambient.Latitude.covariant_lower
#check Hopf.Ambient.Latitude.immersion_zero
#print axioms Hopf.Ambient.Latitude.immersion_zero
#check Hopf.Ambient.Latitude.immersion_smooth
#print axioms Hopf.Ambient.Latitude.immersion_smooth
#check Hopf.Ambient.Latitude.chart_immersion
#print axioms Hopf.Ambient.Latitude.chart_immersion
#check Hopf.Ambient.Latitude.quiet_shear
#print axioms Hopf.Ambient.Latitude.quiet_shear
#check Hopf.Ambient.Latitude.jacobi_speed
#print axioms Hopf.Ambient.Latitude.jacobi_speed
#check Hopf.Ambient.Latitude.speed_first_lower
#print axioms Hopf.Ambient.Latitude.speed_first_lower
#check Hopf.Ambient.Latitude.W_uu
#print axioms Hopf.Ambient.Latitude.W_uu
#check Hopf.Ambient.Latitude.W_uv
#print axioms Hopf.Ambient.Latitude.W_uv
#check Hopf.Ambient.Latitude.W_vv
#print axioms Hopf.Ambient.Latitude.W_vv
#check Hopf.Ambient.Latitude.D₁_uu
#print axioms Hopf.Ambient.Latitude.D₁_uu
#check Hopf.Ambient.Latitude.D₁_uv
#print axioms Hopf.Ambient.Latitude.D₁_uv
#check Hopf.Ambient.Latitude.D₁_vv
#print axioms Hopf.Ambient.Latitude.D₁_vv
#check Hopf.Ambient.Latitude.D₃_uu
#print axioms Hopf.Ambient.Latitude.D₃_uu
#check Hopf.Ambient.Latitude.D₃_uv
#print axioms Hopf.Ambient.Latitude.D₃_uv
#check Hopf.Ambient.Latitude.D₃_vv
#print axioms Hopf.Ambient.Latitude.D₃_vv
#check Hopf.Ambient.Latitude.D₄_uu
#print axioms Hopf.Ambient.Latitude.D₄_uu
#check Hopf.Ambient.Latitude.D₄_uv
#print axioms Hopf.Ambient.Latitude.D₄_uv
#check Hopf.Ambient.Latitude.D₄_vv
#print axioms Hopf.Ambient.Latitude.D₄_vv
#check Hopf.Ambient.Latitude.smooth_W
#print axioms Hopf.Ambient.Latitude.smooth_W
#check Hopf.Ambient.Latitude.smooth_D₁
#print axioms Hopf.Ambient.Latitude.smooth_D₁
#check Hopf.Ambient.Latitude.smooth_D₃
#print axioms Hopf.Ambient.Latitude.smooth_D₃
#check Hopf.Ambient.Latitude.smooth_D₄
#print axioms Hopf.Ambient.Latitude.smooth_D₄
#check Hopf.Ambient.Latitude.label_expansion
#print axioms Hopf.Ambient.Latitude.label_expansion
#check Hopf.Ambient.Latitude.contraction_W
#print axioms Hopf.Ambient.Latitude.contraction_W
#check Hopf.Ambient.Latitude.Xi_W
#print axioms Hopf.Ambient.Latitude.Xi_W
#check Hopf.Ambient.Latitude.Xi_D₃
#print axioms Hopf.Ambient.Latitude.Xi_D₃
#check Hopf.Ambient.Latitude.rotation_expansion
#print axioms Hopf.Ambient.Latitude.rotation_expansion
#check Hopf.Ambient.Latitude.rotation_zero
#print axioms Hopf.Ambient.Latitude.rotation_zero
#check Hopf.Ambient.Latitude.tilt
#print axioms Hopf.Ambient.Latitude.tilt
#check Hopf.Ambient.Latitude.normalD_first
#print axioms Hopf.Ambient.Latitude.normalD_first
#check Hopf.Ambient.Latitude.shape_first
#print axioms Hopf.Ambient.Latitude.shape_first
#check Hopf.Ambient.Latitude.prescription
#print axioms Hopf.Ambient.Latitude.prescription
#check Hopf.Ambient.Latitude.second_restriction
#print axioms Hopf.Ambient.Latitude.second_restriction
#check Hopf.Ambient.Latitude.bStar_zero
#print axioms Hopf.Ambient.Latitude.bStar_zero
#check Hopf.Ambient.Latitude.critical
#print axioms Hopf.Ambient.Latitude.critical
#check Hopf.Ambient.Latitude.translated
#print axioms Hopf.Ambient.Latitude.translated
#check Hopf.Ambient.Latitude.bStar_expansion
#print axioms Hopf.Ambient.Latitude.bStar_expansion
#check Hopf.Ambient.Latitude.bStar_bracket_zero
#print axioms Hopf.Ambient.Latitude.bStar_bracket_zero
#check Hopf.Ambient.Latitude.bStar_paired
#print axioms Hopf.Ambient.Latitude.bStar_paired
#check Hopf.Ambient.Latitude.constant_expansion
#print axioms Hopf.Ambient.Latitude.constant_expansion
#check Hopf.Ambient.Latitude.periodic_pull
#print axioms Hopf.Ambient.Latitude.periodic_pull
#check Hopf.Ambient.Latitude.periodic_coeff
#print axioms Hopf.Ambient.Latitude.periodic_coeff
#check Hopf.Ambient.Latitude.periodic_J
#print axioms Hopf.Ambient.Latitude.periodic_J
#check Hopf.Ambient.Latitude.commutator_periods
#print axioms Hopf.Ambient.Latitude.commutator_periods
#check Hopf.Ambient.Latitude.normalize_zero
#print axioms Hopf.Ambient.Latitude.normalize_zero
#check Hopf.Ambient.Latitude.L_chart
#print axioms Hopf.Ambient.Latitude.L_chart
#check Hopf.Ambient.Latitude.lam_column
#print axioms Hopf.Ambient.Latitude.lam_column
#check Hopf.Ambient.Latitude.shear_column_u
#print axioms Hopf.Ambient.Latitude.shear_column_u
#check Hopf.Ambient.Latitude.shear_column_v
#print axioms Hopf.Ambient.Latitude.shear_column_v
#check Hopf.Ambient.Latitude.shear_section
#print axioms Hopf.Ambient.Latitude.shear_section
#check Hopf.Ambient.Latitude.parameters_zero
#print axioms Hopf.Ambient.Latitude.parameters_zero
#check Hopf.Ambient.Latitude.smooth_parameters
#print axioms Hopf.Ambient.Latitude.smooth_parameters
#check Hopf.Ambient.Latitude.d_parameters
#print axioms Hopf.Ambient.Latitude.d_parameters
#check Hopf.Ambient.Latitude.regular_parameters
#print axioms Hopf.Ambient.Latitude.regular_parameters
#check Hopf.Ambient.Latitude.polarization
#print axioms Hopf.Ambient.Latitude.polarization
#check Hopf.Ambient.Latitude.heights_jet
#print axioms Hopf.Ambient.Latitude.heights_jet
#check Hopf.Ambient.Latitude.heights_rotation
#print axioms Hopf.Ambient.Latitude.heights_rotation
#check Hopf.Ambient.Latitude.rotation_norm
#print axioms Hopf.Ambient.Latitude.rotation_norm
#check Hopf.Ambient.Latitude.heights_tilts
#print axioms Hopf.Ambient.Latitude.heights_tilts
#check Hopf.Ambient.Latitude.rotation_span
#print axioms Hopf.Ambient.Latitude.rotation_span
#check Hopf.Ambient.Latitude.rotations_independent
#print axioms Hopf.Ambient.Latitude.rotations_independent
#check Hopf.Ambient.Latitude.smooth_graphCols
#print axioms Hopf.Ambient.Latitude.smooth_graphCols
#check Hopf.Ambient.Latitude.independent
#print axioms Hopf.Ambient.Latitude.independent
#check Hopf.Ambient.Latitude.graphCols_zero
#print axioms Hopf.Ambient.Latitude.graphCols_zero
#check Hopf.Ambient.Latitude.graphCols_ray
#print axioms Hopf.Ambient.Latitude.graphCols_ray
#check Hopf.Ambient.Latitude.derivative_graphCols
#print axioms Hopf.Ambient.Latitude.derivative_graphCols
#check Hopf.Ambient.Latitude.hessian_eq
#print axioms Hopf.Ambient.Latitude.hessian_eq
#check Hopf.Ambient.Latitude.hessian_pos
#print axioms Hopf.Ambient.Latitude.hessian_pos
#check Hopf.Ambient.Latitude.graph_covariant
#print axioms Hopf.Ambient.Latitude.graph_covariant
#check Hopf.Ambient.Latitude.F_eq
#print axioms Hopf.Ambient.Latitude.F_eq
#check Hopf.Ambient.Latitude.shear_path
#print axioms Hopf.Ambient.Latitude.shear_path
#check Hopf.Ambient.Latitude.coefficients
#print axioms Hopf.Ambient.Latitude.coefficients
#check Hopf.Ambient.Latitude.sharp_section
#print axioms Hopf.Ambient.Latitude.sharp_section
#check Hopf.Ambient.Latitude.first_eq
#print axioms Hopf.Ambient.Latitude.first_eq
#check Hopf.Ambient.Latitude.second_eq
#print axioms Hopf.Ambient.Latitude.second_eq
#check Hopf.Ambient.Latitude.first_derivative
#print axioms Hopf.Ambient.Latitude.first_derivative
#check Hopf.Ambient.Latitude.sharp_coefficients
#print axioms Hopf.Ambient.Latitude.sharp_coefficients
#check Hopf.Ambient.Latitude.uniform_jets
#print axioms Hopf.Ambient.Latitude.uniform_jets
#check Hopf.Ambient.Latitude.transverse_bounds
#print axioms Hopf.Ambient.Latitude.transverse_bounds
#check Hopf.Ambient.Latitude.estimates
#print axioms Hopf.Ambient.Latitude.estimates
#check Hopf.Ambient.Latitude.periodic.eq_of_belt
#print axioms Hopf.Ambient.Latitude.periodic.eq_of_belt
#check Hopf.Ambient.Latitude.periodic.contDiffAt_of_belt
#print axioms Hopf.Ambient.Latitude.periodic.contDiffAt_of_belt
#check Hopf.Ambient.Latitude.prescribe_periodic_sym
#print axioms Hopf.Ambient.Latitude.prescribe_periodic_sym
#check Hopf.Ambient.Latitude.longitude_chart
#print axioms Hopf.Ambient.Latitude.longitude_chart
#check Hopf.Ambient.Latitude.local_longitude
#print axioms Hopf.Ambient.Latitude.local_longitude
#check Hopf.Ambient.Latitude.recover_chart
#print axioms Hopf.Ambient.Latitude.recover_chart
#check Hopf.Ambient.Latitude.smooth_recover
#print axioms Hopf.Ambient.Latitude.smooth_recover
#check Hopf.Ambient.Latitude.lat_chart
#print axioms Hopf.Ambient.Latitude.lat_chart
#check Hopf.Ambient.Latitude.continuous_lat
#print axioms Hopf.Ambient.Latitude.continuous_lat
#check Hopf.Ambient.Latitude.continuous_latitudeSq
#print axioms Hopf.Ambient.Latitude.continuous_latitudeSq
#check Hopf.Ambient.Latitude.smooth_lat
#print axioms Hopf.Ambient.Latitude.smooth_lat
#check Hopf.Ambient.Latitude.outside_cap
#print axioms Hopf.Ambient.Latitude.outside_cap
#check Hopf.Ambient.Latitude.extend_apply
#print axioms Hopf.Ambient.Latitude.extend_apply
#check Hopf.Ambient.Latitude.extend_sym
#print axioms Hopf.Ambient.Latitude.extend_sym
#check Hopf.Ambient.Latitude.pull_extend
#print axioms Hopf.Ambient.Latitude.pull_extend
#check Hopf.Ambient.Latitude.pull_extend_germ
#print axioms Hopf.Ambient.Latitude.pull_extend_germ
#check Hopf.Ambient.Latitude.smooth_extend_visible
#print axioms Hopf.Ambient.Latitude.smooth_extend_visible
#check Hopf.Ambient.Latitude.extend_zero
#print axioms Hopf.Ambient.Latitude.extend_zero
#check Hopf.Ambient.Latitude.smooth_extend
#print axioms Hopf.Ambient.Latitude.smooth_extend
#check Hopf.Ambient.Latitude.D_extend
#print axioms Hopf.Ambient.Latitude.D_extend
#check Hopf.Ambient.Latitude.global_prescription
#print axioms Hopf.Ambient.Latitude.global_prescription
