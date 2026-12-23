import Hopf

/-!
# Comparison of the limiting metrics
-/

#print Hopf.Ambient.Cheeger.Parametric.Comparison.spin
#print Hopf.Ambient.Cheeger.Parametric.Comparison.Multiple
#print Hopf.Ambient.Cheeger.Parametric.Comparison.Diagonal
#print Hopf.Ambient.Cheeger.Parametric.Comparison.flow
#print Hopf.Ambient.Cheeger.Parametric.Comparison.shoot
#print Hopf.Ambient.Cheeger.Parametric.Comparison.MapPair
#print Hopf.Ambient.Cheeger.Parametric.Comparison.Controlled
#print Hopf.Ambient.Cheeger.Parametric.Comparison.LogAt
#print Hopf.Ambient.Cheeger.Parametric.Comparison.Piece
#print Hopf.Ambient.Cheeger.Parametric.Comparison.Trip
#print Hopf.Ambient.Cheeger.Parametric.Comparison.distance
#print Hopf.Ambient.Cheeger.Parametric.Comparison.Joined
#print Hopf.Ambient.Cheeger.Parametric.Comparison.Bounds
#print Hopf.Ambient.Cheeger.Parametric.Comparison.square
#print Hopf.Ambient.Cheeger.Parametric.Comparison.Near
#print Hopf.Ambient.Cheeger.Parametric.Comparison.angularLine
#print Hopf.Ambient.Cheeger.Parametric.Comparison.retract
#print Hopf.Ambient.Cheeger.Parametric.Comparison.Scales
#print Hopf.Ambient.Cheeger.Parametric.Comparison.Change
#print Hopf.Ambient.Cheeger.Parametric.Comparison.Pulls
#print Hopf.Ambient.Cheeger.Parametric.Comparison.Homothetic
#print Hopf.Ambient.Cheeger.Parametric.Comparison.Follows
#print Hopf.Ambient.Cheeger.Parametric.Comparison.Approx
#print Hopf.Ambient.Cheeger.Parametric.Comparison.Change.frame
#print Hopf.Ambient.Cheeger.Parametric.Comparison.markedLength
#print Hopf.Ambient.Cheeger.Parametric.Comparison.angularArea
#print Hopf.Ambient.Cheeger.Parametric.Comparison.markedRatio
#print Hopf.Ambient.Cheeger.Parametric.Comparison.torus
#print Hopf.Ambient.Cheeger.Parametric.Comparison.anglePeriods
#print Hopf.Ambient.Cheeger.Parametric.Comparison.ChartMap
#print Hopf.Ambient.Cheeger.Parametric.Comparison.ChartPull
#print Hopf.Ambient.Cheeger.Parametric.Comparison.UnitTangents
#print Hopf.Ambient.Cheeger.Parametric.Comparison.UniformBall
#print Hopf.Ambient.Cheeger.Parametric.Comparison.UniformLimit
#print Hopf.Ambient.Cheeger.Parametric.Comparison.unitTangentEval
#print Hopf.Ambient.Cheeger.Parametric.Comparison.metricUnitTangentEval
#print Hopf.Ambient.Cheeger.Parametric.Comparison.metricC0Topology

#check Hopf.Ambient.Cheeger.Parametric.Comparison.radial_pairing
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.radial_pairing
#check Hopf.Ambient.Cheeger.Parametric.Comparison.spin_zero
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.spin_zero
#check Hopf.Ambient.Cheeger.Parametric.Comparison.spin_smooth
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.spin_smooth
#check Hopf.Ambient.Cheeger.Parametric.Comparison.spin_deriv
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.spin_deriv
#check Hopf.Ambient.Cheeger.Parametric.Comparison.spin_deriv'
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.spin_deriv'
#check Hopf.Ambient.Cheeger.Parametric.Comparison.spin_smul
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.spin_smul
#check Hopf.Ambient.Cheeger.Parametric.Comparison.spin_add
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.spin_add
#check Hopf.Ambient.Cheeger.Parametric.Comparison.spin_axis
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.spin_axis
#check Hopf.Ambient.Cheeger.Parametric.Comparison.spin_rotation
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.spin_rotation
#check Hopf.Ambient.Cheeger.Parametric.Comparison.sphere_arcs
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.sphere_arcs
#check Hopf.Ambient.Cheeger.Parametric.Comparison.multiple_pos
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.multiple_pos
#check Hopf.Ambient.Cheeger.Parametric.Comparison.multiple_zero
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.multiple_zero
#check Hopf.Ambient.Cheeger.Parametric.Comparison.flow_zero
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.flow_zero
#check Hopf.Ambient.Cheeger.Parametric.Comparison.flow_smul
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.flow_smul
#check Hopf.Ambient.Cheeger.Parametric.Comparison.flow_smooth
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.flow_smooth
#check Hopf.Ambient.Cheeger.Parametric.Comparison.flow_inner
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.flow_inner
#check Hopf.Ambient.Cheeger.Parametric.Comparison.flow_dots
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.flow_dots
#check Hopf.Ambient.Cheeger.Parametric.Comparison.flow_unit
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.flow_unit
#check Hopf.Ambient.Cheeger.Parametric.Comparison.flow_moment
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.flow_moment
#check Hopf.Ambient.Cheeger.Parametric.Comparison.flow_position
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.flow_position
#check Hopf.Ambient.Cheeger.Parametric.Comparison.flow_acceleration
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.flow_acceleration
#check Hopf.Ambient.Cheeger.Parametric.Comparison.flow_initial
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.flow_initial
#check Hopf.Ambient.Cheeger.Parametric.Comparison.shoot_smooth
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.shoot_smooth
#check Hopf.Ambient.Cheeger.Parametric.Comparison.shoot_line
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.shoot_line
#check Hopf.Ambient.Cheeger.Parametric.Comparison.shoot_zero
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.shoot_zero
#check Hopf.Ambient.Cheeger.Parametric.Comparison.shoot_tangent
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.shoot_tangent
#check Hopf.Ambient.Cheeger.Parametric.Comparison.shoot_unit
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.shoot_unit
#check Hopf.Ambient.Cheeger.Parametric.Comparison.shoot_deriv_zero
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.shoot_deriv_zero
#check Hopf.Ambient.Cheeger.Parametric.Comparison.shoot_detects
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.shoot_detects
#check Hopf.Ambient.Cheeger.Parametric.Comparison.shoot_velocity
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.shoot_velocity
#check Hopf.Ambient.Cheeger.Parametric.Comparison.shoot_speed
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.shoot_speed
#check Hopf.Ambient.Cheeger.Parametric.Comparison.shoot_radial
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.shoot_radial
#check Hopf.Ambient.Cheeger.Parametric.Comparison.shoot_gauss
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.shoot_gauss
#check Hopf.Ambient.Cheeger.Parametric.Comparison.ascoli_uniformly
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.ascoli_uniformly
#check Hopf.Ambient.Cheeger.Parametric.Comparison.ascoli
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.ascoli
#check Hopf.Ambient.Cheeger.Parametric.Comparison.inverse_chart
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.inverse_chart
#check Hopf.Ambient.Cheeger.Parametric.Comparison.log_exists
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.log_exists
#check Hopf.Ambient.Cheeger.Parametric.Comparison.LogAt.zero
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.LogAt.zero
#check Hopf.Ambient.Cheeger.Parametric.Comparison.LogAt.diagonal
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.LogAt.diagonal
#check Hopf.Ambient.Cheeger.Parametric.Comparison.LogAt.tangent
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.LogAt.tangent
#check Hopf.Ambient.Cheeger.Parametric.Comparison.LogAt.center
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.LogAt.center
#check Hopf.Ambient.Cheeger.Parametric.Comparison.spin_circle
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.spin_circle
#check Hopf.Ambient.Cheeger.Parametric.Comparison.spin_cover
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.spin_cover
#check Hopf.Ambient.Cheeger.Parametric.Comparison.spin_period
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.spin_period
#check Hopf.Ambient.Cheeger.Parametric.Comparison.period_scale
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.period_scale
#check Hopf.Ambient.Cheeger.Parametric.Comparison.scaled_section
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.scaled_section
#check Hopf.Ambient.Cheeger.Parametric.Comparison.Trip.nonneg
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.Trip.nonneg
#check Hopf.Ambient.Cheeger.Parametric.Comparison.Trip.ends
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.Trip.ends
#check Hopf.Ambient.Cheeger.Parametric.Comparison.Trip.reverse
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.Trip.reverse
#check Hopf.Ambient.Cheeger.Parametric.Comparison.Trip.distance_le
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.Trip.distance_le
#check Hopf.Ambient.Cheeger.Parametric.Comparison.distance_nonneg
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.distance_nonneg
#check Hopf.Ambient.Cheeger.Parametric.Comparison.Joined.le_distance
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.Joined.le_distance
#check Hopf.Ambient.Cheeger.Parametric.Comparison.Joined.reverse
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.Joined.reverse
#check Hopf.Ambient.Cheeger.Parametric.Comparison.Joined.triangle
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.Joined.triangle
#check Hopf.Ambient.Cheeger.Parametric.Comparison.Joined.compare
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.Joined.compare
#check Hopf.Ambient.Cheeger.Parametric.Comparison.curve_tangent
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.curve_tangent
#check Hopf.Ambient.Cheeger.Parametric.Comparison.Bounds.motion
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.Bounds.motion
#check Hopf.Ambient.Cheeger.Parametric.Comparison.Bounds.chord
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.Bounds.chord
#check Hopf.Ambient.Cheeger.Parametric.Comparison.Bounds.paths
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.Bounds.paths
#check Hopf.Ambient.Cheeger.Parametric.Comparison.Bounds.joined
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.Bounds.joined
#check Hopf.Ambient.Cheeger.Parametric.Comparison.Bounds.dist_le
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.Bounds.dist_le
#check Hopf.Ambient.Cheeger.Parametric.Comparison.Bounds.distance_le
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.Bounds.distance_le
#check Hopf.Ambient.Cheeger.Parametric.Comparison.radial_triangle
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.radial_triangle
#check Hopf.Ambient.Cheeger.Parametric.Comparison.radial_length
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.radial_length
#check Hopf.Ambient.Cheeger.Parametric.Comparison.tangent_deriv
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.tangent_deriv
#check Hopf.Ambient.Cheeger.Parametric.Comparison.geodesic_piece
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.geodesic_piece
#check Hopf.Ambient.Cheeger.Parametric.Comparison.LogAt.squared_distance
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.LogAt.squared_distance
#check Hopf.Ambient.Cheeger.Parametric.Comparison.LogAt.smooth_square
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.LogAt.smooth_square
#check Hopf.Ambient.Cheeger.Parametric.Comparison.LogAt.smooth_fixed
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.LogAt.smooth_fixed
#check Hopf.Ambient.Cheeger.Parametric.Comparison.LogAt.center_derivative
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.LogAt.center_derivative
#check Hopf.Ambient.Cheeger.Parametric.Comparison.LogAt.separates
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.LogAt.separates
#check Hopf.Ambient.Cheeger.Parametric.Comparison.recover_by_tests
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.recover_by_tests
#check Hopf.Ambient.Cheeger.Parametric.Comparison.metric_bounds
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.metric_bounds
#check Hopf.Ambient.Cheeger.Parametric.Comparison.near_of_uniform
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.near_of_uniform
#check Hopf.Ambient.Cheeger.Parametric.Comparison.family_near
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.family_near
#check Hopf.Ambient.Cheeger.Parametric.Comparison.angular_tangent
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.angular_tangent
#check Hopf.Ambient.Cheeger.Parametric.Comparison.angular_zero
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.angular_zero
#check Hopf.Ambient.Cheeger.Parametric.Comparison.angular_smooth
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.angular_smooth
#check Hopf.Ambient.Cheeger.Parametric.Comparison.angular_deriv
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.angular_deriv
#check Hopf.Ambient.Cheeger.Parametric.Comparison.angular_shift
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.angular_shift
#check Hopf.Ambient.Cheeger.Parametric.Comparison.angular_valid
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.angular_valid
#check Hopf.Ambient.Cheeger.Parametric.Comparison.angular_shoot
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.angular_shoot
#check Hopf.Ambient.Cheeger.Parametric.Comparison.cheeger_bounds
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.cheeger_bounds
#check Hopf.Ambient.Cheeger.Parametric.Comparison.retract_fixed
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.retract_fixed
#check Hopf.Ambient.Cheeger.Parametric.Comparison.retract_smooth
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.retract_smooth
#check Hopf.Ambient.Cheeger.Parametric.Comparison.retract_unit
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.retract_unit
#check Hopf.Ambient.Cheeger.Parametric.Comparison.Controlled.continuous_retract
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.Controlled.continuous_retract
#check Hopf.Ambient.Cheeger.Parametric.Comparison.MapPair.swap
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.MapPair.swap
#check Hopf.Ambient.Cheeger.Parametric.Comparison.MapPair.extended
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.MapPair.extended
#check Hopf.Ambient.Cheeger.Parametric.Comparison.Scales.swap
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.Scales.swap
#check Hopf.Ambient.Cheeger.Parametric.Comparison.Scales.extended
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.Scales.extended
#check Hopf.Ambient.Cheeger.Parametric.Comparison.LogAt.square_near
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.LogAt.square_near
#check Hopf.Ambient.Cheeger.Parametric.Comparison.smooth_distance_map
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.smooth_distance_map
#check Hopf.Ambient.Cheeger.Parametric.Comparison.Change.swap
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.Change.swap
#check Hopf.Ambient.Cheeger.Parametric.Comparison.Change.map
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.Change.map
#check Hopf.Ambient.Cheeger.Parametric.Comparison.Change.left
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.Change.left
#check Hopf.Ambient.Cheeger.Parametric.Comparison.Change.inj
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.Change.inj
#check Hopf.Ambient.Cheeger.Parametric.Comparison.Change.differential
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.Change.differential
#check Hopf.Ambient.Cheeger.Parametric.Comparison.Change.tangent
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.Change.tangent
#check Hopf.Ambient.Cheeger.Parametric.Comparison.Change.cancel
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.Change.cancel
#check Hopf.Ambient.Cheeger.Parametric.Comparison.Pulls.swap
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.Pulls.swap
#check Hopf.Ambient.Cheeger.Parametric.Comparison.Homothetic.swap
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.Homothetic.swap
#check Hopf.Ambient.Cheeger.Parametric.Comparison.distance_speed
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.distance_speed
#check Hopf.Ambient.Cheeger.Parametric.Comparison.Scales.square_metric
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.Scales.square_metric
#check Hopf.Ambient.Cheeger.Parametric.Comparison.Scales.pulls
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.Scales.pulls
#check Hopf.Ambient.Cheeger.Parametric.Comparison.change_of_distance
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.change_of_distance
#check Hopf.Ambient.Cheeger.Parametric.Comparison.radial_line
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.radial_line
#check Hopf.Ambient.Cheeger.Parametric.Comparison.same_path
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.same_path
#check Hopf.Ambient.Cheeger.Parametric.Comparison.Bounds.tendsto_distance
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.Bounds.tendsto_distance
#check Hopf.Ambient.Cheeger.Parametric.Comparison.compact_comparison
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.compact_comparison
#check Hopf.Ambient.Cheeger.Parametric.Comparison.Change.reflect_plane
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.Change.reflect_plane
#check Hopf.Ambient.Cheeger.Parametric.Comparison.Change.chart
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.Change.chart
#check Hopf.Ambient.Cheeger.Parametric.Comparison.Pulls.curvature
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.Pulls.curvature
#check Hopf.Ambient.Cheeger.Parametric.Comparison.Pulls.multiple
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.Pulls.multiple
#check Hopf.Ambient.Cheeger.Parametric.Comparison.Pulls.diagonal
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.Pulls.diagonal
#check Hopf.Ambient.Cheeger.Parametric.Comparison.no_product_pullback
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.no_product_pullback
#check Hopf.Ambient.Cheeger.Parametric.Comparison.parameter_of_lines
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.parameter_of_lines
#check Hopf.Ambient.Cheeger.Parametric.Comparison.distortion
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.distortion
#check Hopf.Ambient.Cheeger.Parametric.Comparison.Homothetic.approx
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.Homothetic.approx
#check Hopf.Ambient.Cheeger.Parametric.Comparison.tolerance
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.tolerance
#check Hopf.Ambient.Cheeger.Parametric.Comparison.limiting_homothety
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.limiting_homothety
#check Hopf.Ambient.Cheeger.Parametric.Comparison.markedLength_metric
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.markedLength_metric
#check Hopf.Ambient.Cheeger.Parametric.Comparison.angular_areaSq
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.angular_areaSq
#check Hopf.Ambient.Cheeger.Parametric.Comparison.angularArea_metric
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.angularArea_metric
#check Hopf.Ambient.Cheeger.Parametric.Comparison.marked_ratio
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.marked_ratio
#check Hopf.Ambient.Cheeger.Parametric.Comparison.ratio_injOn
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.ratio_injOn
#check Hopf.Ambient.Cheeger.Parametric.Comparison.marked_ratio_eq_iff
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.marked_ratio_eq_iff
#check Hopf.Ambient.Cheeger.Parametric.Comparison.marked_ratio_half
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.marked_ratio_half
#check Hopf.Ambient.Cheeger.Parametric.Comparison.marked_ratio_one
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.marked_ratio_one
#check Hopf.Ambient.Cheeger.Parametric.Comparison.shoot_distance
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.shoot_distance
#check Hopf.Ambient.Cheeger.Parametric.Comparison.shoot_rate_zero
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.shoot_rate_zero
#check Hopf.Ambient.Cheeger.Parametric.Comparison.Scales.radial_data
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.Scales.radial_data
#check Hopf.Ambient.Cheeger.Parametric.Comparison.radial_rigidity
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.radial_rigidity
#check Hopf.Ambient.Cheeger.Parametric.Comparison.Near.distance_compare
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.Near.distance_compare
#check Hopf.Ambient.Cheeger.Parametric.Comparison.distance_continuity
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.distance_continuity
#check Hopf.Ambient.Cheeger.Parametric.Comparison.Scales.radial
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.Scales.radial
#check Hopf.Ambient.Cheeger.Parametric.Comparison.angular_follows
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.angular_follows
#check Hopf.Ambient.Cheeger.Parametric.Comparison.Scales.carries
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.Scales.carries
#check Hopf.Ambient.Cheeger.Parametric.Comparison.Scales.lines
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.Scales.lines
#check Hopf.Ambient.Cheeger.Parametric.Comparison.Pulls.axes
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.Pulls.axes
#check Hopf.Ambient.Cheeger.Parametric.Comparison.Pulls.scales
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.Pulls.scales
#check Hopf.Ambient.Cheeger.Parametric.Comparison.Scales.parameter_at
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.Scales.parameter_at
#check Hopf.Ambient.Cheeger.Parametric.Comparison.Scales.parameter
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.Scales.parameter
#check Hopf.Ambient.Cheeger.Parametric.Comparison.parameter_of_homothety
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.parameter_of_homothety
#check Hopf.Ambient.Cheeger.Parametric.Comparison.torus_cover
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.torus_cover
#check Hopf.Ambient.Cheeger.Parametric.Comparison.torus_range
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.torus_range
#check Hopf.Ambient.Cheeger.Parametric.Comparison.torus_return_iff
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.torus_return_iff
#check Hopf.Ambient.Cheeger.Parametric.Comparison.torus_period_lattice
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.torus_period_lattice
#check Hopf.Ambient.Cheeger.Parametric.Comparison.marked_bases_mem
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.marked_bases_mem
#check Hopf.Ambient.Cheeger.Parametric.Comparison.diagonal_circle_eq
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.diagonal_circle_eq
#check Hopf.Ambient.Cheeger.Parametric.Comparison.antidiagonal_circle_eq
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.antidiagonal_circle_eq
#check Hopf.Ambient.Cheeger.Parametric.Comparison.torus_diagonal
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.torus_diagonal
#check Hopf.Ambient.Cheeger.Parametric.Comparison.common_speed_periods
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.common_speed_periods
#check Hopf.Ambient.Cheeger.Parametric.Comparison.common_speed_primitive_period
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.common_speed_primitive_period
#check Hopf.Ambient.Cheeger.Parametric.Comparison.marked_circle_periods
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.marked_circle_periods
#check Hopf.Ambient.Cheeger.Parametric.Comparison.angular_range_connected
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.angular_range_connected
#check Hopf.Ambient.Cheeger.Parametric.Comparison.chartMap_iff_coordinates
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.chartMap_iff_coordinates
#check Hopf.Ambient.Cheeger.Parametric.Comparison.ChartMap.smooth_retract
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.ChartMap.smooth_retract
#check Hopf.Ambient.Cheeger.Parametric.Comparison.Change.chartMap
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.Change.chartMap
#check Hopf.Ambient.Cheeger.Parametric.Comparison.ChartPull.pulls_retract
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.ChartPull.pulls_retract
#check Hopf.Ambient.Cheeger.Parametric.Comparison.homothetic_iff_chart
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.homothetic_iff_chart
#check Hopf.Ambient.Cheeger.Parametric.Comparison.Pulls.marked_torus
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.Pulls.marked_torus
#check Hopf.Ambient.Cheeger.Parametric.Comparison.Pulls.invariant
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.Pulls.invariant
#check Hopf.Ambient.Cheeger.Parametric.Comparison.parameter_scaled
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.parameter_scaled
#check Hopf.Ambient.Cheeger.Parametric.Comparison.background_iff
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.background_iff
#check Hopf.Ambient.Cheeger.Parametric.Comparison.separate
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.separate
#check Hopf.Ambient.Cheeger.Parametric.Comparison.family_separation
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.family_separation
#check Hopf.Ambient.Cheeger.Parametric.Comparison.compact_unitTangents
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.compact_unitTangents
#check Hopf.Ambient.Cheeger.Parametric.Comparison.uniformLimit_iff
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.uniformLimit_iff
#check Hopf.Ambient.Cheeger.Parametric.Comparison.continuousOn_unitTangentEval
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.continuousOn_unitTangentEval
#check Hopf.Ambient.Cheeger.Parametric.Comparison.uniformBall_iff_dist_lt
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.uniformBall_iff_dist_lt
#check Hopf.Ambient.Cheeger.Parametric.Comparison.isOpen_uniformBall
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.isOpen_uniformBall
#check Hopf.Ambient.Cheeger.Parametric.Comparison.uniformBall_mem_nhds
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.uniformBall_mem_nhds
#check Hopf.Ambient.Cheeger.Parametric.Comparison.LogAt.four_centers
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.LogAt.four_centers
#check Hopf.Ambient.Cheeger.Parametric.Comparison.family_limit
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.family_limit
#check Hopf.Ambient.Cheeger.Parametric.Comparison.proposition71
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.proposition71
#check Hopf.Ambient.Cheeger.Parametric.Comparison.scaled_metric
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.scaled_metric
#check Hopf.Ambient.Cheeger.Parametric.Comparison.proposition71_charts
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.proposition71_charts
#check Hopf.Ambient.Cheeger.Parametric.Comparison.independent_family
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.independent_family
#check Hopf.Ambient.Cheeger.Parametric.Comparison.round_product
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.round_product
#check Hopf.Ambient.Cheeger.Parametric.Comparison.two_backgrounds
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.two_backgrounds
#check Hopf.Ambient.Cheeger.Parametric.Comparison.independent_parameters
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.independent_parameters
