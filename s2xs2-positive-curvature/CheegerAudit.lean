import Hopf

/-!
# Cheeger parameters, plane coordinates and curvature on the tangent bundle
-/

#print Hopf.Ambient.Cheeger.Parametric.downMap
#print Hopf.Ambient.Cheeger.Parametric.primal
#print Hopf.Ambient.Cheeger.Parametric.euclidean
#print Hopf.Ambient.Cheeger.Parametric.metric
#print Hopf.Ambient.Cheeger.Parametric.upstairs
#print Hopf.Ambient.Cheeger.Parametric.projection
#print Hopf.Ambient.Cheeger.Parametric.horizontal
#print Hopf.Ambient.Cheeger.Parametric.radius
#print Hopf.Ambient.Cheeger.Parametric.stretch
#print Hopf.Ambient.Cheeger.Parametric.End3
#print Hopf.Ambient.Cheeger.Parametric.Rotation3
#print Hopf.Ambient.Cheeger.Parametric.turn
#print Hopf.Ambient.Cheeger.Parametric.infinitesimal
#print Hopf.Ambient.Cheeger.Parametric.angularPath
#print Hopf.Ambient.Cheeger.Parametric.actionDerivative
#print Hopf.Ambient.Cheeger.Parametric.rightLift
#print Hopf.Ambient.Cheeger.Parametric.centered
#print Hopf.Ambient.Cheeger.Parametric.Presentation
#print Hopf.Ambient.Cheeger.Parametric.remainder
#print Hopf.Ambient.Cheeger.Parametric.commutator
#print Hopf.Ambient.Cheeger.Parametric.SubmersionData
#print Hopf.Ambient.Cheeger.Parametric.bracket
#print Hopf.Ambient.Cheeger.Parametric.sphereMap
#print Hopf.Ambient.Cheeger.Parametric.lifted
#print Hopf.Ambient.Cheeger.Parametric.transport
#print Hopf.Ambient.Cheeger.Parametric.reference
#print Hopf.Ambient.Cheeger.Parametric.rotation
#print Hopf.Ambient.Cheeger.Parametric.correction
#print Hopf.Ambient.Cheeger.Parametric.Plane
#print Hopf.Ambient.Cheeger.Parametric.plane
#print Hopf.Ambient.Cheeger.Parametric.Flat
#print Hopf.Ambient.Cheeger.Parametric.curvatureNum
#print Hopf.Ambient.Cheeger.Parametric.value
#print Hopf.Ambient.Cheeger.Parametric.sectional
#print Hopf.Ambient.Cheeger.Parametric.F
#print Hopf.Ambient.Cheeger.Parametric.horizontalAreas
#print Hopf.Ambient.Cheeger.Parametric.germ
#print Hopf.Ambient.Cheeger.Parametric.hessian
#print Hopf.Ambient.Cheeger.Parametric.FlatHessian
#print Hopf.Ambient.Cheeger.Parametric.Probe
#print Hopf.Ambient.Cheeger.Parametric.calibrates
#print Hopf.Ambient.Cheeger.Parametric.rows
#print Hopf.Ambient.Cheeger.Parametric.minor
#print Hopf.Ambient.Cheeger.Parametric.normalize
#print Hopf.Ambient.Cheeger.Parametric.normalizedFrame
#print Hopf.Ambient.Cheeger.Parametric.slice
#print Hopf.Ambient.Cheeger.Parametric.inSlice
#print Hopf.Ambient.Cheeger.Parametric.sliceKernel
#print Hopf.Ambient.Cheeger.Parametric.flatSlice
#print Hopf.Ambient.Cheeger.Parametric.representative
#print Hopf.Ambient.Cheeger.Parametric.domain
#print Hopf.Ambient.Cheeger.Parametric.coordinates
#print Hopf.Ambient.Cheeger.Parametric.curvature
#print Hopf.Ambient.Cheeger.Parametric.chartHomeo
#print Hopf.Ambient.Cheeger.Parametric.chartCurvature
#print Hopf.Ambient.Cheeger.Parametric.sourceVelocity
#print Hopf.Ambient.Cheeger.Parametric.ProductChart
#print Hopf.Ambient.Cheeger.Parametric.basic
#print Hopf.Ambient.Cheeger.Parametric.basicBracket
#print Hopf.Ambient.Cheeger.Parametric.TangentBasis
#print Hopf.Ambient.Cheeger.Parametric.localPoint
#print Hopf.Ambient.Cheeger.Parametric.localCoordinates
#print Hopf.Ambient.Cheeger.Parametric.chartForm
#print Hopf.Ambient.Cheeger.Parametric.Equatorial
#print Hopf.Ambient.Cheeger.Parametric.equatorEquations
#print Hopf.Ambient.Cheeger.Parametric.PlaneCurve
#print Hopf.Ambient.Cheeger.Parametric.planeRate
#print Hopf.Ambient.Cheeger.Parametric.familySection
#print Hopf.Ambient.Cheeger.Parametric.EquatorHessian
#print Hopf.Ambient.Cheeger.Parametric.restrictMetric
#print Hopf.Ambient.Cheeger.Parametric.localSection
#print Hopf.Ambient.Cheeger.Parametric.SmoothCoordinates
#print Hopf.Ambient.Cheeger.Parametric.planeForm
#print Hopf.Ambient.Cheeger.Parametric.FlatPoint
#print Hopf.Ambient.Cheeger.Parametric.leftField
#print Hopf.Ambient.Cheeger.Parametric.rotMetric
#print Hopf.Ambient.Cheeger.Parametric.rotConnection
#print Hopf.Ambient.Cheeger.Parametric.throughSet
#print Hopf.Ambient.Cheeger.Parametric.fieldBracket
#print Hopf.Ambient.Cheeger.Parametric.sourceMap
#print Hopf.Ambient.Cheeger.Parametric.sourceInverse
#print Hopf.Ambient.Cheeger.Parametric.sourceDomain
#print Hopf.Ambient.Cheeger.Parametric.sourceRange
#print Hopf.Ambient.Cheeger.Parametric.actual
#print Hopf.Ambient.Cheeger.Parametric.physical
#print Hopf.Ambient.Cheeger.Parametric.MetricOnProduct
#print Hopf.Ambient.Cheeger.Parametric.reflect3
#print Hopf.Ambient.Cheeger.Parametric.reflect

#check Hopf.Ambient.Cheeger.Parametric.downMap_apply
#print axioms Hopf.Ambient.Cheeger.Parametric.downMap_apply
#check Hopf.Ambient.Cheeger.Parametric.metric_apply
#print axioms Hopf.Ambient.Cheeger.Parametric.metric_apply
#check Hopf.Ambient.Cheeger.Parametric.downMap_pair
#print axioms Hopf.Ambient.Cheeger.Parametric.downMap_pair
#check Hopf.Ambient.Cheeger.Parametric.downMap_pos
#print axioms Hopf.Ambient.Cheeger.Parametric.downMap_pos
#check Hopf.Ambient.Cheeger.Parametric.downMap_invertible
#print axioms Hopf.Ambient.Cheeger.Parametric.downMap_invertible
#check Hopf.Ambient.Cheeger.Parametric.primal_down
#print axioms Hopf.Ambient.Cheeger.Parametric.primal_down
#check Hopf.Ambient.Cheeger.Parametric.down_primal
#print axioms Hopf.Ambient.Cheeger.Parametric.down_primal
#check Hopf.Ambient.Cheeger.Parametric.metric_down
#print axioms Hopf.Ambient.Cheeger.Parametric.metric_down
#check Hopf.Ambient.Cheeger.Parametric.metric_symm
#print axioms Hopf.Ambient.Cheeger.Parametric.metric_symm
#check Hopf.Ambient.Cheeger.Parametric.metric_pos
#print axioms Hopf.Ambient.Cheeger.Parametric.metric_pos
#check Hopf.Ambient.Cheeger.Parametric.down_tangent
#print axioms Hopf.Ambient.Cheeger.Parametric.down_tangent
#check Hopf.Ambient.Cheeger.Parametric.primal_tangent
#print axioms Hopf.Ambient.Cheeger.Parametric.primal_tangent
#check Hopf.Ambient.Cheeger.Parametric.metric_zero
#print axioms Hopf.Ambient.Cheeger.Parametric.metric_zero
#check Hopf.Ambient.Cheeger.Parametric.smooth_moment
#print axioms Hopf.Ambient.Cheeger.Parametric.smooth_moment
#check Hopf.Ambient.Cheeger.Parametric.smooth_downMap
#print axioms Hopf.Ambient.Cheeger.Parametric.smooth_downMap
#check Hopf.Ambient.Cheeger.Parametric.smooth_primal
#print axioms Hopf.Ambient.Cheeger.Parametric.smooth_primal
#check Hopf.Ambient.Cheeger.Parametric.smooth_metric
#print axioms Hopf.Ambient.Cheeger.Parametric.smooth_metric
#check Hopf.Ambient.Cheeger.Parametric.projection_horizontal
#print axioms Hopf.Ambient.Cheeger.Parametric.projection_horizontal
#check Hopf.Ambient.Cheeger.Parametric.projection_kernel
#print axioms Hopf.Ambient.Cheeger.Parametric.projection_kernel
#check Hopf.Ambient.Cheeger.Parametric.upstairs_pos
#print axioms Hopf.Ambient.Cheeger.Parametric.upstairs_pos
#check Hopf.Ambient.Cheeger.Parametric.upstairs_vertical
#print axioms Hopf.Ambient.Cheeger.Parametric.upstairs_vertical
#check Hopf.Ambient.Cheeger.Parametric.horizontal_iff
#print axioms Hopf.Ambient.Cheeger.Parametric.horizontal_iff
#check Hopf.Ambient.Cheeger.Parametric.horizontal_unique
#print axioms Hopf.Ambient.Cheeger.Parametric.horizontal_unique
#check Hopf.Ambient.Cheeger.Parametric.horizontal_metric
#print axioms Hopf.Ambient.Cheeger.Parametric.horizontal_metric
#check Hopf.Ambient.Cheeger.Parametric.radius_sq
#print axioms Hopf.Ambient.Cheeger.Parametric.radius_sq
#check Hopf.Ambient.Cheeger.Parametric.radius_pos
#print axioms Hopf.Ambient.Cheeger.Parametric.radius_pos
#check Hopf.Ambient.Cheeger.Parametric.stretch_pair
#print axioms Hopf.Ambient.Cheeger.Parametric.stretch_pair
#check Hopf.Ambient.Cheeger.Parametric.stretch_vertical
#print axioms Hopf.Ambient.Cheeger.Parametric.stretch_vertical
#check Hopf.Ambient.Cheeger.Parametric.rotation_id
#print axioms Hopf.Ambient.Cheeger.Parametric.rotation_id
#check Hopf.Ambient.Cheeger.Parametric.rotation_comp
#print axioms Hopf.Ambient.Cheeger.Parametric.rotation_comp
#check Hopf.Ambient.Cheeger.Parametric.rotation_invertible
#print axioms Hopf.Ambient.Cheeger.Parametric.rotation_invertible
#check Hopf.Ambient.Cheeger.Parametric.rotation_right
#print axioms Hopf.Ambient.Cheeger.Parametric.rotation_right
#check Hopf.Ambient.Cheeger.Parametric.rotation_inverse
#print axioms Hopf.Ambient.Cheeger.Parametric.rotation_inverse
#check Hopf.Ambient.Cheeger.Parametric.turn_unit
#print axioms Hopf.Ambient.Cheeger.Parametric.turn_unit
#check Hopf.Ambient.Cheeger.Parametric.turn_tangent
#print axioms Hopf.Ambient.Cheeger.Parametric.turn_tangent
#check Hopf.Ambient.Cheeger.Parametric.turn_left
#print axioms Hopf.Ambient.Cheeger.Parametric.turn_left
#check Hopf.Ambient.Cheeger.Parametric.turn_right
#print axioms Hopf.Ambient.Cheeger.Parametric.turn_right
#check Hopf.Ambient.Cheeger.Parametric.turn_inner
#print axioms Hopf.Ambient.Cheeger.Parametric.turn_inner
#check Hopf.Ambient.Cheeger.Parametric.turn_orbit
#print axioms Hopf.Ambient.Cheeger.Parametric.turn_orbit
#check Hopf.Ambient.Cheeger.Parametric.turn_moment
#print axioms Hopf.Ambient.Cheeger.Parametric.turn_moment
#check Hopf.Ambient.Cheeger.Parametric.turn_metric
#print axioms Hopf.Ambient.Cheeger.Parametric.turn_metric
#check Hopf.Ambient.Cheeger.Parametric.action_derivative
#print axioms Hopf.Ambient.Cheeger.Parametric.action_derivative
#check Hopf.Ambient.Cheeger.Parametric.action_derivative_tangent
#print axioms Hopf.Ambient.Cheeger.Parametric.action_derivative_tangent
#check Hopf.Ambient.Cheeger.Parametric.kernel_action
#print axioms Hopf.Ambient.Cheeger.Parametric.kernel_action
#check Hopf.Ambient.Cheeger.Parametric.action_rightLift
#print axioms Hopf.Ambient.Cheeger.Parametric.action_rightLift
#check Hopf.Ambient.Cheeger.Parametric.rightLift_tangent
#print axioms Hopf.Ambient.Cheeger.Parametric.rightLift_tangent
#check Hopf.Ambient.Cheeger.Parametric.rightLift_horizontal
#print axioms Hopf.Ambient.Cheeger.Parametric.rightLift_horizontal
#check Hopf.Ambient.Cheeger.Parametric.rightLift_isometry
#print axioms Hopf.Ambient.Cheeger.Parametric.rightLift_isometry
#check Hopf.Ambient.Cheeger.Parametric.rightLift_unique
#print axioms Hopf.Ambient.Cheeger.Parametric.rightLift_unique
#check Hopf.Ambient.Cheeger.Parametric.left_translation
#print axioms Hopf.Ambient.Cheeger.Parametric.left_translation
#check Hopf.Ambient.Cheeger.Parametric.right_translation
#print axioms Hopf.Ambient.Cheeger.Parametric.right_translation
#check Hopf.Ambient.Cheeger.Parametric.fiber_action
#print axioms Hopf.Ambient.Cheeger.Parametric.fiber_action
#check Hopf.Ambient.Cheeger.Parametric.fiber_transitive
#print axioms Hopf.Ambient.Cheeger.Parametric.fiber_transitive
#check Hopf.Ambient.Cheeger.Parametric.fiber_isometry
#print axioms Hopf.Ambient.Cheeger.Parametric.fiber_isometry
#check Hopf.Ambient.Cheeger.Parametric.angular_realized
#print axioms Hopf.Ambient.Cheeger.Parametric.angular_realized
#check Hopf.Ambient.Cheeger.Parametric.infinitesimal_injective
#print axioms Hopf.Ambient.Cheeger.Parametric.infinitesimal_injective
#check Hopf.Ambient.Cheeger.Parametric.angular_velocity
#print axioms Hopf.Ambient.Cheeger.Parametric.angular_velocity
#check Hopf.Ambient.Cheeger.Parametric.centered_apply
#print axioms Hopf.Ambient.Cheeger.Parametric.centered_apply
#check Hopf.Ambient.Cheeger.Parametric.centered_symm
#print axioms Hopf.Ambient.Cheeger.Parametric.centered_symm
#check Hopf.Ambient.Cheeger.Parametric.centered_tangent
#print axioms Hopf.Ambient.Cheeger.Parametric.centered_tangent
#check Hopf.Ambient.Cheeger.Parametric.centered_zero
#print axioms Hopf.Ambient.Cheeger.Parametric.centered_zero
#check Hopf.Ambient.Cheeger.Parametric.centered_at
#print axioms Hopf.Ambient.Cheeger.Parametric.centered_at
#check Hopf.Ambient.Cheeger.Parametric.centered_pos
#print axioms Hopf.Ambient.Cheeger.Parametric.centered_pos
#check Hopf.Ambient.Cheeger.Parametric.smooth_centered
#print axioms Hopf.Ambient.Cheeger.Parametric.smooth_centered
#check Hopf.Ambient.Cheeger.Parametric.centered_smooth
#print axioms Hopf.Ambient.Cheeger.Parametric.centered_smooth
#check Hopf.Ambient.Cheeger.Parametric.centered_radial
#print axioms Hopf.Ambient.Cheeger.Parametric.centered_radial
#check Hopf.Ambient.Cheeger.Parametric.centered_connection
#print axioms Hopf.Ambient.Cheeger.Parametric.centered_connection
#check Hopf.Ambient.Cheeger.Parametric.Presentation.lower
#print axioms Hopf.Ambient.Cheeger.Parametric.Presentation.lower
#check Hopf.Ambient.Cheeger.Parametric.Presentation.symmetry
#print axioms Hopf.Ambient.Cheeger.Parametric.Presentation.symmetry
#check Hopf.Ambient.Cheeger.Parametric.Presentation.orthogonal
#print axioms Hopf.Ambient.Cheeger.Parametric.Presentation.orthogonal
#check Hopf.Ambient.Cheeger.Parametric.Presentation.gauss
#print axioms Hopf.Ambient.Cheeger.Parametric.Presentation.gauss
#check Hopf.Ambient.Cheeger.Parametric.radial_identification
#print axioms Hopf.Ambient.Cheeger.Parametric.radial_identification
#check Hopf.Ambient.Cheeger.Parametric.radial_areas
#print axioms Hopf.Ambient.Cheeger.Parametric.radial_areas
#check Hopf.Ambient.Cheeger.Parametric.SubmersionData.torsion
#print axioms Hopf.Ambient.Cheeger.Parametric.SubmersionData.torsion
#check Hopf.Ambient.Cheeger.Parametric.bracket_pair
#print axioms Hopf.Ambient.Cheeger.Parametric.bracket_pair
#check Hopf.Ambient.Cheeger.Parametric.oneill
#print axioms Hopf.Ambient.Cheeger.Parametric.oneill
#check Hopf.Ambient.Cheeger.Parametric.sphereMap_center
#print axioms Hopf.Ambient.Cheeger.Parametric.sphereMap_center
#check Hopf.Ambient.Cheeger.Parametric.lifted_center
#print axioms Hopf.Ambient.Cheeger.Parametric.lifted_center
#check Hopf.Ambient.Cheeger.Parametric.sphereMap_derivative
#print axioms Hopf.Ambient.Cheeger.Parametric.sphereMap_derivative
#check Hopf.Ambient.Cheeger.Parametric.sphereMap_tangent
#print axioms Hopf.Ambient.Cheeger.Parametric.sphereMap_tangent
#check Hopf.Ambient.Cheeger.Parametric.lifted_smooth
#print axioms Hopf.Ambient.Cheeger.Parametric.lifted_smooth
#check Hopf.Ambient.Cheeger.Parametric.submersion_data
#print axioms Hopf.Ambient.Cheeger.Parametric.submersion_data
#check Hopf.Ambient.Cheeger.Parametric.lifted_metric
#print axioms Hopf.Ambient.Cheeger.Parametric.lifted_metric
#check Hopf.Ambient.Cheeger.Parametric.presentation
#print axioms Hopf.Ambient.Cheeger.Parametric.presentation
#check Hopf.Ambient.Cheeger.Parametric.down_aligned
#print axioms Hopf.Ambient.Cheeger.Parametric.down_aligned
#check Hopf.Ambient.Cheeger.Parametric.primal_aligned
#print axioms Hopf.Ambient.Cheeger.Parametric.primal_aligned
#check Hopf.Ambient.Cheeger.Parametric.orbitAdj_torusVector
#print axioms Hopf.Ambient.Cheeger.Parametric.orbitAdj_torusVector
#check Hopf.Ambient.Cheeger.Parametric.down_torusVector
#print axioms Hopf.Ambient.Cheeger.Parametric.down_torusVector
#check Hopf.Ambient.Cheeger.Parametric.primal_torusVector
#print axioms Hopf.Ambient.Cheeger.Parametric.primal_torusVector
#check Hopf.Ambient.Cheeger.Parametric.primal_torusVector_sub
#print axioms Hopf.Ambient.Cheeger.Parametric.primal_torusVector_sub
#check Hopf.Ambient.Cheeger.Parametric.metric_torusVector
#print axioms Hopf.Ambient.Cheeger.Parametric.metric_torusVector
#check Hopf.Ambient.Cheeger.Parametric.metric_torus_entries
#print axioms Hopf.Ambient.Cheeger.Parametric.metric_torus_entries
#check Hopf.Ambient.Cheeger.Parametric.metric_normal_entries
#print axioms Hopf.Ambient.Cheeger.Parametric.metric_normal_entries
#check Hopf.Ambient.Cheeger.Parametric.metric_torus_normal
#print axioms Hopf.Ambient.Cheeger.Parametric.metric_torus_normal
#check Hopf.Ambient.Cheeger.Parametric.transport_inv
#print axioms Hopf.Ambient.Cheeger.Parametric.transport_inv
#check Hopf.Ambient.Cheeger.Parametric.transport_curve
#print axioms Hopf.Ambient.Cheeger.Parametric.transport_curve
#check Hopf.Ambient.Cheeger.Parametric.transport_speed
#print axioms Hopf.Ambient.Cheeger.Parametric.transport_speed
#check Hopf.Ambient.Cheeger.Parametric.primal_half
#print axioms Hopf.Ambient.Cheeger.Parametric.primal_half
#check Hopf.Ambient.Cheeger.Parametric.lift_transport
#print axioms Hopf.Ambient.Cheeger.Parametric.lift_transport
#check Hopf.Ambient.Cheeger.Parametric.transported_torus
#print axioms Hopf.Ambient.Cheeger.Parametric.transported_torus
#check Hopf.Ambient.Cheeger.Parametric.transported_velocity
#print axioms Hopf.Ambient.Cheeger.Parametric.transported_velocity
#check Hopf.Ambient.Cheeger.Parametric.reference_curve
#print axioms Hopf.Ambient.Cheeger.Parametric.reference_curve
#check Hopf.Ambient.Cheeger.Parametric.reference_flat
#print axioms Hopf.Ambient.Cheeger.Parametric.reference_flat
#check Hopf.Ambient.Cheeger.Parametric.reference_area_speed
#print axioms Hopf.Ambient.Cheeger.Parametric.reference_area_speed
#check Hopf.Ambient.Cheeger.Parametric.cross_homogeneous
#print axioms Hopf.Ambient.Cheeger.Parametric.cross_homogeneous
#check Hopf.Ambient.Cheeger.Parametric.crossSq_homogeneous
#print axioms Hopf.Ambient.Cheeger.Parametric.crossSq_homogeneous
#check Hopf.Ambient.Cheeger.Parametric.stretch_areas
#print axioms Hopf.Ambient.Cheeger.Parametric.stretch_areas
#check Hopf.Ambient.Cheeger.Parametric.stretch_defect
#print axioms Hopf.Ambient.Cheeger.Parametric.stretch_defect
#check Hopf.Ambient.Cheeger.Parametric.horizontal_reference
#print axioms Hopf.Ambient.Cheeger.Parametric.horizontal_reference
#check Hopf.Ambient.Cheeger.Parametric.areas_reference
#print axioms Hopf.Ambient.Cheeger.Parametric.areas_reference
#check Hopf.Ambient.Cheeger.Parametric.horizontal_zero
#print axioms Hopf.Ambient.Cheeger.Parametric.horizontal_zero
#check Hopf.Ambient.Cheeger.Parametric.angular_area
#print axioms Hopf.Ambient.Cheeger.Parametric.angular_area
#check Hopf.Ambient.Cheeger.Parametric.correction_nonneg
#print axioms Hopf.Ambient.Cheeger.Parametric.correction_nonneg
#check Hopf.Ambient.Cheeger.Parametric.vertical_pairing
#print axioms Hopf.Ambient.Cheeger.Parametric.vertical_pairing
#check Hopf.Ambient.Cheeger.Parametric.zero_correction
#print axioms Hopf.Ambient.Cheeger.Parametric.zero_correction
#check Hopf.Ambient.Cheeger.Parametric.generators_mem
#print axioms Hopf.Ambient.Cheeger.Parametric.generators_mem
#check Hopf.Ambient.Cheeger.Parametric.plane_eq_of_mem
#print axioms Hopf.Ambient.Cheeger.Parametric.plane_eq_of_mem
#check Hopf.Ambient.Cheeger.Parametric.plane_surjective
#print axioms Hopf.Ambient.Cheeger.Parametric.plane_surjective
#check Hopf.Ambient.Cheeger.Parametric.plane_eq_iff
#print axioms Hopf.Ambient.Cheeger.Parametric.plane_eq_iff
#check Hopf.Ambient.Cheeger.Parametric.flat_iff
#print axioms Hopf.Ambient.Cheeger.Parametric.flat_iff
#check Hopf.Ambient.Cheeger.Parametric.basisRate_mem_torusSpace
#print axioms Hopf.Ambient.Cheeger.Parametric.basisRate_mem_torusSpace
#check Hopf.Ambient.Cheeger.Parametric.exists_plane_form
#print axioms Hopf.Ambient.Cheeger.Parametric.exists_plane_form
#check Hopf.Ambient.Cheeger.Parametric.area_pos
#print axioms Hopf.Ambient.Cheeger.Parametric.area_pos
#check Hopf.Ambient.Cheeger.Parametric.same_plane
#print axioms Hopf.Ambient.Cheeger.Parametric.same_plane
#check Hopf.Ambient.Cheeger.Parametric.smooth_value
#print axioms Hopf.Ambient.Cheeger.Parametric.smooth_value
#check Hopf.Ambient.Cheeger.Parametric.smooth_F
#print axioms Hopf.Ambient.Cheeger.Parametric.smooth_F
#check Hopf.Ambient.Cheeger.Parametric.triple_estimate
#print axioms Hopf.Ambient.Cheeger.Parametric.triple_estimate
#check Hopf.Ambient.Cheeger.Parametric.curvature_formula
#print axioms Hopf.Ambient.Cheeger.Parametric.curvature_formula
#check Hopf.Ambient.Cheeger.Parametric.physical_areas
#print axioms Hopf.Ambient.Cheeger.Parametric.physical_areas
#check Hopf.Ambient.Cheeger.Parametric.curvature_nonneg
#print axioms Hopf.Ambient.Cheeger.Parametric.curvature_nonneg
#check Hopf.Ambient.Cheeger.Parametric.curvature_zero_iff
#print axioms Hopf.Ambient.Cheeger.Parametric.curvature_zero_iff
#check Hopf.Ambient.Cheeger.Parametric.reference_lower
#print axioms Hopf.Ambient.Cheeger.Parametric.reference_lower
#check Hopf.Ambient.Cheeger.Parametric.germ_at_frame
#print axioms Hopf.Ambient.Cheeger.Parametric.germ_at_frame
#check Hopf.Ambient.Cheeger.Parametric.smooth_germ
#print axioms Hopf.Ambient.Cheeger.Parametric.smooth_germ
#check Hopf.Ambient.Cheeger.Parametric.germ_critical
#print axioms Hopf.Ambient.Cheeger.Parametric.germ_critical
#check Hopf.Ambient.Cheeger.Parametric.hessian_symmetric
#print axioms Hopf.Ambient.Cheeger.Parametric.hessian_symmetric
#check Hopf.Ambient.Cheeger.Parametric.along_curve
#print axioms Hopf.Ambient.Cheeger.Parametric.along_curve
#check Hopf.Ambient.Cheeger.Parametric.hessian_flat_velocity
#print axioms Hopf.Ambient.Cheeger.Parametric.hessian_flat_velocity
#check Hopf.Ambient.Cheeger.Parametric.transverse_estimate
#print axioms Hopf.Ambient.Cheeger.Parametric.transverse_estimate
#check Hopf.Ambient.Cheeger.Parametric.hessian_positive
#print axioms Hopf.Ambient.Cheeger.Parametric.hessian_positive
#check Hopf.Ambient.Cheeger.Parametric.hessian_kernel
#print axioms Hopf.Ambient.Cheeger.Parametric.hessian_kernel
#check Hopf.Ambient.Cheeger.Parametric.hessian_nonneg
#print axioms Hopf.Ambient.Cheeger.Parametric.hessian_nonneg
#check Hopf.Ambient.Cheeger.Parametric.second_zero
#print axioms Hopf.Ambient.Cheeger.Parametric.second_zero
#check Hopf.Ambient.Cheeger.Parametric.flat_level
#print axioms Hopf.Ambient.Cheeger.Parametric.flat_level
#check Hopf.Ambient.Cheeger.Parametric.plane_hessian
#print axioms Hopf.Ambient.Cheeger.Parametric.plane_hessian
#check Hopf.Ambient.Cheeger.Parametric.plane_second
#print axioms Hopf.Ambient.Cheeger.Parametric.plane_second
#check Hopf.Ambient.Cheeger.Parametric.plane_second_invariant
#print axioms Hopf.Ambient.Cheeger.Parametric.plane_second_invariant
#check Hopf.Ambient.Cheeger.Parametric.exists_probe
#print axioms Hopf.Ambient.Cheeger.Parametric.exists_probe
#check Hopf.Ambient.Cheeger.Parametric.rows_apply
#print axioms Hopf.Ambient.Cheeger.Parametric.rows_apply
#check Hopf.Ambient.Cheeger.Parametric.rows_basis
#print axioms Hopf.Ambient.Cheeger.Parametric.rows_basis
#check Hopf.Ambient.Cheeger.Parametric.frame_kernel
#print axioms Hopf.Ambient.Cheeger.Parametric.frame_kernel
#check Hopf.Ambient.Cheeger.Parametric.slice_surjective
#print axioms Hopf.Ambient.Cheeger.Parametric.slice_surjective
#check Hopf.Ambient.Cheeger.Parametric.basis_disjoint_rows
#print axioms Hopf.Ambient.Cheeger.Parametric.basis_disjoint_rows
#check Hopf.Ambient.Cheeger.Parametric.slice_velocity
#print axioms Hopf.Ambient.Cheeger.Parametric.slice_velocity
#check Hopf.Ambient.Cheeger.Parametric.minor_smooth
#print axioms Hopf.Ambient.Cheeger.Parametric.minor_smooth
#check Hopf.Ambient.Cheeger.Parametric.normalize_smooth
#print axioms Hopf.Ambient.Cheeger.Parametric.normalize_smooth
#check Hopf.Ambient.Cheeger.Parametric.calibrated_minor
#print axioms Hopf.Ambient.Cheeger.Parametric.calibrated_minor
#check Hopf.Ambient.Cheeger.Parametric.calibrated_rows
#print axioms Hopf.Ambient.Cheeger.Parametric.calibrated_rows
#check Hopf.Ambient.Cheeger.Parametric.rows_identity
#print axioms Hopf.Ambient.Cheeger.Parametric.rows_identity
#check Hopf.Ambient.Cheeger.Parametric.normalize_fixed
#print axioms Hopf.Ambient.Cheeger.Parametric.normalize_fixed
#check Hopf.Ambient.Cheeger.Parametric.normalize_rows
#print axioms Hopf.Ambient.Cheeger.Parametric.normalize_rows
#check Hopf.Ambient.Cheeger.Parametric.rows_independent
#print axioms Hopf.Ambient.Cheeger.Parametric.rows_independent
#check Hopf.Ambient.Cheeger.Parametric.normalized_calibrates
#print axioms Hopf.Ambient.Cheeger.Parametric.normalized_calibrates
#check Hopf.Ambient.Cheeger.Parametric.normalized_same
#print axioms Hopf.Ambient.Cheeger.Parametric.normalized_same
#check Hopf.Ambient.Cheeger.Parametric.calibrated_unique
#print axioms Hopf.Ambient.Cheeger.Parametric.calibrated_unique
#check Hopf.Ambient.Cheeger.Parametric.minor_change
#print axioms Hopf.Ambient.Cheeger.Parametric.minor_change
#check Hopf.Ambient.Cheeger.Parametric.mem_slice
#print axioms Hopf.Ambient.Cheeger.Parametric.mem_slice
#check Hopf.Ambient.Cheeger.Parametric.regular_slice
#print axioms Hopf.Ambient.Cheeger.Parametric.regular_slice
#check Hopf.Ambient.Cheeger.Parametric.joint_level
#print axioms Hopf.Ambient.Cheeger.Parametric.joint_level
#check Hopf.Ambient.Cheeger.Parametric.slice_dimensions
#print axioms Hopf.Ambient.Cheeger.Parametric.slice_dimensions
#check Hopf.Ambient.Cheeger.Parametric.plane_rep
#print axioms Hopf.Ambient.Cheeger.Parametric.plane_rep
#check Hopf.Ambient.Cheeger.Parametric.plane_domain
#print axioms Hopf.Ambient.Cheeger.Parametric.plane_domain
#check Hopf.Ambient.Cheeger.Parametric.center_domain
#print axioms Hopf.Ambient.Cheeger.Parametric.center_domain
#check Hopf.Ambient.Cheeger.Parametric.domain_cover
#print axioms Hopf.Ambient.Cheeger.Parametric.domain_cover
#check Hopf.Ambient.Cheeger.Parametric.coordinates_frame
#print axioms Hopf.Ambient.Cheeger.Parametric.coordinates_frame
#check Hopf.Ambient.Cheeger.Parametric.coordinates_center
#print axioms Hopf.Ambient.Cheeger.Parametric.coordinates_center
#check Hopf.Ambient.Cheeger.Parametric.coordinates_spec
#print axioms Hopf.Ambient.Cheeger.Parametric.coordinates_spec
#check Hopf.Ambient.Cheeger.Parametric.coordinates_mem
#print axioms Hopf.Ambient.Cheeger.Parametric.coordinates_mem
#check Hopf.Ambient.Cheeger.Parametric.coordinates_recover
#print axioms Hopf.Ambient.Cheeger.Parametric.coordinates_recover
#check Hopf.Ambient.Cheeger.Parametric.coordinates_inj
#print axioms Hopf.Ambient.Cheeger.Parametric.coordinates_inj
#check Hopf.Ambient.Cheeger.Parametric.transition
#print axioms Hopf.Ambient.Cheeger.Parametric.transition
#check Hopf.Ambient.Cheeger.Parametric.curvature_plane
#print axioms Hopf.Ambient.Cheeger.Parametric.curvature_plane
#check Hopf.Ambient.Cheeger.Parametric.plane_nonneg
#print axioms Hopf.Ambient.Cheeger.Parametric.plane_nonneg
#check Hopf.Ambient.Cheeger.Parametric.plane_zero_iff
#print axioms Hopf.Ambient.Cheeger.Parametric.plane_zero_iff
#check Hopf.Ambient.Cheeger.Parametric.coordinates_flat
#print axioms Hopf.Ambient.Cheeger.Parametric.coordinates_flat
#check Hopf.Ambient.Cheeger.Parametric.columns_continuous
#print axioms Hopf.Ambient.Cheeger.Parametric.columns_continuous
#check Hopf.Ambient.Cheeger.Parametric.plane_quotient
#print axioms Hopf.Ambient.Cheeger.Parametric.plane_quotient
#check Hopf.Ambient.Cheeger.Parametric.plane_continuous
#print axioms Hopf.Ambient.Cheeger.Parametric.plane_continuous
#check Hopf.Ambient.Cheeger.Parametric.base_continuous
#print axioms Hopf.Ambient.Cheeger.Parametric.base_continuous
#check Hopf.Ambient.Cheeger.Parametric.plane_compact
#print axioms Hopf.Ambient.Cheeger.Parametric.plane_compact
#check Hopf.Ambient.Cheeger.Parametric.plane_open
#print axioms Hopf.Ambient.Cheeger.Parametric.plane_open
#check Hopf.Ambient.Cheeger.Parametric.common_probe
#print axioms Hopf.Ambient.Cheeger.Parametric.common_probe
#check Hopf.Ambient.Cheeger.Parametric.domain_open
#print axioms Hopf.Ambient.Cheeger.Parametric.domain_open
#check Hopf.Ambient.Cheeger.Parametric.coordinates_continuous
#print axioms Hopf.Ambient.Cheeger.Parametric.coordinates_continuous
#check Hopf.Ambient.Cheeger.Parametric.chartCurvature_eq
#print axioms Hopf.Ambient.Cheeger.Parametric.chartCurvature_eq
#check Hopf.Ambient.Cheeger.Parametric.chartCurvature_smooth
#print axioms Hopf.Ambient.Cheeger.Parametric.chartCurvature_smooth
#check Hopf.Ambient.Cheeger.Parametric.curvature_continuous
#print axioms Hopf.Ambient.Cheeger.Parametric.curvature_continuous
#check Hopf.Ambient.Cheeger.Parametric.angular_inverse
#print axioms Hopf.Ambient.Cheeger.Parametric.angular_inverse
#check Hopf.Ambient.Cheeger.Parametric.source_derivative
#print axioms Hopf.Ambient.Cheeger.Parametric.source_derivative
#check Hopf.Ambient.Cheeger.Parametric.source_projects
#print axioms Hopf.Ambient.Cheeger.Parametric.source_projects
#check Hopf.Ambient.Cheeger.Parametric.source_horizontal
#print axioms Hopf.Ambient.Cheeger.Parametric.source_horizontal
#check Hopf.Ambient.Cheeger.Parametric.source_vertical
#print axioms Hopf.Ambient.Cheeger.Parametric.source_vertical
#check Hopf.Ambient.Cheeger.Parametric.basic_smooth
#print axioms Hopf.Ambient.Cheeger.Parametric.basic_smooth
#check Hopf.Ambient.Cheeger.Parametric.bracket_chart
#print axioms Hopf.Ambient.Cheeger.Parametric.bracket_chart
#check Hopf.Ambient.Cheeger.Parametric.bracket_identity
#print axioms Hopf.Ambient.Cheeger.Parametric.bracket_identity
#check Hopf.Ambient.Cheeger.Parametric.tangent_basis
#print axioms Hopf.Ambient.Cheeger.Parametric.tangent_basis
#check Hopf.Ambient.Cheeger.Parametric.smooth_localPoint
#print axioms Hopf.Ambient.Cheeger.Parametric.smooth_localPoint
#check Hopf.Ambient.Cheeger.Parametric.smooth_localCoordinates
#print axioms Hopf.Ambient.Cheeger.Parametric.smooth_localCoordinates
#check Hopf.Ambient.Cheeger.Parametric.localPoint_unit
#print axioms Hopf.Ambient.Cheeger.Parametric.localPoint_unit
#check Hopf.Ambient.Cheeger.Parametric.localPoint_mem_patch
#print axioms Hopf.Ambient.Cheeger.Parametric.localPoint_mem_patch
#check Hopf.Ambient.Cheeger.Parametric.localPoint_zero
#print axioms Hopf.Ambient.Cheeger.Parametric.localPoint_zero
#check Hopf.Ambient.Cheeger.Parametric.localCoordinates_localPoint
#print axioms Hopf.Ambient.Cheeger.Parametric.localCoordinates_localPoint
#check Hopf.Ambient.Cheeger.Parametric.localCoordinates_center
#print axioms Hopf.Ambient.Cheeger.Parametric.localCoordinates_center
#check Hopf.Ambient.Cheeger.Parametric.localPoint_localCoordinates
#print axioms Hopf.Ambient.Cheeger.Parametric.localPoint_localCoordinates
#check Hopf.Ambient.Cheeger.Parametric.localPoint_fderiv_zero
#print axioms Hopf.Ambient.Cheeger.Parametric.localPoint_fderiv_zero
#check Hopf.Ambient.Cheeger.Parametric.smooth_transition
#print axioms Hopf.Ambient.Cheeger.Parametric.smooth_transition
#check Hopf.Ambient.Cheeger.Parametric.isOpen_transition_domain
#print axioms Hopf.Ambient.Cheeger.Parametric.isOpen_transition_domain
#check Hopf.Ambient.Cheeger.Parametric.localPoint_fderiv_leftInverse
#print axioms Hopf.Ambient.Cheeger.Parametric.localPoint_fderiv_leftInverse
#check Hopf.Ambient.Cheeger.Parametric.localPoint_fderiv_injective
#print axioms Hopf.Ambient.Cheeger.Parametric.localPoint_fderiv_injective
#check Hopf.Ambient.Cheeger.Parametric.localPoint_fderiv_tangent
#print axioms Hopf.Ambient.Cheeger.Parametric.localPoint_fderiv_tangent
#check Hopf.Ambient.Cheeger.Parametric.localPoint_fderiv_range
#print axioms Hopf.Ambient.Cheeger.Parametric.localPoint_fderiv_range
#check Hopf.Ambient.Cheeger.Parametric.chartForm_apply
#print axioms Hopf.Ambient.Cheeger.Parametric.chartForm_apply
#check Hopf.Ambient.Cheeger.Parametric.chartForm_positive
#print axioms Hopf.Ambient.Cheeger.Parametric.chartForm_positive
#check Hopf.Ambient.Cheeger.Parametric.chartForm_invertible
#print axioms Hopf.Ambient.Cheeger.Parametric.chartForm_invertible
#check Hopf.Ambient.Cheeger.Parametric.chartForm_symmetric
#print axioms Hopf.Ambient.Cheeger.Parametric.chartForm_symmetric
#check Hopf.Ambient.Cheeger.Parametric.chartForm_smooth
#print axioms Hopf.Ambient.Cheeger.Parametric.chartForm_smooth
#check Hopf.Ambient.Cheeger.Parametric.transition_fderiv
#print axioms Hopf.Ambient.Cheeger.Parametric.transition_fderiv
#check Hopf.Ambient.Cheeger.Parametric.transition_fderiv_invertible
#print axioms Hopf.Ambient.Cheeger.Parametric.transition_fderiv_invertible
#check Hopf.Ambient.Cheeger.Parametric.chartForm_transition
#print axioms Hopf.Ambient.Cheeger.Parametric.chartForm_transition
#check Hopf.Ambient.Cheeger.Parametric.complete_derivative
#print axioms Hopf.Ambient.Cheeger.Parametric.complete_derivative
#check Hopf.Ambient.Cheeger.Parametric.connection_change
#print axioms Hopf.Ambient.Cheeger.Parametric.connection_change
#check Hopf.Ambient.Cheeger.Parametric.riemann_change
#print axioms Hopf.Ambient.Cheeger.Parametric.riemann_change
#check Hopf.Ambient.Cheeger.Parametric.equatorial_iff
#print axioms Hopf.Ambient.Cheeger.Parametric.equatorial_iff
#check Hopf.Ambient.Cheeger.Parametric.equatorEquations_smooth
#print axioms Hopf.Ambient.Cheeger.Parametric.equatorEquations_smooth
#check Hopf.Ambient.Cheeger.Parametric.equatorEquations_fderiv
#print axioms Hopf.Ambient.Cheeger.Parametric.equatorEquations_fderiv
#check Hopf.Ambient.Cheeger.Parametric.equator_submersion
#print axioms Hopf.Ambient.Cheeger.Parametric.equator_submersion
#check Hopf.Ambient.Cheeger.Parametric.equator_kernel
#print axioms Hopf.Ambient.Cheeger.Parametric.equator_kernel
#check Hopf.Ambient.Cheeger.Parametric.equator_slice_dimension
#print axioms Hopf.Ambient.Cheeger.Parametric.equator_slice_dimension
#check Hopf.Ambient.Cheeger.Parametric.normalize_curve
#print axioms Hopf.Ambient.Cheeger.Parametric.normalize_curve
#check Hopf.Ambient.Cheeger.Parametric.slice_curves
#print axioms Hopf.Ambient.Cheeger.Parametric.slice_curves
#check Hopf.Ambient.Cheeger.Parametric.flat_slice_curves
#print axioms Hopf.Ambient.Cheeger.Parametric.flat_slice_curves
#check Hopf.Ambient.Cheeger.Parametric.plane_curve_of_frame
#print axioms Hopf.Ambient.Cheeger.Parametric.plane_curve_of_frame
#check Hopf.Ambient.Cheeger.Parametric.PlaneCurve.in_chart
#print axioms Hopf.Ambient.Cheeger.Parametric.PlaneCurve.in_chart
#check Hopf.Ambient.Cheeger.Parametric.normalized_curve
#print axioms Hopf.Ambient.Cheeger.Parametric.normalized_curve
#check Hopf.Ambient.Cheeger.Parametric.plane_curve_iff
#print axioms Hopf.Ambient.Cheeger.Parametric.plane_curve_iff
#check Hopf.Ambient.Cheeger.Parametric.planeRate_rows
#print axioms Hopf.Ambient.Cheeger.Parametric.planeRate_rows
#check Hopf.Ambient.Cheeger.Parametric.rate_of_frame
#print axioms Hopf.Ambient.Cheeger.Parametric.rate_of_frame
#check Hopf.Ambient.Cheeger.Parametric.lift_through
#print axioms Hopf.Ambient.Cheeger.Parametric.lift_through
#check Hopf.Ambient.Cheeger.Parametric.plane_velocities
#print axioms Hopf.Ambient.Cheeger.Parametric.plane_velocities
#check Hopf.Ambient.Cheeger.Parametric.zero_velocities
#print axioms Hopf.Ambient.Cheeger.Parametric.zero_velocities
#check Hopf.Ambient.Cheeger.Parametric.curvature_second
#print axioms Hopf.Ambient.Cheeger.Parametric.curvature_second
#check Hopf.Ambient.Cheeger.Parametric.curvature_kernel
#print axioms Hopf.Ambient.Cheeger.Parametric.curvature_kernel
#check Hopf.Ambient.Cheeger.Parametric.curvature_transverse
#print axioms Hopf.Ambient.Cheeger.Parametric.curvature_transverse
#check Hopf.Ambient.Cheeger.Parametric.family_section
#print axioms Hopf.Ambient.Cheeger.Parametric.family_section
#check Hopf.Ambient.Cheeger.Parametric.family_coordinates
#print axioms Hopf.Ambient.Cheeger.Parametric.family_coordinates
#check Hopf.Ambient.Cheeger.Parametric.family_smooth
#print axioms Hopf.Ambient.Cheeger.Parametric.family_smooth
#check Hopf.Ambient.Cheeger.Parametric.family_continuous
#print axioms Hopf.Ambient.Cheeger.Parametric.family_continuous
#check Hopf.Ambient.Cheeger.Parametric.minimum_planes
#print axioms Hopf.Ambient.Cheeger.Parametric.minimum_planes
#check Hopf.Ambient.Cheeger.Parametric.plane_theoremI
#print axioms Hopf.Ambient.Cheeger.Parametric.plane_theoremI
#check Hopf.Ambient.Cheeger.Parametric.plane_examples
#print axioms Hopf.Ambient.Cheeger.Parametric.plane_examples
#check Hopf.Ambient.Cheeger.Parametric.equator_rates
#print axioms Hopf.Ambient.Cheeger.Parametric.equator_rates
#check Hopf.Ambient.Cheeger.Parametric.height_rates
#print axioms Hopf.Ambient.Cheeger.Parametric.height_rates
#check Hopf.Ambient.Cheeger.Parametric.equator_hessian
#print axioms Hopf.Ambient.Cheeger.Parametric.equator_hessian
#check Hopf.Ambient.Cheeger.Parametric.plane_theoremII
#print axioms Hopf.Ambient.Cheeger.Parametric.plane_theoremII
#check Hopf.Ambient.Cheeger.Parametric.star_metric
#print axioms Hopf.Ambient.Cheeger.Parametric.star_metric
#check Hopf.Ambient.Cheeger.Parametric.star_centered
#print axioms Hopf.Ambient.Cheeger.Parametric.star_centered
#check Hopf.Ambient.Cheeger.Parametric.lower_smul
#print axioms Hopf.Ambient.Cheeger.Parametric.lower_smul
#check Hopf.Ambient.Cheeger.Parametric.gamma_smul
#print axioms Hopf.Ambient.Cheeger.Parametric.gamma_smul
#check Hopf.Ambient.Cheeger.Parametric.curvNum_smul
#print axioms Hopf.Ambient.Cheeger.Parametric.curvNum_smul
#check Hopf.Ambient.Cheeger.Parametric.areaSq_smul
#print axioms Hopf.Ambient.Cheeger.Parametric.areaSq_smul
#check Hopf.Ambient.Cheeger.Parametric.star_num
#print axioms Hopf.Ambient.Cheeger.Parametric.star_num
#check Hopf.Ambient.Cheeger.Parametric.F_half
#print axioms Hopf.Ambient.Cheeger.Parametric.F_half
#check Hopf.Ambient.Cheeger.Parametric.restrict_smooth
#print axioms Hopf.Ambient.Cheeger.Parametric.restrict_smooth
#check Hopf.Ambient.Cheeger.Parametric.restrict_gamma
#print axioms Hopf.Ambient.Cheeger.Parametric.restrict_gamma
#check Hopf.Ambient.Cheeger.Parametric.restrict_riemann
#print axioms Hopf.Ambient.Cheeger.Parametric.restrict_riemann
#check Hopf.Ambient.Cheeger.Parametric.restrict_section
#print axioms Hopf.Ambient.Cheeger.Parametric.restrict_section
#check Hopf.Ambient.Cheeger.Parametric.chart_derivative
#print axioms Hopf.Ambient.Cheeger.Parametric.chart_derivative
#check Hopf.Ambient.Cheeger.Parametric.straighten
#print axioms Hopf.Ambient.Cheeger.Parametric.straighten
#check Hopf.Ambient.Cheeger.Parametric.plane_coordinates
#print axioms Hopf.Ambient.Cheeger.Parametric.plane_coordinates
#check Hopf.Ambient.Cheeger.Parametric.flat_coordinates
#print axioms Hopf.Ambient.Cheeger.Parametric.flat_coordinates
#check Hopf.Ambient.Cheeger.Parametric.equator_level
#print axioms Hopf.Ambient.Cheeger.Parametric.equator_level
#check Hopf.Ambient.Cheeger.Parametric.equator_coordinates
#print axioms Hopf.Ambient.Cheeger.Parametric.equator_coordinates
#check Hopf.Ambient.Cheeger.Parametric.planeForm_kernel
#print axioms Hopf.Ambient.Cheeger.Parametric.planeForm_kernel
#check Hopf.Ambient.Cheeger.Parametric.planeForm_rank
#print axioms Hopf.Ambient.Cheeger.Parametric.planeForm_rank
#check Hopf.Ambient.Cheeger.Parametric.flat_point
#print axioms Hopf.Ambient.Cheeger.Parametric.flat_point
#check Hopf.Ambient.Cheeger.Parametric.proposition21
#print axioms Hopf.Ambient.Cheeger.Parametric.proposition21
#check Hopf.Ambient.Cheeger.Parametric.metric_in_chart
#print axioms Hopf.Ambient.Cheeger.Parametric.metric_in_chart
#check Hopf.Ambient.Cheeger.Parametric.family_in_chart
#print axioms Hopf.Ambient.Cheeger.Parametric.family_in_chart
#check Hopf.Ambient.Cheeger.Parametric.curvature_in_chart
#print axioms Hopf.Ambient.Cheeger.Parametric.curvature_in_chart
#check Hopf.Ambient.Cheeger.Parametric.family_in_center
#print axioms Hopf.Ambient.Cheeger.Parametric.family_in_center
#check Hopf.Ambient.Cheeger.Parametric.leftField_comp
#print axioms Hopf.Ambient.Cheeger.Parametric.leftField_comp
#check Hopf.Ambient.Cheeger.Parametric.leftField_fderiv
#print axioms Hopf.Ambient.Cheeger.Parametric.leftField_fderiv
#check Hopf.Ambient.Cheeger.Parametric.infinitesimal_commutator
#print axioms Hopf.Ambient.Cheeger.Parametric.infinitesimal_commutator
#check Hopf.Ambient.Cheeger.Parametric.leftField_bracket
#print axioms Hopf.Ambient.Cheeger.Parametric.leftField_bracket
#check Hopf.Ambient.Cheeger.Parametric.upstairs_rotMetric
#print axioms Hopf.Ambient.Cheeger.Parametric.upstairs_rotMetric
#check Hopf.Ambient.Cheeger.Parametric.rotMetric_symm
#print axioms Hopf.Ambient.Cheeger.Parametric.rotMetric_symm
#check Hopf.Ambient.Cheeger.Parametric.rotConnection_torsion
#print axioms Hopf.Ambient.Cheeger.Parametric.rotConnection_torsion
#check Hopf.Ambient.Cheeger.Parametric.rotConnection_metric
#print axioms Hopf.Ambient.Cheeger.Parametric.rotConnection_metric
#check Hopf.Ambient.Cheeger.Parametric.rotKoszul
#print axioms Hopf.Ambient.Cheeger.Parametric.rotKoszul
#check Hopf.Ambient.Cheeger.Parametric.rotConnection_koszul
#print axioms Hopf.Ambient.Cheeger.Parametric.rotConnection_koszul
#check Hopf.Ambient.Cheeger.Parametric.rotConnection_unique
#print axioms Hopf.Ambient.Cheeger.Parametric.rotConnection_unique
#check Hopf.Ambient.Cheeger.Parametric.rotConnection_curvature
#print axioms Hopf.Ambient.Cheeger.Parametric.rotConnection_curvature
#check Hopf.Ambient.Cheeger.Parametric.naturality
#print axioms Hopf.Ambient.Cheeger.Parametric.naturality
#check Hopf.Ambient.Cheeger.Parametric.fieldBracket_congr
#print axioms Hopf.Ambient.Cheeger.Parametric.fieldBracket_congr
#check Hopf.Ambient.Cheeger.Parametric.source_projects_position
#print axioms Hopf.Ambient.Cheeger.Parametric.source_projects_position
#check Hopf.Ambient.Cheeger.Parametric.source_maps
#print axioms Hopf.Ambient.Cheeger.Parametric.source_maps
#check Hopf.Ambient.Cheeger.Parametric.source_inverse_maps
#print axioms Hopf.Ambient.Cheeger.Parametric.source_inverse_maps
#check Hopf.Ambient.Cheeger.Parametric.source_left
#print axioms Hopf.Ambient.Cheeger.Parametric.source_left
#check Hopf.Ambient.Cheeger.Parametric.source_right
#print axioms Hopf.Ambient.Cheeger.Parametric.source_right
#check Hopf.Ambient.Cheeger.Parametric.source_smooth
#print axioms Hopf.Ambient.Cheeger.Parametric.source_smooth
#check Hopf.Ambient.Cheeger.Parametric.source_inverse_smooth
#print axioms Hopf.Ambient.Cheeger.Parametric.source_inverse_smooth
#check Hopf.Ambient.Cheeger.Parametric.smooth_action
#print axioms Hopf.Ambient.Cheeger.Parametric.smooth_action
#check Hopf.Ambient.Cheeger.Parametric.sphere_velocity
#print axioms Hopf.Ambient.Cheeger.Parametric.sphere_velocity
#check Hopf.Ambient.Cheeger.Parametric.sphere_realized
#print axioms Hopf.Ambient.Cheeger.Parametric.sphere_realized
#check Hopf.Ambient.Cheeger.Parametric.action_realized
#print axioms Hopf.Ambient.Cheeger.Parametric.action_realized
#check Hopf.Ambient.Cheeger.Parametric.all_action_velocities
#print axioms Hopf.Ambient.Cheeger.Parametric.all_action_velocities
#check Hopf.Ambient.Cheeger.Parametric.submersion
#print axioms Hopf.Ambient.Cheeger.Parametric.submersion
#check Hopf.Ambient.Cheeger.Parametric.basic_tangent
#print axioms Hopf.Ambient.Cheeger.Parametric.basic_tangent
#check Hopf.Ambient.Cheeger.Parametric.source_differential
#print axioms Hopf.Ambient.Cheeger.Parametric.source_differential
#check Hopf.Ambient.Cheeger.Parametric.physical_related
#print axioms Hopf.Ambient.Cheeger.Parametric.physical_related
#check Hopf.Ambient.Cheeger.Parametric.physical_smooth
#print axioms Hopf.Ambient.Cheeger.Parametric.physical_smooth
#check Hopf.Ambient.Cheeger.Parametric.physical_horizontal
#print axioms Hopf.Ambient.Cheeger.Parametric.physical_horizontal
#check Hopf.Ambient.Cheeger.Parametric.physical_bracket
#print axioms Hopf.Ambient.Cheeger.Parametric.physical_bracket
#check Hopf.Ambient.Cheeger.Parametric.vertical_bracket
#print axioms Hopf.Ambient.Cheeger.Parametric.vertical_bracket
#check Hopf.Ambient.Cheeger.Parametric.cheeger_metric
#print axioms Hopf.Ambient.Cheeger.Parametric.cheeger_metric
#check Hopf.Ambient.Cheeger.Parametric.rotation_metric
#print axioms Hopf.Ambient.Cheeger.Parametric.rotation_metric
#check Hopf.Ambient.Cheeger.Parametric.chart_connection
#print axioms Hopf.Ambient.Cheeger.Parametric.chart_connection
#check Hopf.Ambient.Cheeger.Parametric.chart_riemann
#print axioms Hopf.Ambient.Cheeger.Parametric.chart_riemann
#check Hopf.Ambient.Cheeger.Parametric.section_transition
#print axioms Hopf.Ambient.Cheeger.Parametric.section_transition
#check Hopf.Ambient.Cheeger.Parametric.recenter_section
#print axioms Hopf.Ambient.Cheeger.Parametric.recenter_section
#check Hopf.Ambient.Cheeger.Parametric.family_local
#print axioms Hopf.Ambient.Cheeger.Parametric.family_local
#check Hopf.Ambient.Cheeger.Parametric.cheeger_local
#print axioms Hopf.Ambient.Cheeger.Parametric.cheeger_local
#check Hopf.Ambient.Cheeger.Parametric.chart_generators
#print axioms Hopf.Ambient.Cheeger.Parametric.chart_generators
#check Hopf.Ambient.Cheeger.Parametric.reflect3_apply
#print axioms Hopf.Ambient.Cheeger.Parametric.reflect3_apply
#check Hopf.Ambient.Cheeger.Parametric.dot6_reflect
#print axioms Hopf.Ambient.Cheeger.Parametric.dot6_reflect
#check Hopf.Ambient.Cheeger.Parametric.reflect_involutive
#print axioms Hopf.Ambient.Cheeger.Parametric.reflect_involutive
#check Hopf.Ambient.Cheeger.Parametric.reflect_fixed_iff
#print axioms Hopf.Ambient.Cheeger.Parametric.reflect_fixed_iff
#check Hopf.Ambient.Cheeger.Parametric.reflect_unit_iff
#print axioms Hopf.Ambient.Cheeger.Parametric.reflect_unit_iff
#check Hopf.Ambient.Cheeger.Parametric.reflect_tangent_iff
#print axioms Hopf.Ambient.Cheeger.Parametric.reflect_tangent_iff
#check Hopf.Ambient.Cheeger.Parametric.downMap_reflect
#print axioms Hopf.Ambient.Cheeger.Parametric.downMap_reflect
#check Hopf.Ambient.Cheeger.Parametric.primal_reflect
#print axioms Hopf.Ambient.Cheeger.Parametric.primal_reflect
#check Hopf.Ambient.Cheeger.Parametric.metric_reflect
#print axioms Hopf.Ambient.Cheeger.Parametric.metric_reflect
#check Hopf.Ambient.Cheeger.Parametric.proj_reflect
#print axioms Hopf.Ambient.Cheeger.Parametric.proj_reflect
#check Hopf.Ambient.Cheeger.Parametric.chart_reflect
#print axioms Hopf.Ambient.Cheeger.Parametric.chart_reflect
#check Hopf.Ambient.Cheeger.Parametric.chart_aligned_iff
#print axioms Hopf.Ambient.Cheeger.Parametric.chart_aligned_iff
#check Hopf.Ambient.Cheeger.Parametric.velocity_reflect
#print axioms Hopf.Ambient.Cheeger.Parametric.velocity_reflect
#check Hopf.Ambient.Cheeger.Parametric.centered_reflect
#print axioms Hopf.Ambient.Cheeger.Parametric.centered_reflect
#check Hopf.Ambient.Cheeger.Parametric.centered_reflect_fixed
#print axioms Hopf.Ambient.Cheeger.Parametric.centered_reflect_fixed
#check Hopf.Ambient.Cheeger.Parametric.gamma_tangent_aligned
#print axioms Hopf.Ambient.Cheeger.Parametric.gamma_tangent_aligned
