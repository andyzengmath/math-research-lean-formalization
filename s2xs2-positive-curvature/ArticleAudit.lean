import Hopf

/-!
# The rotation-commutator paper on the standard sphere product
-/

#print Hopf.Ambient.g
#print Hopf.Ambient.gForm
#print Hopf.Ambient.Rationality.Input
#print Hopf.Ambient.unitSphereProduct
#print Hopf.Ambient.tangentAt
#print Hopf.Ambient.Cheeger.Parametric.Plane
#print Hopf.Ambient.Frame
#print Hopf.Ambient.Admissible
#print Hopf.Ambient.Deformation.FlatGeodesic
#print Hopf.Ambient.Cheeger.Parametric.EquatorHessian
#print Hopf.Ambient.Cheeger.Parametric.familySection
#print Hopf.Ambient.Cheeger.Parametric.localSection
#print Hopf.Ambient.Cheeger.Parametric.MetricOnProduct
#print Hopf.Ambient.Cheeger.Parametric.chartForm
#print Hopf.Ambient.Normal.gamma4
#print Hopf.Ambient.Normal.riemann
#print Hopf.Ambient.Normal.gram
#print Hopf.Ambient.Normal.sym
#print Hopf.Ambient.Reduction.ProfileLaw
#print Hopf.Ambient.Reduction.Recovered
#print Hopf.Ambient.Reduction.sixSquares
#print Hopf.Tube.hess
#print Hopf.Ambient.E
#print Hopf.Ambient.Form
#print Hopf.Ambient.Normal.Space
#print Hopf.Ambient.Normal.Tensor
#print Hopf.Ambient.Eu
#print Hopf.Ambient.Ev
#print Hopf.Ambient.Cheeger.aligned

#print Hopf.Ambient.Cheeger.Parametric.Comparison.torusAngles
#print Hopf.Ambient.Cheeger.Parametric.Comparison.markedLengthIntegral
#print Hopf.Ambient.Cheeger.Parametric.Comparison.angularAreaIntegral
#print Hopf.Ambient.Article.PositiveChart
#print Hopf.Ambient.Article.PositiveMetric
#print Hopf.Ambient.Article.AngularPeriodic
#print Hopf.Ambient.Article.Var
#print Hopf.Ambient.Article.assignment
#print Hopf.Ambient.Article.denominatorPolynomial
#print Hopf.Ambient.Article.minimum
#print Hopf.Ambient.Article.Sharp
#print Hopf.Ambient.Article.SixDirections
#print Hopf.Ambient.Article.FirstStage
#print Hopf.Ambient.Article.Interval
#print Hopf.Ambient.Article.R2
#print Hopf.Ambient.Article.R3
#print Hopf.Ambient.Article.Sphere2
#print Hopf.Ambient.Article.triple
#print Hopf.Ambient.Article.readPoint
#print Hopf.Ambient.Article.sphereFrame
#print Hopf.Ambient.Article.ProductSphere
#print Hopf.Ambient.Article.readProduct
#print Hopf.Ambient.Article.Coordinates
#print Hopf.Ambient.Article.standardChart
#print Hopf.Ambient.Article.standardPullback
#print Hopf.Ambient.Article.StandardPositive
#print Hopf.Ambient.Article.sectionValues
#print Hopf.Ambient.Article.planeShearBy
#print Hopf.Ambient.Article.planeShear
#print Hopf.Ambient.Article.planeUnshear
#print Hopf.Ambient.Article.planeShearEquiv
#print Hopf.Ambient.Article.SmoothPlaneFamily
#print Hopf.Ambient.Article.SmoothPlaneMap
#print Hopf.Ambient.Article.planeShearHomeomorph
#print Hopf.Ambient.Article.diskColumns
#print Hopf.Ambient.Article.linearDisk
#print Hopf.Ambient.Article.quadraticDisk
#print Hopf.Ambient.Article.tilt
#print Hopf.Ambient.Article.sharpValue
#print Hopf.Ambient.Article.firstTerm
#print Hopf.Ambient.Article.secondTerm
#print Hopf.Ambient.Article.rotationResiduals

#check Hopf.Ambient.Cheeger.Parametric.Comparison.Pulls.marked_circle_permutation
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.Pulls.marked_circle_permutation
#check Hopf.Ambient.Cheeger.Parametric.Comparison.torusAngles_partials
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.torusAngles_partials
#check Hopf.Ambient.Cheeger.Parametric.Comparison.markedLengthIntegral_eq
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.markedLengthIntegral_eq
#check Hopf.Ambient.Cheeger.Parametric.Comparison.angularAreaIntegral_eq
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.angularAreaIntegral_eq
#check Hopf.Ambient.Cheeger.Parametric.Comparison.torus_coordinate_integrals
#print axioms Hopf.Ambient.Cheeger.Parametric.Comparison.torus_coordinate_integrals
#check Hopf.Ambient.Article.chart_frame
#print axioms Hopf.Ambient.Article.chart_frame
#check Hopf.Ambient.Article.positive_of_planes
#print axioms Hopf.Ambient.Article.positive_of_planes
#check Hopf.Ambient.Article.integral_angularCurl
#print axioms Hopf.Ambient.Article.integral_angularCurl
#check Hopf.Ambient.Article.integral_firstVariation_angularCurl
#print axioms Hopf.Ambient.Article.integral_firstVariation_angularCurl
#check Hopf.Ambient.Article.integral_firstVariation_curlQ
#print axioms Hopf.Ambient.Article.integral_firstVariation_curlQ
#check Hopf.Ambient.Article.punctured
#print axioms Hopf.Ambient.Article.punctured
#check Hopf.Ambient.Article.basis_of_frame
#print axioms Hopf.Ambient.Article.basis_of_frame
#check Hopf.Ambient.Article.variable_count
#print axioms Hopf.Ambient.Article.variable_count
#check Hopf.Ambient.Article.aeval_denominatorPolynomial
#print axioms Hopf.Ambient.Article.aeval_denominatorPolynomial
#check Hopf.Ambient.Article.denominator_power_lower_bound
#print axioms Hopf.Ambient.Article.denominator_power_lower_bound
#check Hopf.Ambient.Article.regular_polynomial
#print axioms Hopf.Ambient.Article.regular_polynomial
#check Hopf.Ambient.Article.g_polynomial
#print axioms Hopf.Ambient.Article.g_polynomial
#check Hopf.Ambient.Article.sharp_window
#print axioms Hopf.Ambient.Article.sharp_window
#check Hopf.Ambient.Article.first_stage
#print axioms Hopf.Ambient.Article.first_stage
#check Hopf.Ambient.Article.common_interval
#print axioms Hopf.Ambient.Article.common_interval
#check Hopf.Ambient.Article.Interval.uniform
#print axioms Hopf.Ambient.Article.Interval.uniform
#check Hopf.Ambient.Article.Interval.power
#print axioms Hopf.Ambient.Article.Interval.power
#check Hopf.Ambient.Article.Interval.examples
#print axioms Hopf.Ambient.Article.Interval.examples
#check Hopf.Ambient.Article.positive_product
#print axioms Hopf.Ambient.Article.positive_product
#check Hopf.Ambient.Article.triple_pair
#print axioms Hopf.Ambient.Article.triple_pair
#check Hopf.Ambient.Article.readPoint_unit
#print axioms Hopf.Ambient.Article.readPoint_unit
#check Hopf.Ambient.Article.sphereFrame_injective
#print axioms Hopf.Ambient.Article.sphereFrame_injective
#check Hopf.Ambient.Article.sphereFrame_tangent
#print axioms Hopf.Ambient.Article.sphereFrame_tangent
#check Hopf.Ambient.Article.sphere_chart
#print axioms Hopf.Ambient.Article.sphere_chart
#check Hopf.Ambient.Article.smooth_product
#print axioms Hopf.Ambient.Article.smooth_product
#check Hopf.Ambient.Article.readProduct_unit
#print axioms Hopf.Ambient.Article.readProduct_unit
#check Hopf.Ambient.Article.readProduct_bijective
#print axioms Hopf.Ambient.Article.readProduct_bijective
#check Hopf.Ambient.Article.coordinates_exist
#print axioms Hopf.Ambient.Article.coordinates_exist
#check Hopf.Ambient.Article.product_target
#print axioms Hopf.Ambient.Article.product_target
#check Hopf.Ambient.Article.product_chart
#print axioms Hopf.Ambient.Article.product_chart
#check Hopf.Ambient.Article.standardPullback_eq
#print axioms Hopf.Ambient.Article.standardPullback_eq
#check Hopf.Ambient.Article.PositiveMetric.standard
#print axioms Hopf.Ambient.Article.PositiveMetric.standard
#check Hopf.Ambient.Article.positive_sphere_product
#print axioms Hopf.Ambient.Article.positive_sphere_product
#check Hopf.Ambient.Article.sectionValues_eq
#print axioms Hopf.Ambient.Article.sectionValues_eq
#check Hopf.Ambient.Article.Sharp.standard
#print axioms Hopf.Ambient.Article.Sharp.standard
#check Hopf.Ambient.Article.shearDen_ne
#print axioms Hopf.Ambient.Article.shearDen_ne
#check Hopf.Ambient.Article.inverseShearDen_ne
#print axioms Hopf.Ambient.Article.inverseShearDen_ne
#check Hopf.Ambient.Article.planeShearBy_frame
#print axioms Hopf.Ambient.Article.planeShearBy_frame
#check Hopf.Ambient.Article.planeShear_frame
#print axioms Hopf.Ambient.Article.planeShear_frame
#check Hopf.Ambient.Article.planeShear_base
#print axioms Hopf.Ambient.Article.planeShear_base
#check Hopf.Ambient.Article.shear_mem_planeShear_iff
#print axioms Hopf.Ambient.Article.shear_mem_planeShear_iff
#check Hopf.Ambient.Article.planeUnshear_frame
#print axioms Hopf.Ambient.Article.planeUnshear_frame
#check Hopf.Ambient.Article.planeShear_jointly_smooth
#print axioms Hopf.Ambient.Article.planeShear_jointly_smooth
#check Hopf.Ambient.Article.planeUnshear_jointly_smooth
#print axioms Hopf.Ambient.Article.planeUnshear_jointly_smooth
#check Hopf.Ambient.Article.SmoothPlaneFamily.smoothMap
#print axioms Hopf.Ambient.Article.SmoothPlaneFamily.smoothMap
#check Hopf.Ambient.Article.planeShear_diffeomorphism
#print axioms Hopf.Ambient.Article.planeShear_diffeomorphism
#check Hopf.Ambient.Article.SmoothPlaneMap.continuous
#print axioms Hopf.Ambient.Article.SmoothPlaneMap.continuous
#check Hopf.Ambient.Article.shear_coefficients
#print axioms Hopf.Ambient.Article.shear_coefficients
#check Hopf.Ambient.Article.diskColumns_zero
#print axioms Hopf.Ambient.Article.diskColumns_zero
#check Hopf.Ambient.Article.diskColumns_smooth
#print axioms Hopf.Ambient.Article.diskColumns_smooth
#check Hopf.Ambient.Article.disk_smooth
#print axioms Hopf.Ambient.Article.disk_smooth
#check Hopf.Ambient.Article.absorb_recentered
#print axioms Hopf.Ambient.Article.absorb_recentered
#check Hopf.Ambient.Article.recentered_error_le
#print axioms Hopf.Ambient.Article.recentered_error_le
#check Hopf.Ambient.Article.diskColumns_deriv
#print axioms Hopf.Ambient.Article.diskColumns_deriv
#check Hopf.Ambient.Article.disk_jets
#print axioms Hopf.Ambient.Article.disk_jets
#check Hopf.Ambient.Article.combine_disk
#print axioms Hopf.Ambient.Article.combine_disk
#check Hopf.Ambient.Article.tilt_sq
#print axioms Hopf.Ambient.Article.tilt_sq
#check Hopf.Ambient.Article.tilt_near
#print axioms Hopf.Ambient.Article.tilt_near
#check Hopf.Ambient.Article.compact_marked
#print axioms Hopf.Ambient.Article.compact_marked
#check Hopf.Ambient.Article.disk_values
#print axioms Hopf.Ambient.Article.disk_values
#check Hopf.Ambient.Article.center_control
#print axioms Hopf.Ambient.Article.center_control
#check Hopf.Ambient.Article.vertical_estimate
#print axioms Hopf.Ambient.Article.vertical_estimate
#check Hopf.Ambient.Article.spatial_coefficients
#print axioms Hopf.Ambient.Article.spatial_coefficients
#check Hopf.Ambient.Article.sharp_curve
#print axioms Hopf.Ambient.Article.sharp_curve
#check Hopf.Ambient.Article.sharp_terms
#print axioms Hopf.Ambient.Article.sharp_terms
#check Hopf.Ambient.Article.sharp_expansion
#print axioms Hopf.Ambient.Article.sharp_expansion
#check Hopf.Ambient.Article.recentered_bounds
#print axioms Hopf.Ambient.Article.recentered_bounds
#check Hopf.Ambient.Article.recentered_lower
#print axioms Hopf.Ambient.Article.recentered_lower
#check Hopf.Ambient.Article.rotationResiduals_matrix
#print axioms Hopf.Ambient.Article.rotationResiduals_matrix
#check Hopf.Ambient.Article.rotationResiduals_transport
#print axioms Hopf.Ambient.Article.rotationResiduals_transport
#check Hopf.Ambient.Article.near_equator
#print axioms Hopf.Ambient.Article.near_equator
#check Hopf.Ambient.Article.tube_lower
#print axioms Hopf.Ambient.Article.tube_lower
#check Hopf.Ambient.Article.exterior_gap
#print axioms Hopf.Ambient.Article.exterior_gap
#check Hopf.Ambient.Article.recentered_global
#print axioms Hopf.Ambient.Article.recentered_global
#check Hopf.Ambient.Article.theoremI_recentered
#print axioms Hopf.Ambient.Article.theoremI_recentered
#check Hopf.Ambient.Article.equatorial_terms
#print axioms Hopf.Ambient.Article.equatorial_terms
#check Hopf.Ambient.Article.equatorial_upper
#print axioms Hopf.Ambient.Article.equatorial_upper
#check Hopf.Ambient.Article.equatorial_span
#print axioms Hopf.Ambient.Article.equatorial_span
#check Hopf.Ambient.Article.FirstStage.standard
#print axioms Hopf.Ambient.Article.FirstStage.standard
#check Hopf.Ambient.Article.rotation_commutator
#print axioms Hopf.Ambient.Article.rotation_commutator
