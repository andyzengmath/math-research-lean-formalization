import Hopf

/-!
# Independent check of the normal Hessian and the geodesic torus
-/

#print Hopf.Ambient.Frame
#print Hopf.Ambient.E
#print Hopf.Ambient.V6
#print Hopf.Ambient.V3
#print Hopf.Ambient.unitSphereProduct
#print Hopf.Ambient.tangentAt
#print Hopf.Ambient.Independent
#print Hopf.Ambient.eC
#print Hopf.Ambient.dot
#print Hopf.Ambient.dot6
#print Hopf.Ambient.cross
#print Hopf.Ambient.Eu
#print Hopf.Ambient.Ev
#print Hopf.Ambient.zs
#print Hopf.Ambient.zt
#print Hopf.Ambient.chart
#print Hopf.Ambient.chart3
#print Hopf.Ambient.chartInv
#print Hopf.Ambient.chartInv3
#print Hopf.Ambient.proj
#print Hopf.Ambient.Admissible
#print Hopf.Ambient.normalFrames
#print Hopf.Ambient.Form
#print Hopf.Ambient.Symmetric
#print Hopf.Ambient.Positive
#print Hopf.Ambient.Cheeger.Vec
#print Hopf.Ambient.Cheeger.Four
#print Hopf.Ambient.Cheeger.Columns
#print Hopf.Ambient.Cheeger.columns
#print Hopf.Ambient.Cheeger.aligned
#print Hopf.Ambient.Cheeger.FrameCurve
#print Hopf.Ambient.Cheeger.frameSpeed
#print Hopf.Ambient.Cheeger.admissibleFlags
#print Hopf.Ambient.Cheeger.frameMap
#print Hopf.Ambient.Cheeger.frameSpace
#print Hopf.Ambient.chartMetric
#print Hopf.Ambient.gamma
#print Hopf.Ambient.curvNum
#print Hopf.Ambient.areaSq
#print Hopf.Ambient.sectionValue
#print Hopf.Ambient.sec
#print Hopf.Ambient.Deformation.displace
#print Hopf.Ambient.Deformation.verticalSq
#print Hopf.Ambient.Deformation.heightSq
#print Hopf.Ambient.Deformation.heightBound
#print Hopf.Ambient.Deformation.HeightComparison
#print Hopf.Ambient.Deformation.frameMass
#print Hopf.Ambient.Deformation.heights
#print Hopf.Ambient.Deformation.liftHeights
#print Hopf.Ambient.Deformation.equatorSpace
#print Hopf.Ambient.Deformation.sectionGerm
#print Hopf.Ambient.Deformation.sectionHessian
#print Hopf.Ambient.Deformation.frameDifference
#print Hopf.Ambient.Deformation.equatorVelocity
#print Hopf.Ambient.Deformation.normalForm
#print Hopf.Ambient.Deformation.NormalHessian
#print Hopf.Ambient.Deformation.turnParameter
#print Hopf.Ambient.Deformation.longitude
#print Hopf.Ambient.Deformation.FlatGeodesic
#print Hopf.Ambient.Deformation.basisRate
#print Hopf.Ambient.Deformation.basisDirections
#print Hopf.Ambient.Deformation.PlaneTangent
#print Hopf.Ambient.Deformation.planeHeights
#print Hopf.Ambient.Deformation.planeHessian
#print Hopf.Ambient.Deformation.PlaneHessian
#print Hopf.Ambient.Deformation.SamePlane
#print Hopf.Ambient.Deformation.planeSpeed

#check @Hopf.Ambient.Deformation.second_nonneg_min
#print axioms Hopf.Ambient.Deformation.second_nonneg_min
#check @Hopf.Ambient.Deformation.critical_curve_second
#print axioms Hopf.Ambient.Deformation.critical_curve_second
#check @Hopf.Ambient.Deformation.frameMass_pos
#print axioms Hopf.Ambient.Deformation.frameMass_pos
#check @Hopf.Ambient.Deformation.frameMass_continuous
#print axioms Hopf.Ambient.Deformation.frameMass_continuous
#check @Hopf.Ambient.Deformation.height_unnormalized
#print axioms Hopf.Ambient.Deformation.height_unnormalized
#check @Hopf.Ambient.Deformation.heights_lift
#print axioms Hopf.Ambient.Deformation.heights_lift
#check @Hopf.Ambient.Deformation.heightSq_eq
#print axioms Hopf.Ambient.Deformation.heightSq_eq
#check @Hopf.Ambient.Deformation.heights_zero
#print axioms Hopf.Ambient.Deformation.heights_zero
#check @Hopf.Ambient.Deformation.lift_in_frame
#print axioms Hopf.Ambient.Deformation.lift_in_frame
#check @Hopf.Ambient.Deformation.equator_dimension
#print axioms Hopf.Ambient.Deformation.equator_dimension
#check @Hopf.Ambient.Deformation.germ_value
#print axioms Hopf.Ambient.Deformation.germ_value
#check @Hopf.Ambient.Deformation.germ_zero
#print axioms Hopf.Ambient.Deformation.germ_zero
#check @Hopf.Ambient.Deformation.germ_smooth
#print axioms Hopf.Ambient.Deformation.germ_smooth
#check @Hopf.Ambient.Deformation.sectionHessian_symm
#print axioms Hopf.Ambient.Deformation.sectionHessian_symm
#check @Hopf.Ambient.Deformation.difference_curve
#print axioms Hopf.Ambient.Deformation.difference_curve
#check @Hopf.Ambient.Deformation.frame_retraction
#print axioms Hopf.Ambient.Deformation.frame_retraction
#check @Hopf.Ambient.Deformation.displace_velocity
#print axioms Hopf.Ambient.Deformation.displace_velocity
#check @Hopf.Ambient.Deformation.equatorial_zero
#print axioms Hopf.Ambient.Deformation.equatorial_zero
#check @Hopf.Ambient.Deformation.fixed_columns
#print axioms Hopf.Ambient.Deformation.fixed_columns
#check @Hopf.Ambient.Deformation.fixed_displacement
#print axioms Hopf.Ambient.Deformation.fixed_displacement
#check @Hopf.Ambient.Deformation.fixed_gradient
#print axioms Hopf.Ambient.Deformation.fixed_gradient
#check @Hopf.Ambient.Deformation.equator_critical
#print axioms Hopf.Ambient.Deformation.equator_critical
#check @Hopf.Ambient.Deformation.hessian_fixed
#print axioms Hopf.Ambient.Deformation.hessian_fixed
#check @Hopf.Ambient.Deformation.equatorVelocity_iff
#print axioms Hopf.Ambient.Deformation.equatorVelocity_iff
#check @Hopf.Ambient.Deformation.heightSq_smooth
#print axioms Hopf.Ambient.Deformation.heightSq_smooth
#check @Hopf.Ambient.Deformation.heightSq_scale
#print axioms Hopf.Ambient.Deformation.heightSq_scale
#check @Hopf.Ambient.Deformation.height_second
#print axioms Hopf.Ambient.Deformation.height_second
#check @Hopf.Ambient.Deformation.frame_second
#print axioms Hopf.Ambient.Deformation.frame_second
#check @Hopf.Ambient.Deformation.frame_second_lower
#print axioms Hopf.Ambient.Deformation.frame_second_lower
#check @Hopf.Ambient.Deformation.hessian_lower
#print axioms Hopf.Ambient.Deformation.hessian_lower
#check @Hopf.Ambient.Deformation.normalForm_apply
#print axioms Hopf.Ambient.Deformation.normalForm_apply
#check @Hopf.Ambient.Deformation.normalForm_symm
#print axioms Hopf.Ambient.Deformation.normalForm_symm
#check @Hopf.Ambient.Deformation.hessian_factors
#print axioms Hopf.Ambient.Deformation.hessian_factors
#check @Hopf.Ambient.Deformation.normalForm_lower
#print axioms Hopf.Ambient.Deformation.normalForm_lower
#check @Hopf.Ambient.Deformation.normalForm_pos
#print axioms Hopf.Ambient.Deformation.normalForm_pos
#check @Hopf.Ambient.Deformation.equatorSpace_iff
#print axioms Hopf.Ambient.Deformation.equatorSpace_iff
#check @Hopf.Ambient.Deformation.normal_quotient
#print axioms Hopf.Ambient.Deformation.normal_quotient
#check @Hopf.Ambient.Deformation.second_normal
#print axioms Hopf.Ambient.Deformation.second_normal
#check @Hopf.Ambient.Deformation.normalHessian_of_comparison
#print axioms Hopf.Ambient.Deformation.normalHessian_of_comparison
#check @Hopf.Ambient.Deformation.normal_second_positive
#print axioms Hopf.Ambient.Deformation.normal_second_positive
#check @Hopf.Ambient.Deformation.normal_hessian
#print axioms Hopf.Ambient.Deformation.normal_hessian
#check @Hopf.Ambient.Deformation.turn_center
#print axioms Hopf.Ambient.Deformation.turn_center
#check @Hopf.Ambient.Deformation.longitude_center
#print axioms Hopf.Ambient.Deformation.longitude_center
#check @Hopf.Ambient.Deformation.longitude_metric
#print axioms Hopf.Ambient.Deformation.longitude_metric
#check @Hopf.Ambient.Deformation.longitude_acceleration
#print axioms Hopf.Ambient.Deformation.longitude_acceleration
#check @Hopf.Ambient.Deformation.angular_interval
#print axioms Hopf.Ambient.Deformation.angular_interval
#check @Hopf.Ambient.Deformation.equator_patch
#print axioms Hopf.Ambient.Deformation.equator_patch
#check @Hopf.Ambient.Deformation.longitude_patch
#print axioms Hopf.Ambient.Deformation.longitude_patch
#check @Hopf.Ambient.Deformation.flat_geodesic
#print axioms Hopf.Ambient.Deformation.flat_geodesic
#check @Hopf.Ambient.Deformation.basisRate_injective
#print axioms Hopf.Ambient.Deformation.basisRate_injective
#check @Hopf.Ambient.Deformation.basisRate_curve
#print axioms Hopf.Ambient.Deformation.basisRate_curve
#check @Hopf.Ambient.Deformation.basisRate_mem
#print axioms Hopf.Ambient.Deformation.basisRate_mem
#check @Hopf.Ambient.Deformation.heights_basisRate
#print axioms Hopf.Ambient.Deformation.heights_basisRate
#check @Hopf.Ambient.Deformation.finrank_basisDirections
#print axioms Hopf.Ambient.Deformation.finrank_basisDirections
#check @Hopf.Ambient.Deformation.finrank_planeTangent
#print axioms Hopf.Ambient.Deformation.finrank_planeTangent
#check @Hopf.Ambient.Deformation.plane_class_eq
#print axioms Hopf.Ambient.Deformation.plane_class_eq
#check @Hopf.Ambient.Deformation.plane_realized
#print axioms Hopf.Ambient.Deformation.plane_realized
#check @Hopf.Ambient.Deformation.planeHeights_mk
#print axioms Hopf.Ambient.Deformation.planeHeights_mk
#check @Hopf.Ambient.Deformation.planeHeights_surjective
#print axioms Hopf.Ambient.Deformation.planeHeights_surjective
#check @Hopf.Ambient.Deformation.planeHeights_kernel
#print axioms Hopf.Ambient.Deformation.planeHeights_kernel
#check @Hopf.Ambient.Deformation.planeHeights_nullity
#print axioms Hopf.Ambient.Deformation.planeHeights_nullity
#check @Hopf.Ambient.Deformation.planeHessian_apply
#print axioms Hopf.Ambient.Deformation.planeHessian_apply
#check @Hopf.Ambient.Deformation.planeHessian_mk
#print axioms Hopf.Ambient.Deformation.planeHessian_mk
#check @Hopf.Ambient.Deformation.planeHessian_kernel
#print axioms Hopf.Ambient.Deformation.planeHessian_kernel
#check @Hopf.Ambient.Deformation.plane_hessian
#print axioms Hopf.Ambient.Deformation.plane_hessian
#check @Hopf.Ambient.Deformation.plane_second
#print axioms Hopf.Ambient.Deformation.plane_second
#check @Hopf.Ambient.Deformation.plane_second_basis
#print axioms Hopf.Ambient.Deformation.plane_second_basis
#check @Hopf.Ambient.Deformation.theoremII
#print axioms Hopf.Ambient.Deformation.theoremII
