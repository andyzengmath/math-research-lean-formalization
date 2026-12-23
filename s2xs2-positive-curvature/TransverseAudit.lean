import Hopf

/-!
# Independent check of the full first deformation and the equatorial criterion
-/

#print Hopf.Ambient.Frame
#print Hopf.Ambient.unitSphereProduct
#print Hopf.Ambient.tangentAt
#print Hopf.Ambient.Independent
#print Hopf.Ambient.chart
#print Hopf.Ambient.chartInv
#print Hopf.Ambient.proj
#print Hopf.Ambient.Admissible
#print Hopf.Ambient.eA
#print Hopf.Ambient.eB
#print Hopf.Ambient.eC
#print Hopf.Ambient.dot
#print Hopf.Ambient.cross
#print Hopf.Ambient.torusU
#print Hopf.Ambient.torusV
#print Hopf.Ambient.torusFrame
#print Hopf.Ambient.iota
#print Hopf.Ambient.initial
#print Hopf.Ambient.normalFrames
#print Hopf.Ambient.zs
#print Hopf.Ambient.zt
#print Hopf.Ambient.Cheeger.Vec
#print Hopf.Ambient.Cheeger.Four
#print Hopf.Ambient.Cheeger.Columns
#print Hopf.Ambient.Cheeger.columns
#print Hopf.Ambient.Cheeger.aligned
#print Hopf.Ambient.Cheeger.OnTorus
#print Hopf.Ambient.Cheeger.areaNormSq
#print Hopf.Ambient.Cheeger.levelEquations
#print Hopf.Ambient.Cheeger.screen
#print Hopf.Ambient.Cheeger.areaTriple
#print Hopf.Ambient.Cheeger.FrameCurve
#print Hopf.Ambient.chartMetric
#print Hopf.Ambient.curvNum
#print Hopf.Ambient.areaSq
#print Hopf.Ambient.sectionValue
#print Hopf.Ambient.sec
#print Hopf.Ambient.Deformation.Anchor
#print Hopf.Ambient.Deformation.anchors
#print Hopf.Ambient.Deformation.U
#print Hopf.Ambient.Deformation.V
#print Hopf.Ambient.Deformation.response
#print Hopf.Ambient.Deformation.fixedFactor
#print Hopf.Ambient.Deformation.tiltSq
#print Hopf.Ambient.Deformation.fixedCoefficient
#print Hopf.Ambient.sheared
#print Hopf.Ambient.baseValue
#print Hopf.Ambient.linearValue
#print Hopf.Ambient.quadraticValue
#print Hopf.Ambient.offDiagonal
#print Hopf.Ambient.scaledAt
#print Hopf.Scaled
#print Hopf.Ambient.SpatialBounds
#print Hopf.Ambient.CurvatureConclusion
#print Hopf.Ambient.Deformation.baseTilt
#print Hopf.Ambient.Deformation.angularWindow
#print Hopf.Ambient.Deformation.angularData
#print Hopf.Ambient.Deformation.verticalSq
#print Hopf.Ambient.Deformation.heightSq
#print Hopf.Ambient.Deformation.displace
#print Hopf.Ambient.Deformation.frameBackground
#print Hopf.Ambient.Deformation.frameResponse
#print Hopf.Ambient.Deformation.usable
#print Hopf.Ambient.Deformation.backgroundHess
#print Hopf.Ambient.Deformation.responseDiff
#print Hopf.Ambient.Deformation.reflectColumns
#print Hopf.Ambient.Deformation.timeSquare
#print Hopf.Ambient.Deformation.movingExcess
#print Hopf.Ambient.Deformation.goodSegment
#print Hopf.Ambient.Deformation.TubeData
#print Hopf.Ambient.Deformation.tubeRegion
#print Hopf.Ambient.Deformation.tubeWeight
#print Hopf.Ambient.Deformation.tubeExcess
#print Hopf.Ambient.Deformation.heightBound
#print Hopf.Ambient.Deformation.HeightComparison
#print Hopf.Ambient.Deformation.HeightLocal
#print Hopf.Ambient.Deformation.EquatorialControl

#check @Hopf.Ambient.proj_mirror
#print axioms Hopf.Ambient.proj_mirror
#check @Hopf.Ambient.roundtrip_mirror
#print axioms Hopf.Ambient.roundtrip_mirror
#check @Hopf.Ambient.Deformation.cross_along_anchor
#print axioms Hopf.Ambient.Deformation.cross_along_anchor
#check @Hopf.Ambient.Deformation.prod_norm_sq
#print axioms Hopf.Ambient.Deformation.prod_norm_sq
#check @Hopf.Ambient.Deformation.norm_sq_le_dot
#print axioms Hopf.Ambient.Deformation.norm_sq_le_dot
#check @Hopf.Ambient.Deformation.aligned_of_zero_tilt
#print axioms Hopf.Ambient.Deformation.aligned_of_zero_tilt
#check @Hopf.Ambient.Deformation.level_distance
#print axioms Hopf.Ambient.Deformation.level_distance
#check @Hopf.Ambient.Deformation.flat_distance
#print axioms Hopf.Ambient.Deformation.flat_distance
#check @Hopf.Ambient.Deformation.segment_first
#print axioms Hopf.Ambient.Deformation.segment_first
#check @Hopf.Ambient.Deformation.segment_second
#print axioms Hopf.Ambient.Deformation.segment_second
#check @Hopf.Ambient.Deformation.baseTilt_eq
#print axioms Hopf.Ambient.Deformation.baseTilt_eq
#check @Hopf.Ambient.Deformation.baseTilt_continuous
#print axioms Hopf.Ambient.Deformation.baseTilt_continuous
#check @Hopf.Ambient.Deformation.extend_anchors
#print axioms Hopf.Ambient.Deformation.extend_anchors
#check @Hopf.Ambient.Deformation.compact_angularWindow
#print axioms Hopf.Ambient.Deformation.compact_angularWindow
#check @Hopf.Ambient.Deformation.smooth_angularData
#print axioms Hopf.Ambient.Deformation.smooth_angularData
#check @Hopf.Ambient.Deformation.angularData_frame
#print axioms Hopf.Ambient.Deformation.angularData_frame
#check @Hopf.Ambient.Deformation.angularData_near
#print axioms Hopf.Ambient.Deformation.angularData_near
#check @Hopf.Ambient.Deformation.heightSq_nonneg
#print axioms Hopf.Ambient.Deformation.heightSq_nonneg
#check @Hopf.Ambient.Deformation.heightSq_zero
#print axioms Hopf.Ambient.Deformation.heightSq_zero
#check @Hopf.Ambient.Deformation.heightSq_continuous
#print axioms Hopf.Ambient.Deformation.heightSq_continuous
#check @Hopf.Ambient.Deformation.heightSq_near
#print axioms Hopf.Ambient.Deformation.heightSq_near
#check @Hopf.Ambient.Deformation.center_patch
#print axioms Hopf.Ambient.Deformation.center_patch
#check @Hopf.Ambient.Deformation.displace_sub
#print axioms Hopf.Ambient.Deformation.displace_sub
#check @Hopf.Ambient.Deformation.displace_zero
#print axioms Hopf.Ambient.Deformation.displace_zero
#check @Hopf.Ambient.Deformation.center_usable
#print axioms Hopf.Ambient.Deformation.center_usable
#check @Hopf.Ambient.Deformation.displace_frame
#print axioms Hopf.Ambient.Deformation.displace_frame
#check @Hopf.Ambient.Deformation.smooth_displace
#print axioms Hopf.Ambient.Deformation.smooth_displace
#check @Hopf.Ambient.Deformation.usable_near
#print axioms Hopf.Ambient.Deformation.usable_near
#check @Hopf.Ambient.Deformation.smooth_frameBackground
#print axioms Hopf.Ambient.Deformation.smooth_frameBackground
#check @Hopf.Ambient.Deformation.smooth_frameResponse
#print axioms Hopf.Ambient.Deformation.smooth_frameResponse
#check @Hopf.Ambient.Deformation.frameBackground_at
#print axioms Hopf.Ambient.Deformation.frameBackground_at
#check @Hopf.Ambient.Deformation.displace_time
#print axioms Hopf.Ambient.Deformation.displace_time
#check @Hopf.Ambient.Deformation.smooth_backgroundHess
#print axioms Hopf.Ambient.Deformation.smooth_backgroundHess
#check @Hopf.Ambient.Deformation.smooth_responseDiff
#print axioms Hopf.Ambient.Deformation.smooth_responseDiff
#check @Hopf.Ambient.Deformation.background_minimum
#print axioms Hopf.Ambient.Deformation.background_minimum
#check @Hopf.Ambient.Deformation.center_response
#print axioms Hopf.Ambient.Deformation.center_response
#check @Hopf.Ambient.Deformation.reflectColumns_fixed
#print axioms Hopf.Ambient.Deformation.reflectColumns_fixed
#check @Hopf.Ambient.Deformation.reflectColumns_twice
#print axioms Hopf.Ambient.Deformation.reflectColumns_twice
#check @Hopf.Ambient.Deformation.reflect_displace
#print axioms Hopf.Ambient.Deformation.reflect_displace
#check @Hopf.Ambient.Deformation.responseDiff_fixed
#print axioms Hopf.Ambient.Deformation.responseDiff_fixed
#check @Hopf.Ambient.Deformation.dilate_displacement
#print axioms Hopf.Ambient.Deformation.dilate_displacement
#check @Hopf.Ambient.Deformation.transverse_exact
#print axioms Hopf.Ambient.Deformation.transverse_exact
#check @Hopf.Ambient.Deformation.movingExcess_zero
#print axioms Hopf.Ambient.Deformation.movingExcess_zero
#check @Hopf.Ambient.Deformation.smooth_movingExcess
#print axioms Hopf.Ambient.Deformation.smooth_movingExcess
#check @Hopf.Ambient.Deformation.segment_near
#print axioms Hopf.Ambient.Deformation.segment_near
#check @Hopf.Ambient.Deformation.segment_end
#print axioms Hopf.Ambient.Deformation.segment_end
#check @Hopf.Ambient.Deformation.directional_interior
#print axioms Hopf.Ambient.Deformation.directional_interior
#check @Hopf.Ambient.Deformation.compact_tubeRegion
#print axioms Hopf.Ambient.Deformation.compact_tubeRegion
#check @Hopf.Ambient.Deformation.continuous_tubeWeight
#print axioms Hopf.Ambient.Deformation.continuous_tubeWeight
#check @Hopf.Ambient.Deformation.tube_near
#print axioms Hopf.Ambient.Deformation.tube_near
#check @Hopf.Ambient.Deformation.angular_usable
#print axioms Hopf.Ambient.Deformation.angular_usable
#check @Hopf.Ambient.Deformation.segment_uniform
#print axioms Hopf.Ambient.Deformation.segment_uniform
#check @Hopf.Ambient.Deformation.directional_margin
#print axioms Hopf.Ambient.Deformation.directional_margin
#check @Hopf.Ambient.Deformation.smooth_tubeExcess
#print axioms Hopf.Ambient.Deformation.smooth_tubeExcess
#check @Hopf.Ambient.Deformation.tubeExcess_vanish
#print axioms Hopf.Ambient.Deformation.tubeExcess_vanish
#check @Hopf.Ambient.Deformation.tubeExcess_uniform
#print axioms Hopf.Ambient.Deformation.tubeExcess_uniform
#check @Hopf.Ambient.Deformation.tube_estimate
#print axioms Hopf.Ambient.Deformation.tube_estimate
#check @Hopf.Ambient.Deformation.flat_correction
#print axioms Hopf.Ambient.Deformation.flat_correction
#check @Hopf.Ambient.Deformation.height_of_local
#print axioms Hopf.Ambient.Deformation.height_of_local
#check @Hopf.Ambient.Deformation.curvature_of_height
#print axioms Hopf.Ambient.Deformation.curvature_of_height
#check @Hopf.Ambient.Deformation.height_local
#print axioms Hopf.Ambient.Deformation.height_local
#check @Hopf.Ambient.Deformation.global_height
#print axioms Hopf.Ambient.Deformation.global_height
#check @Hopf.Ambient.Deformation.first_deformation
#print axioms Hopf.Ambient.Deformation.first_deformation
#check @Hopf.Ambient.Deformation.base_height
#print axioms Hopf.Ambient.Deformation.base_height
#check @Hopf.Ambient.Deformation.equatorial_control_iff_low
#print axioms Hopf.Ambient.Deformation.equatorial_control_iff_low
#check @Hopf.Ambient.Deformation.equatorial_control_iff_spatial
#print axioms Hopf.Ambient.Deformation.equatorial_control_iff_spatial
#check @Hopf.Ambient.Deformation.theoremI_of_equatorial_control
#print axioms Hopf.Ambient.Deformation.theoremI_of_equatorial_control
