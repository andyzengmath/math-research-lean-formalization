import Hopf

/-!
# Auxiliary metric paths following Theorem II
-/

#print Hopf.Ambient.Reduction.Auxiliary.wulleWeight
#print Hopf.Ambient.Reduction.Auxiliary.directWeight
#print Hopf.Ambient.Reduction.Auxiliary.paired
#print Hopf.Ambient.Reduction.Auxiliary.axisProjection
#print Hopf.Ambient.Reduction.Auxiliary.euclideanVector
#print Hopf.Ambient.Reduction.Auxiliary.directCorrection
#print Hopf.Ambient.Reduction.Auxiliary.angularAlpha
#print Hopf.Ambient.Reduction.Auxiliary.directTensor
#print Hopf.Ambient.Reduction.Auxiliary.advance
#print Hopf.Ambient.Reduction.Auxiliary.Field
#print Hopf.Ambient.Reduction.Auxiliary.half
#print Hopf.Ambient.Reduction.Auxiliary.rotateX
#print Hopf.Ambient.Reduction.Auxiliary.rotateY
#print Hopf.Ambient.Reduction.Auxiliary.symProd
#print Hopf.Ambient.Reduction.Auxiliary.mode
#print Hopf.Ambient.Reduction.Auxiliary.antipodeX
#print Hopf.Ambient.Reduction.Auxiliary.antipodeY
#print Hopf.Ambient.Reduction.Auxiliary.bendModes
#print Hopf.Ambient.Reduction.Auxiliary.rotationSq
#print Hopf.Ambient.Reduction.Auxiliary.correction
#print Hopf.Ambient.Reduction.Auxiliary.wulleCorrection
#print Hopf.Ambient.Reduction.Auxiliary.wulle
#print Hopf.Ambient.Reduction.Auxiliary.direct
#print Hopf.Ambient.Reduction.Auxiliary.chartOf
#print Hopf.Ambient.Reduction.Auxiliary.xiPlus
#print Hopf.Ambient.Reduction.Auxiliary.firstTime
#print Hopf.Ambient.Reduction.Auxiliary.secondTime
#print Hopf.Ambient.Reduction.Auxiliary.schur
#print Hopf.Ambient.Reduction.Auxiliary.Path
#print Hopf.Ambient.Reduction.Auxiliary.Smooth
#print Hopf.Ambient.Reduction.Auxiliary.normal
#print Hopf.Ambient.Reduction.Auxiliary.Start
#print Hopf.Ambient.Reduction.Auxiliary.bundle
#print Hopf.Ambient.Reduction.Auxiliary.onChart
#print Hopf.Ambient.Reduction.Auxiliary.Stationary
#print Hopf.Ambient.Reduction.Auxiliary.Data
#print Hopf.Ambient.Reduction.Auxiliary.err
#print Hopf.Ambient.Reduction.Auxiliary.Estimate
#print Hopf.Ambient.Reduction.Auxiliary.SixPositive
#print Hopf.Ambient.Reduction.Auxiliary.Scale
#print Hopf.Ambient.Reduction.Auxiliary.Conclusion
#print Hopf.Ambient.Reduction.Auxiliary.frameSec
#print Hopf.Ambient.Reduction.Auxiliary.Regular
#print Hopf.Ambient.Reduction.Auxiliary.secOf
#print Hopf.Ambient.Reduction.Auxiliary.frameArea
#print Hopf.Ambient.Reduction.Auxiliary.areaRatio
#print Hopf.Ambient.Reduction.Auxiliary.fixedArea
#print Hopf.Ambient.Reduction.Auxiliary.third
#print Hopf.Ambient.Reduction.Auxiliary.ratio
#print Hopf.Ambient.Reduction.Auxiliary.Valid
#print Hopf.Ambient.Reduction.Auxiliary.angularVector
#print Hopf.Ambient.Reduction.Auxiliary.angularBase
#print Hopf.Ambient.Reduction.Auxiliary.circle
#print Hopf.Ambient.Reduction.Auxiliary.torusChart
#print Hopf.Ambient.Reduction.Auxiliary.FlatEntries
#print Hopf.Ambient.Reduction.Auxiliary.Geodesic
#print Hopf.Ambient.Reduction.Auxiliary.TorusPath
#print Hopf.Ambient.Reduction.Auxiliary.GaussVariationData
#print Hopf.Ambient.Reduction.Auxiliary.GaussVariation
#print Hopf.Ambient.Reduction.Auxiliary.induced
#print Hopf.Ambient.Reduction.Auxiliary.graphNum
#print Hopf.Ambient.Reduction.Auxiliary.NormalTest
#print Hopf.Ambient.Reduction.Auxiliary.graphSurface
#print Hopf.Ambient.Reduction.Auxiliary.InteriorFormula
#print Hopf.Ambient.Reduction.Auxiliary.WulleFormula
#print Hopf.Ambient.Reduction.Auxiliary.LiPetersenFormula

#check Hopf.Ambient.Reduction.Auxiliary.wulle_lower
#print axioms Hopf.Ambient.Reduction.Auxiliary.wulle_lower
#check Hopf.Ambient.Reduction.Auxiliary.direct_lower
#print axioms Hopf.Ambient.Reduction.Auxiliary.direct_lower
#check Hopf.Ambient.Reduction.Auxiliary.paired_zero
#print axioms Hopf.Ambient.Reduction.Auxiliary.paired_zero
#check Hopf.Ambient.Reduction.Auxiliary.axisProjection_orthogonal
#print axioms Hopf.Ambient.Reduction.Auxiliary.axisProjection_orthogonal
#check Hopf.Ambient.Reduction.Auxiliary.axisProjection_norm_sq
#print axioms Hopf.Ambient.Reduction.Auxiliary.axisProjection_norm_sq
#check Hopf.Ambient.Reduction.Auxiliary.wulle_projection_lengths
#print axioms Hopf.Ambient.Reduction.Auxiliary.wulle_projection_lengths
#check Hopf.Ambient.Reduction.Auxiliary.directTensor_apply
#print axioms Hopf.Ambient.Reduction.Auxiliary.directTensor_apply
#check Hopf.Ambient.Reduction.Auxiliary.directTensor_symm
#print axioms Hopf.Ambient.Reduction.Auxiliary.directTensor_symm
#check Hopf.Ambient.Reduction.Auxiliary.directTensor_UU
#print axioms Hopf.Ambient.Reduction.Auxiliary.directTensor_UU
#check Hopf.Ambient.Reduction.Auxiliary.directTensor_congr
#print axioms Hopf.Ambient.Reduction.Auxiliary.directTensor_congr
#check Hopf.Ambient.Reduction.Auxiliary.advance_mem
#print axioms Hopf.Ambient.Reduction.Auxiliary.advance_mem
#check Hopf.Ambient.Reduction.Auxiliary.directTensor_along_U
#print axioms Hopf.Ambient.Reduction.Auxiliary.directTensor_along_U
#check Hopf.Ambient.Reduction.Auxiliary.symProd_apply
#print axioms Hopf.Ambient.Reduction.Auxiliary.symProd_apply
#check Hopf.Ambient.Reduction.Auxiliary.rotationSq_apply
#print axioms Hopf.Ambient.Reduction.Auxiliary.rotationSq_apply
#check Hopf.Ambient.Reduction.Auxiliary.wulle_zero
#print axioms Hopf.Ambient.Reduction.Auxiliary.wulle_zero
#check Hopf.Ambient.Reduction.Auxiliary.direct_zero
#print axioms Hopf.Ambient.Reduction.Auxiliary.direct_zero
#check Hopf.Ambient.Reduction.Auxiliary.chartOf_zero
#print axioms Hopf.Ambient.Reduction.Auxiliary.chartOf_zero
#check Hopf.Ambient.Reduction.Auxiliary.mode_eq_wulle
#print axioms Hopf.Ambient.Reduction.Auxiliary.mode_eq_wulle
#check Hopf.Ambient.Reduction.Auxiliary.xiPlus_downMap
#print axioms Hopf.Ambient.Reduction.Auxiliary.xiPlus_downMap
#check Hopf.Ambient.Reduction.Auxiliary.half_orbit_eq_xiPlus
#print axioms Hopf.Ambient.Reduction.Auxiliary.half_orbit_eq_xiPlus
#check Hopf.Ambient.Reduction.Auxiliary.rotationSq_eq_xiPlus_sq
#print axioms Hopf.Ambient.Reduction.Auxiliary.rotationSq_eq_xiPlus_sq
#check Hopf.Ambient.Reduction.Auxiliary.square_expansion
#print axioms Hopf.Ambient.Reduction.Auxiliary.square_expansion
#check Hopf.Ambient.Reduction.Auxiliary.quadratic_leading
#print axioms Hopf.Ambient.Reduction.Auxiliary.quadratic_leading
#check Hopf.Ambient.Reduction.Auxiliary.minimum_leading
#print axioms Hopf.Ambient.Reduction.Auxiliary.minimum_leading
#check Hopf.Ambient.Reduction.Auxiliary.Smooth.slice
#print axioms Hopf.Ambient.Reduction.Auxiliary.Smooth.slice
#check Hopf.Ambient.Reduction.Auxiliary.Smooth.mul
#print axioms Hopf.Ambient.Reduction.Auxiliary.Smooth.mul
#check Hopf.Ambient.Reduction.Auxiliary.Smooth.continuous
#print axioms Hopf.Ambient.Reduction.Auxiliary.Smooth.continuous
#check Hopf.Ambient.Reduction.Auxiliary.Smooth.chart
#print axioms Hopf.Ambient.Reduction.Auxiliary.Smooth.chart
#check Hopf.Ambient.Reduction.Auxiliary.half_metric_sectional
#print axioms Hopf.Ambient.Reduction.Auxiliary.half_metric_sectional
#check Hopf.Ambient.Reduction.Auxiliary.curvature_positive
#print axioms Hopf.Ambient.Reduction.Auxiliary.curvature_positive
#check Hopf.Ambient.Reduction.Auxiliary.initial_positive
#print axioms Hopf.Ambient.Reduction.Auxiliary.initial_positive
#check Hopf.Ambient.Reduction.Auxiliary.Start.background
#print axioms Hopf.Ambient.Reduction.Auxiliary.Start.background
#check Hopf.Ambient.Reduction.Auxiliary.Start.exterior
#print axioms Hopf.Ambient.Reduction.Auxiliary.Start.exterior
#check Hopf.Ambient.Reduction.Auxiliary.Start.minimum
#print axioms Hopf.Ambient.Reduction.Auxiliary.Start.minimum
#check Hopf.Ambient.Reduction.Auxiliary.extend_schur
#print axioms Hopf.Ambient.Reduction.Auxiliary.extend_schur
#check Hopf.Ambient.Reduction.Auxiliary.wulle_continuous
#print axioms Hopf.Ambient.Reduction.Auxiliary.wulle_continuous
#check Hopf.Ambient.Reduction.Auxiliary.direct_continuous
#print axioms Hopf.Ambient.Reduction.Auxiliary.direct_continuous
#check Hopf.Ambient.Reduction.Auxiliary.Smooth.onChart
#print axioms Hopf.Ambient.Reduction.Auxiliary.Smooth.onChart
#check Hopf.Ambient.Reduction.Auxiliary.Data.leading
#print axioms Hopf.Ambient.Reduction.Auxiliary.Data.leading
#check Hopf.Ambient.Reduction.Auxiliary.Data.slice
#print axioms Hopf.Ambient.Reduction.Auxiliary.Data.slice
#check Hopf.Ambient.Reduction.Auxiliary.Data.inside
#print axioms Hopf.Ambient.Reduction.Auxiliary.Data.inside
#check Hopf.Ambient.Reduction.Auxiliary.Data.origin_min
#print axioms Hopf.Ambient.Reduction.Auxiliary.Data.origin_min
#check Hopf.Ambient.Reduction.Auxiliary.Data.err_critical
#print axioms Hopf.Ambient.Reduction.Auxiliary.Data.err_critical
#check Hopf.Ambient.Reduction.Auxiliary.Data.weighted
#print axioms Hopf.Ambient.Reduction.Auxiliary.Data.weighted
#check Hopf.Ambient.Reduction.Auxiliary.Data.derivatives
#print axioms Hopf.Ambient.Reduction.Auxiliary.Data.derivatives
#check Hopf.Ambient.Reduction.Auxiliary.Data.estimate
#print axioms Hopf.Ambient.Reduction.Auxiliary.Data.estimate
#check Hopf.Ambient.Reduction.Auxiliary.Estimate.inside
#print axioms Hopf.Ambient.Reduction.Auxiliary.Estimate.inside
#check Hopf.Ambient.Reduction.Auxiliary.Estimate.expansion
#print axioms Hopf.Ambient.Reduction.Auxiliary.Estimate.expansion
#check Hopf.Ambient.Reduction.Auxiliary.Estimate.derivatives
#print axioms Hopf.Ambient.Reduction.Auxiliary.Estimate.derivatives
#check Hopf.Ambient.Reduction.Auxiliary.Estimate.reduced_lower
#print axioms Hopf.Ambient.Reduction.Auxiliary.Estimate.reduced_lower
#check Hopf.Ambient.Reduction.Auxiliary.Estimate.lower
#print axioms Hopf.Ambient.Reduction.Auxiliary.Estimate.lower
#check Hopf.Ambient.Reduction.Auxiliary.Estimate.descent
#print axioms Hopf.Ambient.Reduction.Auxiliary.Estimate.descent
#check Hopf.Ambient.Reduction.Auxiliary.Estimate.global
#print axioms Hopf.Ambient.Reduction.Auxiliary.Estimate.global
#check Hopf.Ambient.Reduction.Auxiliary.six_positive
#print axioms Hopf.Ambient.Reduction.Auxiliary.six_positive
#check Hopf.Ambient.Reduction.Auxiliary.Scale.bound
#print axioms Hopf.Ambient.Reduction.Auxiliary.Scale.bound
#check Hopf.Ambient.Reduction.Auxiliary.Data.conclusion
#print axioms Hopf.Ambient.Reduction.Auxiliary.Data.conclusion
#check Hopf.Ambient.Reduction.Auxiliary.mirror_eq_reflect
#print axioms Hopf.Ambient.Reduction.Auxiliary.mirror_eq_reflect
#check Hopf.Ambient.Reduction.Auxiliary.direct_mirror
#print axioms Hopf.Ambient.Reduction.Auxiliary.direct_mirror
#check Hopf.Ambient.Reduction.Auxiliary.wulle_mirror
#print axioms Hopf.Ambient.Reduction.Auxiliary.wulle_mirror
#check Hopf.Ambient.Reduction.Auxiliary.chartOf_mirror
#print axioms Hopf.Ambient.Reduction.Auxiliary.chartOf_mirror
#check Hopf.Ambient.Reduction.Auxiliary.reflected_section
#print axioms Hopf.Ambient.Reduction.Auxiliary.reflected_section
#check Hopf.Ambient.Reduction.Auxiliary.wulle_regular
#print axioms Hopf.Ambient.Reduction.Auxiliary.wulle_regular
#check Hopf.Ambient.Reduction.Auxiliary.direct_regular
#print axioms Hopf.Ambient.Reduction.Auxiliary.direct_regular
#check Hopf.Ambient.Reduction.Auxiliary.Regular.initial_area
#print axioms Hopf.Ambient.Reduction.Auxiliary.Regular.initial_area
#check Hopf.Ambient.Reduction.Auxiliary.Regular.initial_scale
#print axioms Hopf.Ambient.Reduction.Auxiliary.Regular.initial_scale
#check Hopf.Ambient.Reduction.Auxiliary.Regular.initial_sec
#print axioms Hopf.Ambient.Reduction.Auxiliary.Regular.initial_sec
#check Hopf.Ambient.Reduction.Auxiliary.frame_area_ratio
#print axioms Hopf.Ambient.Reduction.Auxiliary.frame_area_ratio
#check Hopf.Ambient.Reduction.Auxiliary.secOf_frame
#print axioms Hopf.Ambient.Reduction.Auxiliary.secOf_frame
#check Hopf.Ambient.Reduction.Auxiliary.fixedArea_frame
#print axioms Hopf.Ambient.Reduction.Auxiliary.fixedArea_frame
#check Hopf.Ambient.Reduction.Auxiliary.smooth_area
#print axioms Hopf.Ambient.Reduction.Auxiliary.smooth_area
#check Hopf.Ambient.Reduction.Auxiliary.smooth_symbol
#print axioms Hopf.Ambient.Reduction.Auxiliary.smooth_symbol
#check Hopf.Ambient.Reduction.Auxiliary.smooth_ratio
#print axioms Hopf.Ambient.Reduction.Auxiliary.smooth_ratio
#check Hopf.Ambient.Reduction.Auxiliary.chartOf_apply
#print axioms Hopf.Ambient.Reduction.Auxiliary.chartOf_apply
#check Hopf.Ambient.Reduction.Auxiliary.Regular.smooth_chart
#print axioms Hopf.Ambient.Reduction.Auxiliary.Regular.smooth_chart
#check Hopf.Ambient.Reduction.Auxiliary.Regular.chart_smooth
#print axioms Hopf.Ambient.Reduction.Auxiliary.Regular.chart_smooth
#check Hopf.Ambient.Reduction.Auxiliary.Regular.chart_symm
#print axioms Hopf.Ambient.Reduction.Auxiliary.Regular.chart_symm
#check Hopf.Ambient.Reduction.Auxiliary.Regular.positive
#print axioms Hopf.Ambient.Reduction.Auxiliary.Regular.positive
#check Hopf.Ambient.Reduction.Auxiliary.Regular.radius
#print axioms Hopf.Ambient.Reduction.Auxiliary.Regular.radius
#check Hopf.Ambient.Reduction.Auxiliary.Regular.joint
#print axioms Hopf.Ambient.Reduction.Auxiliary.Regular.joint
#check Hopf.Ambient.Reduction.Auxiliary.Regular.frame
#print axioms Hopf.Ambient.Reduction.Auxiliary.Regular.frame
#check Hopf.Ambient.Reduction.Auxiliary.Regular.scale_frame
#print axioms Hopf.Ambient.Reduction.Auxiliary.Regular.scale_frame
#check Hopf.Ambient.Reduction.Auxiliary.Regular.smooth_sec
#print axioms Hopf.Ambient.Reduction.Auxiliary.Regular.smooth_sec
#check Hopf.Ambient.Reduction.Auxiliary.Regular.smooth_scale
#print axioms Hopf.Ambient.Reduction.Auxiliary.Regular.smooth_scale
#check Hopf.Ambient.Reduction.Auxiliary.Regular.frame_area_pos
#print axioms Hopf.Ambient.Reduction.Auxiliary.Regular.frame_area_pos
#check Hopf.Ambient.Reduction.Auxiliary.Regular.fixed
#print axioms Hopf.Ambient.Reduction.Auxiliary.Regular.fixed
#check Hopf.Ambient.Reduction.Auxiliary.Regular.divided
#print axioms Hopf.Ambient.Reduction.Auxiliary.Regular.divided
#check Hopf.Ambient.Reduction.Auxiliary.half_angular
#print axioms Hopf.Ambient.Reduction.Auxiliary.half_angular
#check Hopf.Ambient.Reduction.Auxiliary.half_orbit_angular
#print axioms Hopf.Ambient.Reduction.Auxiliary.half_orbit_angular
#check Hopf.Ambient.Reduction.Auxiliary.mode_angular
#print axioms Hopf.Ambient.Reduction.Auxiliary.mode_angular
#check Hopf.Ambient.Reduction.Auxiliary.bendModes_antipodeX_angular
#print axioms Hopf.Ambient.Reduction.Auxiliary.bendModes_antipodeX_angular
#check Hopf.Ambient.Reduction.Auxiliary.bendModes_antipodeY_angular
#print axioms Hopf.Ambient.Reduction.Auxiliary.bendModes_antipodeY_angular
#check Hopf.Ambient.Reduction.Auxiliary.correction_angular
#print axioms Hopf.Ambient.Reduction.Auxiliary.correction_angular
#check Hopf.Ambient.Reduction.Auxiliary.direct_angular
#print axioms Hopf.Ambient.Reduction.Auxiliary.direct_angular
#check Hopf.Ambient.Reduction.Auxiliary.wulle_angular
#print axioms Hopf.Ambient.Reduction.Auxiliary.wulle_angular
#check Hopf.Ambient.Reduction.Auxiliary.direct_angular_zero_rate
#print axioms Hopf.Ambient.Reduction.Auxiliary.direct_angular_zero_rate
#check Hopf.Ambient.Reduction.Auxiliary.wulle_angular_zero_rate
#print axioms Hopf.Ambient.Reduction.Auxiliary.wulle_angular_zero_rate
#check Hopf.Ambient.Reduction.Auxiliary.direct_angular_zero_tilt
#print axioms Hopf.Ambient.Reduction.Auxiliary.direct_angular_zero_tilt
#check Hopf.Ambient.Reduction.Auxiliary.wulle_angular_zero_tilt
#print axioms Hopf.Ambient.Reduction.Auxiliary.wulle_angular_zero_tilt
#check Hopf.Ambient.Reduction.Auxiliary.circle_zero
#print axioms Hopf.Ambient.Reduction.Auxiliary.circle_zero
#check Hopf.Ambient.Reduction.Auxiliary.circle_smooth
#print axioms Hopf.Ambient.Reduction.Auxiliary.circle_smooth
#check Hopf.Ambient.Reduction.Auxiliary.circle_mem
#print axioms Hopf.Ambient.Reduction.Auxiliary.circle_mem
#check Hopf.Ambient.Reduction.Auxiliary.d_circle
#print axioms Hopf.Ambient.Reduction.Auxiliary.d_circle
#check Hopf.Ambient.Reduction.Auxiliary.torusChart_zero
#print axioms Hopf.Ambient.Reduction.Auxiliary.torusChart_zero
#check Hopf.Ambient.Reduction.Auxiliary.torusChart_smooth
#print axioms Hopf.Ambient.Reduction.Auxiliary.torusChart_smooth
#check Hopf.Ambient.Reduction.Auxiliary.d_torusChart
#print axioms Hopf.Ambient.Reduction.Auxiliary.d_torusChart
#check Hopf.Ambient.Reduction.Auxiliary.dd_torusChart
#print axioms Hopf.Ambient.Reduction.Auxiliary.dd_torusChart
#check Hopf.Ambient.Reduction.Auxiliary.torusChart_entry
#print axioms Hopf.Ambient.Reduction.Auxiliary.torusChart_entry
#check Hopf.Ambient.Reduction.Auxiliary.mirror_torusChart
#print axioms Hopf.Ambient.Reduction.Auxiliary.mirror_torusChart
#check Hopf.Ambient.Reduction.Auxiliary.angular_gamma_zero
#print axioms Hopf.Ambient.Reduction.Auxiliary.angular_gamma_zero
#check Hopf.Ambient.Reduction.Auxiliary.geodesic_of_reflection
#print axioms Hopf.Ambient.Reduction.Auxiliary.geodesic_of_reflection
#check Hopf.Ambient.Reduction.Auxiliary.Regular.initial_geodesic
#print axioms Hopf.Ambient.Reduction.Auxiliary.Regular.initial_geodesic
#check Hopf.Ambient.Reduction.Auxiliary.wulle_path
#print axioms Hopf.Ambient.Reduction.Auxiliary.wulle_path
#check Hopf.Ambient.Reduction.Auxiliary.direct_path
#print axioms Hopf.Ambient.Reduction.Auxiliary.direct_path
#check Hopf.Ambient.Reduction.Auxiliary.TorusPath.equator
#print axioms Hopf.Ambient.Reduction.Auxiliary.TorusPath.equator
#check Hopf.Ambient.Reduction.Auxiliary.GaussVariation.stationary
#print axioms Hopf.Ambient.Reduction.Auxiliary.GaussVariation.stationary
#check Hopf.Ambient.Reduction.Auxiliary.smooth_induced
#print axioms Hopf.Ambient.Reduction.Auxiliary.smooth_induced
#check Hopf.Ambient.Reduction.Auxiliary.gauss_variation
#print axioms Hopf.Ambient.Reduction.Auxiliary.gauss_variation
#check Hopf.Ambient.Reduction.reflection_critical_frame
#print axioms Hopf.Ambient.Reduction.reflection_critical_frame
#check Hopf.Ambient.Reduction.reflection_critical
#print axioms Hopf.Ambient.Reduction.reflection_critical
#check Hopf.Ambient.Reduction.Auxiliary.angular_plane
#print axioms Hopf.Ambient.Reduction.Auxiliary.angular_plane
#check Hopf.Ambient.Reduction.Auxiliary.critical_of_normal
#print axioms Hopf.Ambient.Reduction.Auxiliary.critical_of_normal
#check Hopf.Ambient.Reduction.Auxiliary.angular_dU
#print axioms Hopf.Ambient.Reduction.Auxiliary.angular_dU
#check Hopf.Ambient.Reduction.Auxiliary.angular_dV
#print axioms Hopf.Ambient.Reduction.Auxiliary.angular_dV
#check Hopf.Ambient.Reduction.Auxiliary.FlatEntries.constant
#print axioms Hopf.Ambient.Reduction.Auxiliary.FlatEntries.constant
#check Hopf.Ambient.Reduction.Auxiliary.angular_variation
#print axioms Hopf.Ambient.Reduction.Auxiliary.angular_variation
#check Hopf.Ambient.Reduction.Auxiliary.TorusPath.first_sec
#print axioms Hopf.Ambient.Reduction.Auxiliary.TorusPath.first_sec
#check Hopf.Ambient.Reduction.Auxiliary.TorusPath.first_fixed
#print axioms Hopf.Ambient.Reduction.Auxiliary.TorusPath.first_fixed
#check Hopf.Ambient.Reduction.Auxiliary.TorusPath.first_third
#print axioms Hopf.Ambient.Reduction.Auxiliary.TorusPath.first_third
#check Hopf.Ambient.Reduction.Auxiliary.TorusPath.zero
#print axioms Hopf.Ambient.Reduction.Auxiliary.TorusPath.zero
#check Hopf.Ambient.Reduction.Auxiliary.TorusPath.third_stationary
#print axioms Hopf.Ambient.Reduction.Auxiliary.TorusPath.third_stationary
#check Hopf.Ambient.Reduction.Auxiliary.graphSurface_at_zero
#print axioms Hopf.Ambient.Reduction.Auxiliary.graphSurface_at_zero
#check Hopf.Ambient.Reduction.Auxiliary.graphSurface_zero
#print axioms Hopf.Ambient.Reduction.Auxiliary.graphSurface_zero
#check Hopf.Ambient.Reduction.Auxiliary.graphSurface_smooth
#print axioms Hopf.Ambient.Reduction.Auxiliary.graphSurface_smooth
#check Hopf.Ambient.Reduction.Auxiliary.graphSurface_smooth_joint
#print axioms Hopf.Ambient.Reduction.Auxiliary.graphSurface_smooth_joint
#check Hopf.Ambient.Reduction.Auxiliary.graphSurface_dU
#print axioms Hopf.Ambient.Reduction.Auxiliary.graphSurface_dU
#check Hopf.Ambient.Reduction.Auxiliary.graphSurface_dV
#print axioms Hopf.Ambient.Reduction.Auxiliary.graphSurface_dV
#check Hopf.Ambient.Reduction.Auxiliary.graph_rate
#print axioms Hopf.Ambient.Reduction.Auxiliary.graph_rate
#check Hopf.Ambient.Reduction.Auxiliary.TorusPath.graph_variation
#print axioms Hopf.Ambient.Reduction.Auxiliary.TorusPath.graph_variation
#check Hopf.Ambient.Reduction.Auxiliary.TorusPath.normal_test
#print axioms Hopf.Ambient.Reduction.Auxiliary.TorusPath.normal_test
#check Hopf.Ambient.Reduction.Auxiliary.TorusPath.fixed_stationary
#print axioms Hopf.Ambient.Reduction.Auxiliary.TorusPath.fixed_stationary
#check Hopf.Ambient.Reduction.Auxiliary.schur_window
#print axioms Hopf.Ambient.Reduction.Auxiliary.schur_window
#check Hopf.Ambient.Reduction.Auxiliary.InteriorFormula.on_window
#print axioms Hopf.Ambient.Reduction.Auxiliary.InteriorFormula.on_window
#check Hopf.Ambient.Reduction.Auxiliary.direct_restriction
#print axioms Hopf.Ambient.Reduction.Auxiliary.direct_restriction
#check Hopf.Ambient.Reduction.Auxiliary.wulle_data
#print axioms Hopf.Ambient.Reduction.Auxiliary.wulle_data
#check Hopf.Ambient.Reduction.Auxiliary.direct_data
#print axioms Hopf.Ambient.Reduction.Auxiliary.direct_data
#check Hopf.Ambient.Reduction.Auxiliary.remark
#print axioms Hopf.Ambient.Reduction.Auxiliary.remark
