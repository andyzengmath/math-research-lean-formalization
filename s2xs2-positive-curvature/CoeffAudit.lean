import Hopf

/-!
# The minimized coefficients of the two auxiliary paths
-/

#print Hopf.Ambient.Reduction.Auxiliary.InteriorFormula
#print Hopf.Ambient.Reduction.Auxiliary.WulleFormula
#print Hopf.Ambient.Reduction.Auxiliary.LiPetersenFormula
#print Hopf.Ambient.Reduction.Auxiliary.Start
#print Hopf.Ambient.Reduction.Auxiliary.Data
#print Hopf.Ambient.Reduction.Auxiliary.Estimate
#print Hopf.Ambient.Reduction.Auxiliary.Conclusion
#print Hopf.Ambient.Reduction.Auxiliary.SixPositive
#print Hopf.Ambient.Reduction.Auxiliary.Stationary
#print Hopf.Ambient.Reduction.Auxiliary.fixedArea
#print Hopf.Ambient.Reduction.Auxiliary.third
#print Hopf.Ambient.Reduction.Auxiliary.secOf
#print Hopf.Ambient.Reduction.Auxiliary.half
#print Hopf.Ambient.Reduction.Auxiliary.mode
#print Hopf.Ambient.Reduction.Auxiliary.rotateX
#print Hopf.Ambient.Reduction.Auxiliary.rotateY
#print Hopf.Ambient.Reduction.Auxiliary.bendModes
#print Hopf.Ambient.Reduction.Auxiliary.antipodeX
#print Hopf.Ambient.Reduction.Auxiliary.antipodeY
#print Hopf.Ambient.Reduction.Auxiliary.symProd
#print Hopf.Ambient.Reduction.Auxiliary.rotationSq
#print Hopf.Ambient.Reduction.Auxiliary.correction
#print Hopf.Ambient.Reduction.Auxiliary.wulleCorrection
#print Hopf.Ambient.Reduction.Auxiliary.directCorrection
#print Hopf.Ambient.Reduction.Auxiliary.wulleWeight
#print Hopf.Ambient.Reduction.Auxiliary.directWeight
#print Hopf.Ambient.Reduction.Auxiliary.paired
#print Hopf.Ambient.Reduction.Auxiliary.wulle
#print Hopf.Ambient.Reduction.Auxiliary.direct
#print Hopf.Ambient.Reduction.Auxiliary.chartOf
#print Hopf.Ambient.Reduction.Auxiliary.normal
#print Hopf.Ambient.Reduction.Auxiliary.firstTime
#print Hopf.Ambient.Reduction.Auxiliary.secondTime
#print Hopf.Ambient.Reduction.Auxiliary.schur
#print Hopf.Tube.coefficient
#print Hopf.Ambient.Reduction.Window

#print Hopf.Ambient.Reduction.Auxiliary.slopeRay
#print Hopf.Ambient.Reduction.Auxiliary.rayCoeff
#print Hopf.Ambient.Reduction.Auxiliary.slopeQuad
#print Hopf.Ambient.Reduction.Auxiliary.slopeLinear
#print Hopf.Ambient.Reduction.Auxiliary.slopeCenter
#print Hopf.Ambient.Reduction.Auxiliary.slopeBlock
#print Hopf.Ambient.Reduction.Auxiliary.splitPair
#print Hopf.Ambient.Reduction.Auxiliary.anglePoint
#print Hopf.Ambient.Reduction.Auxiliary.along
#print Hopf.Ambient.Reduction.Auxiliary.across
#print Hopf.Ambient.Reduction.Auxiliary.graphTilt
#print Hopf.Ambient.Reduction.Auxiliary.graphColumn
#print Hopf.Ambient.Reduction.Auxiliary.graphPoint
#print Hopf.Ambient.Reduction.Auxiliary.cAxis
#print Hopf.Ambient.Reduction.Auxiliary.sAxis
#print Hopf.Ambient.Reduction.Auxiliary.nWeight
#print Hopf.Ambient.Reduction.Auxiliary.normalPair
#print Hopf.Ambient.Reduction.Auxiliary.halfMixed
#print Hopf.Ambient.Reduction.Auxiliary.bendEntry
#print Hopf.Ambient.Reduction.Auxiliary.bendHeight
#print Hopf.Ambient.Reduction.Auxiliary.timeSlope
#print Hopf.Ambient.Reduction.Auxiliary.FrameGerm
#print Hopf.Ambient.Reduction.Auxiliary.frameValue
#print Hopf.Ambient.Reduction.Auxiliary.CoeffBack.column
#print Hopf.Ambient.Reduction.Auxiliary.CoeffBack.parts
#print Hopf.Ambient.Reduction.Auxiliary.CoeffBack.area₁
#print Hopf.Ambient.Reduction.Auxiliary.CoeffBack.area₂
#print Hopf.Ambient.Reduction.Auxiliary.CoeffBack.area₃
#print Hopf.Ambient.Reduction.Auxiliary.CoeffBack.block
#print Hopf.Ambient.Reduction.Auxiliary.CoeffBack.residue
#print Hopf.Ambient.Reduction.Auxiliary.CoeffBack.rayGram
#print Hopf.Ambient.Reduction.Auxiliary.changeCoeff
#print Hopf.Ambient.Reduction.Auxiliary.changeCurl
#print Hopf.Ambient.Reduction.Auxiliary.changeBend
#print Hopf.Ambient.Reduction.Auxiliary.RayGauss
#print Hopf.Ambient.Reduction.Auxiliary.raySection
#print Hopf.Ambient.Reduction.Auxiliary.rayMetric
#print Hopf.Ambient.Reduction.Auxiliary.rayArea
#print Hopf.Ambient.Reduction.Auxiliary.rayAccel
#print Hopf.Ambient.Reduction.Auxiliary.rayEntry
#print Hopf.Ambient.Reduction.Auxiliary.QuadPath
#print Hopf.Ambient.Reduction.Auxiliary.mixedEntry
#print Hopf.Ambient.Reduction.Auxiliary.heightEntry
#print Hopf.Ambient.Reduction.Auxiliary.angularEntry
#print Hopf.Ambient.Reduction.Auxiliary.ModeData
#print Hopf.Ambient.Reduction.Auxiliary.entryJet
#print Hopf.Ambient.Reduction.Auxiliary.jetCurl
#print Hopf.Ambient.Reduction.Auxiliary.alphaRate
#print Hopf.Ambient.Reduction.Auxiliary.correctionSecond
#print Hopf.Ambient.Reduction.Auxiliary.intrinsicPart
#print Hopf.Ambient.Reduction.Auxiliary.shapeU
#print Hopf.Ambient.Reduction.Auxiliary.shapeV
#print Hopf.Ambient.Reduction.Auxiliary.shapeUV
#print Hopf.Ambient.Reduction.Auxiliary.shapeEntry
#print Hopf.Ambient.Reduction.Auxiliary.spinWeight
#print Hopf.Ambient.Reduction.Auxiliary.connectionEntry
#print Hopf.Ambient.Reduction.Auxiliary.shapePair
#print Hopf.Ambient.Reduction.Auxiliary.raisedShape
#print Hopf.Ambient.Reduction.Auxiliary.tiltPair
#print Hopf.Ambient.Reduction.Auxiliary.jetBend
#print Hopf.Ambient.Reduction.Auxiliary.angleLine
#print Hopf.Ambient.Reduction.Auxiliary.bendRate
#print Hopf.Ambient.Reduction.Auxiliary.mixedRate
#print Hopf.Ambient.Reduction.Auxiliary.AngularCalculation.Jet
#print Hopf.Ambient.Reduction.Auxiliary.AngularCalculation.Jet.const
#print Hopf.Ambient.Reduction.Auxiliary.AngularCalculation.Jet.add
#print Hopf.Ambient.Reduction.Auxiliary.AngularCalculation.Jet.scale
#print Hopf.Ambient.Reduction.Auxiliary.AngularCalculation.Jet.mul
#print Hopf.Ambient.Reduction.Auxiliary.AngularCalculation.Jet.inv
#print Hopf.Ambient.Reduction.Auxiliary.AngularCalculation.Jet.linear
#print Hopf.Ambient.Reduction.Auxiliary.AngularCalculation.AxialPair
#print Hopf.Ambient.Reduction.Auxiliary.AngularCalculation.axisPair
#print Hopf.Ambient.Reduction.Auxiliary.AngularCalculation.AxialPair.opposite
#print Hopf.Ambient.Reduction.Auxiliary.AngularCalculation.AxialPair.cosJet
#print Hopf.Ambient.Reduction.Auxiliary.AngularCalculation.AxialPair.sinJet
#print Hopf.Ambient.Reduction.Auxiliary.AngularCalculation.AxialPair.plusWeight
#print Hopf.Ambient.Reduction.Auxiliary.AngularCalculation.AxialPair.minusWeight
#print Hopf.Ambient.Reduction.Auxiliary.AngularCalculation.AxialPair.uu
#print Hopf.Ambient.Reduction.Auxiliary.AngularCalculation.AxialPair.uv
#print Hopf.Ambient.Reduction.Auxiliary.AngularCalculation.AxialPair.vv
#print Hopf.Ambient.Reduction.Auxiliary.twoBlocks

#check Hopf.Ambient.Reduction.Auxiliary.slopeRay_zero
#print axioms Hopf.Ambient.Reduction.Auxiliary.slopeRay_zero
#check Hopf.Ambient.Reduction.Auxiliary.slopeRay_curve
#print axioms Hopf.Ambient.Reduction.Auxiliary.slopeRay_curve
#check Hopf.Ambient.Reduction.Auxiliary.slopeRay_speed
#print axioms Hopf.Ambient.Reduction.Auxiliary.slopeRay_speed
#check Hopf.Ambient.Reduction.Auxiliary.slopeBlock_min
#print axioms Hopf.Ambient.Reduction.Auxiliary.slopeBlock_min
#check Hopf.Ambient.Reduction.Auxiliary.anglePoint_mem
#print axioms Hopf.Ambient.Reduction.Auxiliary.anglePoint_mem
#check Hopf.Ambient.Reduction.Auxiliary.anglePoint_zero
#print axioms Hopf.Ambient.Reduction.Auxiliary.anglePoint_zero
#check Hopf.Ambient.Reduction.Auxiliary.graphPoint_base
#print axioms Hopf.Ambient.Reduction.Auxiliary.graphPoint_base
#check Hopf.Ambient.Reduction.Auxiliary.graphPoint_initial
#print axioms Hopf.Ambient.Reduction.Auxiliary.graphPoint_initial
#check Hopf.Ambient.Reduction.Auxiliary.cAxis_abs
#print axioms Hopf.Ambient.Reduction.Auxiliary.cAxis_abs
#check Hopf.Ambient.Reduction.Auxiliary.sAxis_sq
#print axioms Hopf.Ambient.Reduction.Auxiliary.sAxis_sq
#check Hopf.Ambient.Reduction.Auxiliary.timeSlope_differentiable
#print axioms Hopf.Ambient.Reduction.Auxiliary.timeSlope_differentiable
#check Hopf.Ambient.Reduction.Auxiliary.curve_velocityValue
#print axioms Hopf.Ambient.Reduction.Auxiliary.curve_velocityValue
#check Hopf.Ambient.Reduction.Auxiliary.Start.frameGerm
#print axioms Hopf.Ambient.Reduction.Auxiliary.Start.frameGerm
#check Hopf.Ambient.Reduction.Auxiliary.FrameGerm.spatial
#print axioms Hopf.Ambient.Reduction.Auxiliary.FrameGerm.spatial
#check Hopf.Ambient.Reduction.Auxiliary.FrameGerm.nonneg
#print axioms Hopf.Ambient.Reduction.Auxiliary.FrameGerm.nonneg
#check Hopf.Ambient.Reduction.Auxiliary.FrameGerm.critical
#print axioms Hopf.Ambient.Reduction.Auxiliary.FrameGerm.critical
#check Hopf.Ambient.Reduction.Auxiliary.FrameGerm.tangent
#print axioms Hopf.Ambient.Reduction.Auxiliary.FrameGerm.tangent
#check Hopf.Ambient.Reduction.Auxiliary.FrameGerm.value_eq
#print axioms Hopf.Ambient.Reduction.Auxiliary.FrameGerm.value_eq
#check Hopf.Ambient.Reduction.Auxiliary.FrameGerm.curve
#print axioms Hopf.Ambient.Reduction.Auxiliary.FrameGerm.curve
#check Hopf.Ambient.Reduction.Auxiliary.ray_minimum
#print axioms Hopf.Ambient.Reduction.Auxiliary.ray_minimum
#check Hopf.Ambient.Reduction.Auxiliary.CoeffBack.primal_column
#print axioms Hopf.Ambient.Reduction.Auxiliary.CoeffBack.primal_column
#check Hopf.Ambient.Reduction.Auxiliary.CoeffBack.graph_primal
#print axioms Hopf.Ambient.Reduction.Auxiliary.CoeffBack.graph_primal
#check Hopf.Ambient.Reduction.Auxiliary.CoeffBack.graph_areas
#print axioms Hopf.Ambient.Reduction.Auxiliary.CoeffBack.graph_areas
#check Hopf.Ambient.Reduction.Auxiliary.CoeffBack.correction_parts
#print axioms Hopf.Ambient.Reduction.Auxiliary.CoeffBack.correction_parts
#check Hopf.Ambient.Reduction.Auxiliary.CoeffBack.channel_energy
#print axioms Hopf.Ambient.Reduction.Auxiliary.CoeffBack.channel_energy
#check Hopf.Ambient.Reduction.Auxiliary.CoeffBack.graph_num
#print axioms Hopf.Ambient.Reduction.Auxiliary.CoeffBack.graph_num
#check Hopf.Ambient.Reduction.Auxiliary.CoeffBack.rayGram_zero
#print axioms Hopf.Ambient.Reduction.Auxiliary.CoeffBack.rayGram_zero
#check Hopf.Ambient.Reduction.Auxiliary.CoeffBack.rayGram_smooth
#print axioms Hopf.Ambient.Reduction.Auxiliary.CoeffBack.rayGram_smooth
#check Hopf.Ambient.Reduction.Auxiliary.CoeffBack.ray_num
#print axioms Hopf.Ambient.Reduction.Auxiliary.CoeffBack.ray_num
#check Hopf.Ambient.Reduction.Auxiliary.CoeffBack.second
#print axioms Hopf.Ambient.Reduction.Auxiliary.CoeffBack.second
#check Hopf.Ambient.Reduction.Auxiliary.ray_background
#print axioms Hopf.Ambient.Reduction.Auxiliary.ray_background
#check Hopf.Ambient.Reduction.Auxiliary.anglePoint_d
#print axioms Hopf.Ambient.Reduction.Auxiliary.anglePoint_d
#check Hopf.Ambient.Reduction.Auxiliary.graphPoint_smooth
#print axioms Hopf.Ambient.Reduction.Auxiliary.graphPoint_smooth
#check Hopf.Ambient.Reduction.Auxiliary.graphPoint_unit
#print axioms Hopf.Ambient.Reduction.Auxiliary.graphPoint_unit
#check Hopf.Ambient.Reduction.Auxiliary.graphPoint_initial_d
#print axioms Hopf.Ambient.Reduction.Auxiliary.graphPoint_initial_d
#check Hopf.Ambient.Reduction.Auxiliary.graphPoint_d
#print axioms Hopf.Ambient.Reduction.Auxiliary.graphPoint_d
#check Hopf.Ambient.Reduction.Auxiliary.graphPoint_dd
#print axioms Hopf.Ambient.Reduction.Auxiliary.graphPoint_dd
#check Hopf.Ambient.Reduction.Auxiliary.graphPoint_rate
#print axioms Hopf.Ambient.Reduction.Auxiliary.graphPoint_rate
#check Hopf.Ambient.Reduction.Auxiliary.graphPoint_d_rate
#print axioms Hopf.Ambient.Reduction.Auxiliary.graphPoint_d_rate
#check Hopf.Ambient.Reduction.Auxiliary.graphColumn_zero
#print axioms Hopf.Ambient.Reduction.Auxiliary.graphColumn_zero
#check Hopf.Ambient.Reduction.Auxiliary.graphColumn_sum
#print axioms Hopf.Ambient.Reduction.Auxiliary.graphColumn_sum
#check Hopf.Ambient.Reduction.Auxiliary.graphColumn_difference
#print axioms Hopf.Ambient.Reduction.Auxiliary.graphColumn_difference
#check Hopf.Ambient.Reduction.Auxiliary.primal_across
#print axioms Hopf.Ambient.Reduction.Auxiliary.primal_across
#check Hopf.Ambient.Reduction.Auxiliary.half_across
#print axioms Hopf.Ambient.Reduction.Auxiliary.half_across
#check Hopf.Ambient.Reduction.Auxiliary.half_along_radial
#print axioms Hopf.Ambient.Reduction.Auxiliary.half_along_radial
#check Hopf.Ambient.Reduction.Auxiliary.half_mixed
#print axioms Hopf.Ambient.Reduction.Auxiliary.half_mixed
#check Hopf.Ambient.Reduction.Auxiliary.diagonal_second_sub_tilt
#print axioms Hopf.Ambient.Reduction.Auxiliary.diagonal_second_sub_tilt
#check Hopf.Ambient.Reduction.Auxiliary.RayGauss.changeCoeff_curl
#print axioms Hopf.Ambient.Reduction.Auxiliary.RayGauss.changeCoeff_curl
#check Hopf.Ambient.Reduction.Auxiliary.RayGauss.changeCoeff_bend
#print axioms Hopf.Ambient.Reduction.Auxiliary.RayGauss.changeCoeff_bend
#check Hopf.Ambient.Reduction.Auxiliary.RayGauss.second
#print axioms Hopf.Ambient.Reduction.Auxiliary.RayGauss.second
#check Hopf.Ambient.Reduction.Auxiliary.QuadPath.first_smooth
#print axioms Hopf.Ambient.Reduction.Auxiliary.QuadPath.first_smooth
#check Hopf.Ambient.Reduction.Auxiliary.QuadPath.second_smooth
#print axioms Hopf.Ambient.Reduction.Auxiliary.QuadPath.second_smooth
#check Hopf.Ambient.Reduction.Auxiliary.QuadPath.first_symm
#print axioms Hopf.Ambient.Reduction.Auxiliary.QuadPath.first_symm
#check Hopf.Ambient.Reduction.Auxiliary.QuadPath.derivative
#print axioms Hopf.Ambient.Reduction.Auxiliary.QuadPath.derivative
#check Hopf.Ambient.Reduction.Auxiliary.QuadPath.angular_zero
#print axioms Hopf.Ambient.Reduction.Auxiliary.QuadPath.angular_zero
#check Hopf.Ambient.Reduction.Auxiliary.ModeData.induced
#print axioms Hopf.Ambient.Reduction.Auxiliary.ModeData.induced
#check Hopf.Ambient.Reduction.Auxiliary.smooth_rayEntry
#print axioms Hopf.Ambient.Reduction.Auxiliary.smooth_rayEntry
#check Hopf.Ambient.Reduction.Auxiliary.ModeData.curl_eq
#print axioms Hopf.Ambient.Reduction.Auxiliary.ModeData.curl_eq
#check Hopf.Ambient.Reduction.Auxiliary.d_line
#print axioms Hopf.Ambient.Reduction.Auxiliary.d_line
#check Hopf.Ambient.Reduction.Auxiliary.diff_anglePoint
#print axioms Hopf.Ambient.Reduction.Auxiliary.diff_anglePoint
#check Hopf.Ambient.Reduction.Auxiliary.diff_cAxis
#print axioms Hopf.Ambient.Reduction.Auxiliary.diff_cAxis
#check Hopf.Ambient.Reduction.Auxiliary.diff_sAxis
#print axioms Hopf.Ambient.Reduction.Auxiliary.diff_sAxis
#check Hopf.Ambient.Reduction.Auxiliary.angle_rates
#print axioms Hopf.Ambient.Reduction.Auxiliary.angle_rates
#check Hopf.Ambient.Reduction.Auxiliary.centered_field_entry
#print axioms Hopf.Ambient.Reduction.Auxiliary.centered_field_entry
#check Hopf.Ambient.Reduction.Auxiliary.TorusPath.rayGauss
#print axioms Hopf.Ambient.Reduction.Auxiliary.TorusPath.rayGauss
#check Hopf.Ambient.Reduction.Auxiliary.mode_smooth
#print axioms Hopf.Ambient.Reduction.Auxiliary.mode_smooth
#check Hopf.Ambient.Reduction.Auxiliary.mode_mixed
#print axioms Hopf.Ambient.Reduction.Auxiliary.mode_mixed
#check Hopf.Ambient.Reduction.Auxiliary.mode_height
#print axioms Hopf.Ambient.Reduction.Auxiliary.mode_height
#check Hopf.Ambient.Reduction.Auxiliary.Regular.gamma_tangent
#print axioms Hopf.Ambient.Reduction.Auxiliary.Regular.gamma_tangent
#check Hopf.Ambient.Reduction.Auxiliary.Regular.gamma_lower
#print axioms Hopf.Ambient.Reduction.Auxiliary.Regular.gamma_lower
#check Hopf.Ambient.Reduction.Auxiliary.QuadPath.time_lower
#print axioms Hopf.Ambient.Reduction.Auxiliary.QuadPath.time_lower
#check Hopf.Ambient.Reduction.Auxiliary.normalPair_shape
#print axioms Hopf.Ambient.Reduction.Auxiliary.normalPair_shape
#check Hopf.Ambient.Reduction.Auxiliary.along_tangent
#print axioms Hopf.Ambient.Reduction.Auxiliary.along_tangent
#check Hopf.Ambient.Reduction.Auxiliary.across_tangent
#print axioms Hopf.Ambient.Reduction.Auxiliary.across_tangent
#check Hopf.Ambient.Reduction.Auxiliary.half_orthogonal
#print axioms Hopf.Ambient.Reduction.Auxiliary.half_orthogonal
#check Hopf.Ambient.Reduction.Auxiliary.half_sym
#print axioms Hopf.Ambient.Reduction.Auxiliary.half_sym
#check Hopf.Ambient.Reduction.Auxiliary.tangent_components
#print axioms Hopf.Ambient.Reduction.Auxiliary.tangent_components
#check Hopf.Ambient.Reduction.Auxiliary.axis_disjoint
#print axioms Hopf.Ambient.Reduction.Auxiliary.axis_disjoint
#check Hopf.Ambient.Reduction.Auxiliary.angleLine_zero
#print axioms Hopf.Ambient.Reduction.Auxiliary.angleLine_zero
#check Hopf.Ambient.Reduction.Auxiliary.angleLine_mem
#print axioms Hopf.Ambient.Reduction.Auxiliary.angleLine_mem
#check Hopf.Ambient.Reduction.Auxiliary.line_rates
#print axioms Hopf.Ambient.Reduction.Auxiliary.line_rates
#check Hopf.Ambient.Reduction.Auxiliary.line_velocity
#print axioms Hopf.Ambient.Reduction.Auxiliary.line_velocity
#check Hopf.Ambient.Reduction.Auxiliary.line_along
#print axioms Hopf.Ambient.Reduction.Auxiliary.line_along
#check Hopf.Ambient.Reduction.Auxiliary.line_tensor
#print axioms Hopf.Ambient.Reduction.Auxiliary.line_tensor
#check Hopf.Ambient.Reduction.Auxiliary.weight_pos
#print axioms Hopf.Ambient.Reduction.Auxiliary.weight_pos
#check Hopf.Ambient.Reduction.Auxiliary.shape_from_rates
#print axioms Hopf.Ambient.Reduction.Auxiliary.shape_from_rates
#check Hopf.Ambient.Reduction.Auxiliary.mixed_derivative
#print axioms Hopf.Ambient.Reduction.Auxiliary.mixed_derivative
#check Hopf.Ambient.Reduction.Auxiliary.wulle_modes
#print axioms Hopf.Ambient.Reduction.Auxiliary.wulle_modes
#check Hopf.Ambient.Reduction.Auxiliary.direct_modes
#print axioms Hopf.Ambient.Reduction.Auxiliary.direct_modes
#check Hopf.Ambient.Reduction.Auxiliary.jet_algebra
#print axioms Hopf.Ambient.Reduction.Auxiliary.jet_algebra
#check Hopf.Ambient.Reduction.Auxiliary.QuadPath.along_entry
#print axioms Hopf.Ambient.Reduction.Auxiliary.QuadPath.along_entry
#check Hopf.Ambient.Reduction.Auxiliary.ModeData.across_entry
#print axioms Hopf.Ambient.Reduction.Auxiliary.ModeData.across_entry
#check Hopf.Ambient.Reduction.Auxiliary.ModeData.time_pair
#print axioms Hopf.Ambient.Reduction.Auxiliary.ModeData.time_pair
#check Hopf.Ambient.Reduction.Auxiliary.AngularCalculation.AxialPair.mode_curl
#print axioms Hopf.Ambient.Reduction.Auxiliary.AngularCalculation.AxialPair.mode_curl
#check Hopf.Ambient.Reduction.Auxiliary.AngularCalculation.AxialPair.uu_entry
#print axioms Hopf.Ambient.Reduction.Auxiliary.AngularCalculation.AxialPair.uu_entry
#check Hopf.Ambient.Reduction.Auxiliary.AngularCalculation.AxialPair.uv_entry
#print axioms Hopf.Ambient.Reduction.Auxiliary.AngularCalculation.AxialPair.uv_entry
#check Hopf.Ambient.Reduction.Auxiliary.AngularCalculation.AxialPair.vv_entry
#print axioms Hopf.Ambient.Reduction.Auxiliary.AngularCalculation.AxialPair.vv_entry
#check Hopf.Ambient.Reduction.Auxiliary.jetCurl_eq
#print axioms Hopf.Ambient.Reduction.Auxiliary.jetCurl_eq
#check Hopf.Ambient.Reduction.Auxiliary.ModeData.time_vector
#print axioms Hopf.Ambient.Reduction.Auxiliary.ModeData.time_vector
#check Hopf.Ambient.Reduction.Auxiliary.rayMetric_zero
#print axioms Hopf.Ambient.Reduction.Auxiliary.rayMetric_zero
#check Hopf.Ambient.Reduction.Auxiliary.TorusPath.ray_fixed
#print axioms Hopf.Ambient.Reduction.Auxiliary.TorusPath.ray_fixed
#check Hopf.Ambient.Reduction.Auxiliary.ray_third
#print axioms Hopf.Ambient.Reduction.Auxiliary.ray_third
#check Hopf.Ambient.Reduction.Auxiliary.twoBlocks_least
#print axioms Hopf.Ambient.Reduction.Auxiliary.twoBlocks_least
#check Hopf.Ambient.Reduction.Auxiliary.divided_least
#print axioms Hopf.Ambient.Reduction.Auxiliary.divided_least
#check Hopf.Ambient.Reduction.Auxiliary.Regular.connection_lower
#print axioms Hopf.Ambient.Reduction.Auxiliary.Regular.connection_lower
#check Hopf.Ambient.Reduction.Auxiliary.Regular.tilt_lower
#print axioms Hopf.Ambient.Reduction.Auxiliary.Regular.tilt_lower
#check Hopf.Ambient.Reduction.Auxiliary.ModeData.bend_eq
#print axioms Hopf.Ambient.Reduction.Auxiliary.ModeData.bend_eq
#check Hopf.Ambient.Reduction.Auxiliary.ModeData.ray
#print axioms Hopf.Ambient.Reduction.Auxiliary.ModeData.ray
#check Hopf.Ambient.Reduction.Auxiliary.wulle_ray
#print axioms Hopf.Ambient.Reduction.Auxiliary.wulle_ray
#check Hopf.Ambient.Reduction.Auxiliary.direct_ray
#print axioms Hopf.Ambient.Reduction.Auxiliary.direct_ray
#check Hopf.Ambient.Reduction.Auxiliary.wulle_formula
#print axioms Hopf.Ambient.Reduction.Auxiliary.wulle_formula
#check Hopf.Ambient.Reduction.Auxiliary.li_petersen_formula
#print axioms Hopf.Ambient.Reduction.Auxiliary.li_petersen_formula
#check Hopf.Ambient.Reduction.Auxiliary.auxiliary_coefficients
#print axioms Hopf.Ambient.Reduction.Auxiliary.auxiliary_coefficients
#check Hopf.Ambient.Reduction.Auxiliary.remark32
#print axioms Hopf.Ambient.Reduction.Auxiliary.remark32
#check Hopf.Ambient.Reduction.Auxiliary.collinear_gap
#print axioms Hopf.Ambient.Reduction.Auxiliary.collinear_gap
