import Hopf

/-!
# Independent check of the mixed time and slope coefficient
-/

#print Hopf.Ambient.Frame
#print Hopf.Ambient.unitSphereProduct
#print Hopf.Ambient.tangentAt
#print Hopf.Ambient.Independent
#print Hopf.Ambient.Admissible
#print Hopf.Ambient.eA
#print Hopf.Ambient.eB
#print Hopf.Ambient.eC
#print Hopf.Ambient.dot
#print Hopf.Ambient.cross
#print Hopf.Ambient.torusU
#print Hopf.Ambient.torusV
#print Hopf.Ambient.torusFrame
#print Hopf.Ambient.torusVector
#print Hopf.Ambient.iota
#print Hopf.Ambient.initial
#print Hopf.Ambient.Cheeger.Vec
#print Hopf.Ambient.Cheeger.axial
#print Hopf.Ambient.Cheeger.lift
#print Hopf.Ambient.Cheeger.position
#print Hopf.Ambient.Cheeger.FrameCurve
#print Hopf.Ambient.velocity
#print Hopf.Ambient.chartMetric
#print Hopf.Ambient.lower
#print Hopf.Ambient.gamma
#print Hopf.Ambient.christoffel
#print Hopf.Ambient.curvNum
#print Hopf.Ambient.areaSq
#print Hopf.Ambient.sectionValue
#print Hopf.Ambient.sec
#print Hopf.Ambient.Deformation.Anchor
#print Hopf.Ambient.Deformation.anchors
#print Hopf.Ambient.Deformation.angularFrame
#print Hopf.Ambient.Deformation.speed
#print Hopf.Ambient.Deformation.torusArea
#print Hopf.Ambient.Deformation.firstTensor
#print Hopf.Ambient.Deformation.timeBlock
#print Hopf.Ambient.Deformation.shapeA
#print Hopf.Ambient.Deformation.shapeB
#print Hopf.Ambient.Deformation.shapeY
#print Hopf.Ambient.Deformation.tiltSq
#print Hopf.Ambient.Deformation.fixedCoefficient
#print Hopf.Ambient.Slope.dColumn
#print Hopf.Ambient.Slope.eColumn
#print Hopf.Ambient.Slope.graph
#print Hopf.Ambient.Slope.quadratic
#print Hopf.Ambient.Slope.mixed
#print Hopf.Profile.q11
#print Hopf.Profile.q12
#print Hopf.Profile.q22
#print Hopf.Profile.slopeForm
#print Hopf.Profile.ell1
#print Hopf.Profile.ell2
#print Hopf.Profile.t0
#print Hopf.Profile.slopeNumerator
#print Hopf.Ambient.Deformation.hessianPart
#print Hopf.Ambient.Deformation.pairingChange
#print Hopf.Ambient.Deformation.numeratorChange
#print Hopf.Ambient.Deformation.alternating
#print Hopf.Ambient.Deformation.timeNumerator
#print Hopf.Ambient.Deformation.timeArea
#print Hopf.Ambient.Deformation.response
#print Hopf.Ambient.Deformation.lineCos
#print Hopf.Ambient.Deformation.lineX
#print Hopf.Ambient.Deformation.lineY
#print Hopf.Ambient.Deformation.stepU
#print Hopf.Ambient.Deformation.stepV
#print Hopf.Ambient.Deformation.angleGraph
#print Hopf.Ambient.Deformation.normalX
#print Hopf.Ambient.Deformation.normalY
#print Hopf.Ambient.Deformation.normalSpin
#print Hopf.Ambient.Deformation.rowX
#print Hopf.Ambient.Deformation.rowY
#print Hopf.Ambient.Deformation.rowZ
#print Hopf.Ambient.Deformation.rateX
#print Hopf.Ambient.Deformation.rateY
#print Hopf.Ambient.Deformation.rateZ
#print Hopf.Ambient.Deformation.altU
#print Hopf.Ambient.Deformation.altV

#check @Hopf.Ambient.Deformation.torus_derivatives
#print axioms Hopf.Ambient.Deformation.torus_derivatives
#check @Hopf.Ambient.Deformation.numerator_time
#print axioms Hopf.Ambient.Deformation.numerator_time
#check @Hopf.Ambient.Deformation.area_time
#print axioms Hopf.Ambient.Deformation.area_time
#check @Hopf.Ambient.Deformation.section_time
#print axioms Hopf.Ambient.Deformation.section_time
#check @Hopf.Ambient.Deformation.smooth_timeBlock_dd
#print axioms Hopf.Ambient.Deformation.smooth_timeBlock_dd
#check @Hopf.Ambient.Deformation.smooth_timeArea
#print axioms Hopf.Ambient.Deformation.smooth_timeArea
#check @Hopf.Ambient.Deformation.smooth_timeNumerator
#print axioms Hopf.Ambient.Deformation.smooth_timeNumerator
#check @Hopf.Ambient.Deformation.smooth_response
#print axioms Hopf.Ambient.Deformation.smooth_response
#check @Hopf.Ambient.Deformation.second_time
#print axioms Hopf.Ambient.Deformation.second_time
#check @Hopf.Ambient.Deformation.numeratorChange_deriv
#print axioms Hopf.Ambient.Deformation.numeratorChange_deriv
#check @Hopf.Ambient.Deformation.transport_lower
#print axioms Hopf.Ambient.Deformation.transport_lower
#check @Hopf.Ambient.Deformation.angular_shift
#print axioms Hopf.Ambient.Deformation.angular_shift
#check @Hopf.Ambient.Deformation.shifted_acceleration
#print axioms Hopf.Ambient.Deformation.shifted_acceleration
#check @Hopf.Ambient.Deformation.cosine_rates
#print axioms Hopf.Ambient.Deformation.cosine_rates
#check @Hopf.Ambient.Deformation.height_rates
#print axioms Hopf.Ambient.Deformation.height_rates
#check @Hopf.Ambient.Deformation.start_rates
#print axioms Hopf.Ambient.Deformation.start_rates
#check @Hopf.Ambient.Deformation.lower_rate
#print axioms Hopf.Ambient.Deformation.lower_rate
#check @Hopf.Ambient.Deformation.angleGraph_curve
#print axioms Hopf.Ambient.Deformation.angleGraph_curve
#check @Hopf.Ambient.Deformation.angleGraph_zero
#print axioms Hopf.Ambient.Deformation.angleGraph_zero
#check @Hopf.Ambient.Deformation.angleGraph_sec
#print axioms Hopf.Ambient.Deformation.angleGraph_sec
#check @Hopf.Ambient.Deformation.connection_projection
#print axioms Hopf.Ambient.Deformation.connection_projection
#check @Hopf.Ambient.Deformation.normal_lift
#print axioms Hopf.Ambient.Deformation.normal_lift
#check @Hopf.Ambient.Deformation.angular_spin
#print axioms Hopf.Ambient.Deformation.angular_spin
#check @Hopf.Ambient.Deformation.normal_tangent
#print axioms Hopf.Ambient.Deformation.normal_tangent
#check @Hopf.Ambient.Deformation.angular_tangent
#print axioms Hopf.Ambient.Deformation.angular_tangent
#check @Hopf.Ambient.Deformation.normal_connection
#print axioms Hopf.Ambient.Deformation.normal_connection
#check @Hopf.Ambient.Deformation.row_derivatives
#print axioms Hopf.Ambient.Deformation.row_derivatives
#check @Hopf.Ambient.Deformation.lower_rows
#print axioms Hopf.Ambient.Deformation.lower_rows
#check @Hopf.Ambient.Deformation.mixed_algebra
#print axioms Hopf.Ambient.Deformation.mixed_algebra
#check @Hopf.Ambient.Deformation.moving_rows
#print axioms Hopf.Ambient.Deformation.moving_rows
#check @Hopf.Ambient.Deformation.angular_hessian
#print axioms Hopf.Ambient.Deformation.angular_hessian
#check @Hopf.Ambient.Deformation.alternating_columns
#print axioms Hopf.Ambient.Deformation.alternating_columns
#check @Hopf.Ambient.Deformation.timeNumerator_deriv
#print axioms Hopf.Ambient.Deformation.timeNumerator_deriv
#check @Hopf.Ambient.Deformation.slope_response
#print axioms Hopf.Ambient.Deformation.slope_response
#check @Hopf.Ambient.Deformation.mixed_coefficient
#print axioms Hopf.Ambient.Deformation.mixed_coefficient
#check @Hopf.Ambient.Deformation.joint_margin
#print axioms Hopf.Ambient.Deformation.joint_margin
