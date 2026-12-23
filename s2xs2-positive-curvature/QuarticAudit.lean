import Hopf

/-!
# Independent check of the first deformation on the original torus planes
-/

#print Hopf.Ambient.Frame
#print Hopf.Ambient.unitSphereProduct
#print Hopf.Ambient.tangentAt
#print Hopf.Ambient.Admissible
#print Hopf.Ambient.torusU
#print Hopf.Ambient.torusV
#print Hopf.Ambient.torusFrame
#print Hopf.Ambient.iota
#print Hopf.Ambient.eA
#print Hopf.Ambient.eB
#print Hopf.Ambient.eC
#print Hopf.Ambient.hLabel
#print Hopf.Ambient.kLabel
#print Hopf.Ambient.psi
#print Hopf.Ambient.initial
#print Hopf.Ambient.chartMetric
#print Hopf.Ambient.lower
#print Hopf.Ambient.christoffel
#print Hopf.Ambient.curvNum
#print Hopf.Ambient.sec
#print Hopf.Ambient.Cheeger.aligned
#print Hopf.Ambient.Cheeger.OnTorus
#print Hopf.Profile.t0
#print Hopf.Profile.slopeNumerator
#print Hopf.Profile.j
#print Hopf.Ambient.Deformation.speed
#print Hopf.Ambient.Deformation.phase
#print Hopf.Ambient.Deformation.mix
#print Hopf.Ambient.Deformation.intrinsic
#print Hopf.Ambient.Deformation.Anchor
#print Hopf.Ambient.Deformation.anchors
#print Hopf.Ambient.Deformation.tiltSq
#print Hopf.Ambient.Deformation.angularTerm
#print Hopf.Ambient.Deformation.firstTensor
#print Hopf.Ambient.Deformation.lastTensor
#print Hopf.Ambient.Deformation.timeBlock
#print Hopf.Ambient.Deformation.changeC
#print Hopf.Ambient.Deformation.changeAxis
#print Hopf.Ambient.Deformation.dNuX
#print Hopf.Ambient.Deformation.dNuY
#print Hopf.Ambient.Deformation.dSym
#print Hopf.Ambient.Deformation.dLabel
#print Hopf.Ambient.Deformation.shape
#print Hopf.Ambient.Deformation.shapeA
#print Hopf.Ambient.Deformation.shapeB
#print Hopf.Ambient.Deformation.shapeY
#print Hopf.Ambient.Deformation.radialRate
#print Hopf.Ambient.Deformation.acceleration
#print Hopf.Ambient.Deformation.angularGamma
#print Hopf.Ambient.Deformation.numeratorFactor
#print Hopf.Ambient.Deformation.torusArea
#print Hopf.Ambient.Deformation.fixedFactor
#print Hopf.Ambient.Deformation.angularFrame
#print Hopf.Ambient.Deformation.fixedCoefficient
#print Hopf.Ambient.Deformation.U
#print Hopf.Ambient.Deformation.V

#check @Hopf.Ambient.mixed_entry
#print axioms Hopf.Ambient.mixed_entry
#check @Hopf.Ambient.axis_entry
#print axioms Hopf.Ambient.axis_entry
#check @Hopf.Ambient.Cheeger.derivCross
#print axioms Hopf.Ambient.Cheeger.derivCross
#check @Hopf.Ambient.Deformation.tilt_nonneg
#print axioms Hopf.Ambient.Deformation.tilt_nonneg
#check @Hopf.Ambient.Deformation.tilt_smooth
#print axioms Hopf.Ambient.Deformation.tilt_smooth
#check @Hopf.Ambient.Deformation.torus_gamma
#print axioms Hopf.Ambient.Deformation.torus_gamma
#check @Hopf.Ambient.Deformation.torus_chart_entries
#print axioms Hopf.Ambient.Deformation.torus_chart_entries
#check @Hopf.Ambient.Deformation.phase_unit
#print axioms Hopf.Ambient.Deformation.phase_unit
#check @Hopf.Ambient.Deformation.mixed_derivative
#print axioms Hopf.Ambient.Deformation.mixed_derivative
#check @Hopf.Ambient.Deformation.torus_hessian
#print axioms Hopf.Ambient.Deformation.torus_hessian
#check @Hopf.Ambient.Deformation.timeBlock_apply
#print axioms Hopf.Ambient.Deformation.timeBlock_apply
#check @Hopf.Ambient.Deformation.timeBlock_zero
#print axioms Hopf.Ambient.Deformation.timeBlock_zero
#check @Hopf.Ambient.Deformation.chart_time
#print axioms Hopf.Ambient.Deformation.chart_time
#check @Hopf.Ambient.Deformation.smooth_timeBlock
#print axioms Hopf.Ambient.Deformation.smooth_timeBlock
#check @Hopf.Ambient.Deformation.smooth_timeBlock_d
#print axioms Hopf.Ambient.Deformation.smooth_timeBlock_d
#check @Hopf.Ambient.Deformation.timeBlock_smooth
#print axioms Hopf.Ambient.Deformation.timeBlock_smooth
#check @Hopf.Ambient.Deformation.chart_time_d
#print axioms Hopf.Ambient.Deformation.chart_time_d
#check @Hopf.Ambient.Deformation.chart_time_dd
#print axioms Hopf.Ambient.Deformation.chart_time_dd
#check @Hopf.Ambient.Deformation.lower_time
#print axioms Hopf.Ambient.Deformation.lower_time
#check @Hopf.Ambient.Deformation.label_deriv
#print axioms Hopf.Ambient.Deformation.label_deriv
#check @Hopf.Ambient.Deformation.firstTensor_deriv
#print axioms Hopf.Ambient.Deformation.firstTensor_deriv
#check @Hopf.Ambient.Deformation.chart_acceleration
#print axioms Hopf.Ambient.Deformation.chart_acceleration
#check @Hopf.Ambient.Deformation.velocity_derivative
#print axioms Hopf.Ambient.Deformation.velocity_derivative
#check @Hopf.Ambient.Deformation.chart_center
#print axioms Hopf.Ambient.Deformation.chart_center
#check @Hopf.Ambient.Deformation.block_first
#print axioms Hopf.Ambient.Deformation.block_first
#check @Hopf.Ambient.Deformation.block_lower
#print axioms Hopf.Ambient.Deformation.block_lower
#check @Hopf.Ambient.Deformation.shape_values
#print axioms Hopf.Ambient.Deformation.shape_values
#check @Hopf.Ambient.Deformation.normal_pairing
#print axioms Hopf.Ambient.Deformation.normal_pairing
#check @Hopf.Ambient.Deformation.angularGamma_lower
#print axioms Hopf.Ambient.Deformation.angularGamma_lower
#check @Hopf.Ambient.Deformation.gamma_factor
#print axioms Hopf.Ambient.Deformation.gamma_factor
#check @Hopf.Ambient.Deformation.numerator_factor
#print axioms Hopf.Ambient.Deformation.numerator_factor
#check @Hopf.Ambient.Deformation.fixed_factor
#print axioms Hopf.Ambient.Deformation.fixed_factor
run_cmd do
  let decl ← Lean.getConstInfo ``Hopf.Ambient.Deformation.torusArea_pos
  Lean.logInfo m!"{decl.name} : {decl.type}"
#print axioms Hopf.Ambient.Deformation.torusArea_pos
#check @Hopf.Ambient.Deformation.torusArea_zero
#print axioms Hopf.Ambient.Deformation.torusArea_zero
#check @Hopf.Ambient.Deformation.normal_columns
#print axioms Hopf.Ambient.Deformation.normal_columns
#check @Hopf.Ambient.Deformation.numeratorFactor_zero
#print axioms Hopf.Ambient.Deformation.numeratorFactor_zero
#check @Hopf.Ambient.Deformation.fixedFactor_zero
#print axioms Hopf.Ambient.Deformation.fixedFactor_zero
#check @Hopf.Ambient.Deformation.smooth_U
#print axioms Hopf.Ambient.Deformation.smooth_U
#check @Hopf.Ambient.Deformation.smooth_V
#print axioms Hopf.Ambient.Deformation.smooth_V
#check @Hopf.Ambient.Deformation.smooth_angularTerm
#print axioms Hopf.Ambient.Deformation.smooth_angularTerm
#check @Hopf.Ambient.Deformation.smooth_angularGamma
#print axioms Hopf.Ambient.Deformation.smooth_angularGamma
#check @Hopf.Ambient.Deformation.smooth_torusArea
#print axioms Hopf.Ambient.Deformation.smooth_torusArea
#check @Hopf.Ambient.Deformation.smooth_numeratorFactor
#print axioms Hopf.Ambient.Deformation.smooth_numeratorFactor
#check @Hopf.Ambient.Deformation.smooth_fixedFactor
#print axioms Hopf.Ambient.Deformation.smooth_fixedFactor
#check @Hopf.Ambient.Deformation.tilt_zero
#print axioms Hopf.Ambient.Deformation.tilt_zero
#check @Hopf.Ambient.Deformation.equator_symbols
#print axioms Hopf.Ambient.Deformation.equator_symbols
#check @Hopf.Ambient.Deformation.fixedFactor_equator
#print axioms Hopf.Ambient.Deformation.fixedFactor_equator
#check @Hopf.Ambient.Deformation.angular_basis
#print axioms Hopf.Ambient.Deformation.angular_basis
#check @Hopf.Ambient.Deformation.angular_value
#print axioms Hopf.Ambient.Deformation.angular_value
#check @Hopf.Ambient.Deformation.torus_factor
#print axioms Hopf.Ambient.Deformation.torus_factor
#check @Hopf.Ambient.Deformation.torus_time_derivatives
#print axioms Hopf.Ambient.Deformation.torus_time_derivatives
#check @Hopf.Ambient.Deformation.compact_anchors
#print axioms Hopf.Ambient.Deformation.compact_anchors
#check @Hopf.Ambient.Deformation.equator_anchor
#print axioms Hopf.Ambient.Deformation.equator_anchor
#check @Hopf.Ambient.Deformation.quadratic_transfer
#print axioms Hopf.Ambient.Deformation.quadratic_transfer
#check @Hopf.Ambient.Deformation.t0_lower
#print axioms Hopf.Ambient.Deformation.t0_lower
#check @Hopf.Ambient.Deformation.fixedCoefficient_lower
#print axioms Hopf.Ambient.Deformation.fixedCoefficient_lower
#check @Hopf.Ambient.Deformation.fixed_uniform
#print axioms Hopf.Ambient.Deformation.fixed_uniform
#check @Hopf.Ambient.Deformation.torus_uniform
#print axioms Hopf.Ambient.Deformation.torus_uniform
#check @Hopf.Ambient.Deformation.torus_lower
#print axioms Hopf.Ambient.Deformation.torus_lower
