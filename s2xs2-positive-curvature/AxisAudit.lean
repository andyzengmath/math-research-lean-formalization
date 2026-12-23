import Hopf

/-!
# Independent import check for the fixed-axis calculation and the one remaining estimate
-/

#print Hopf.Ambient.Frame
#print Hopf.Ambient.axisFrame
#print Hopf.Ambient.eB
#print Hopf.Ambient.eC
#print Hopf.Ambient.Eu
#print Hopf.Ambient.Ev
#print Hopf.Ambient.Nt
#print Hopf.Ambient.Axis.point
#print Hopf.Ambient.Axis.U
#print Hopf.Ambient.Axis.V
#print Hopf.Ambient.Axis.N
#print Hopf.Ambient.Axis.S
#print Hopf.Ambient.Admissible
#print Hopf.Ambient.g
#print Hopf.Ambient.sec
#print Hopf.Ambient.sectionValue
#print Hopf.Ambient.curvNum
#print Hopf.Ambient.areaSq
#print Hopf.Ambient.sheared
#print Hopf.Ambient.curve
#print Hopf.Ambient.firstCoeff
#print Hopf.Ambient.secondCoeff
#print Hopf.Ambient.SpatialBounds
#print Hopf.Ambient.CenterBound
#print Hopf.Ambient.CoefficientEstimates
#print Hopf.Ambient.CurvatureConclusion
#print Hopf.Constants
#print Hopf.Within
#print Hopf.Local
#print Hopf.Reduced

#check @Hopf.Ambient.angular_derivatives
#print axioms Hopf.Ambient.angular_derivatives
#check @Hopf.Ambient.pTensor_moving
#print axioms Hopf.Ambient.pTensor_moving
#check @Hopf.Ambient.pTensor_equator_tangent
#print axioms Hopf.Ambient.pTensor_equator_tangent
#check @Hopf.Ambient.relative_second
#print axioms Hopf.Ambient.relative_second
#check @Hopf.Ambient.axis_angular_change
#print axioms Hopf.Ambient.axis_angular_change
#check @Hopf.Ambient.axis_first_shift
#print axioms Hopf.Ambient.axis_first_shift
#check @Hopf.Ambient.Axis.hu
#print axioms Hopf.Ambient.Axis.hu
#check @Hopf.Ambient.Axis.hv
#print axioms Hopf.Ambient.Axis.hv
#check @Hopf.Ambient.Axis.hn
#print axioms Hopf.Ambient.Axis.hn
#check @Hopf.Ambient.Axis.hs
#print axioms Hopf.Ambient.Axis.hs
#check @Hopf.Ambient.Axis.N_coords
#print axioms Hopf.Ambient.Axis.N_coords
#check @Hopf.Ambient.Axis.S_coords
#print axioms Hopf.Ambient.Axis.S_coords
#check @Hopf.Ambient.Axis.rotation_zero
#print axioms Hopf.Ambient.Axis.rotation_zero
#check @Hopf.Ambient.Axis.rotation_V
#print axioms Hopf.Ambient.Axis.rotation_V
#check @Hopf.Ambient.Axis.initial_zero
#print axioms Hopf.Ambient.Axis.initial_zero
#check @Hopf.Ambient.Axis.metric_fixed
#print axioms Hopf.Ambient.Axis.metric_fixed
#check @Hopf.Ambient.Axis.origin_fixed
#print axioms Hopf.Ambient.Axis.origin_fixed
#check @Hopf.Ambient.Axis.area
#print axioms Hopf.Ambient.Axis.area
#check @Hopf.Ambient.Axis.lower_column
#print axioms Hopf.Ambient.Axis.lower_column
#check @Hopf.Ambient.Axis.normal_column
#print axioms Hopf.Ambient.Axis.normal_column
#check @Hopf.Ambient.Axis.derivative_uv
#print axioms Hopf.Ambient.Axis.derivative_uv
#check @Hopf.Ambient.Axis.derivative_vv
#print axioms Hopf.Ambient.Axis.derivative_vv
#check @Hopf.Ambient.Axis.gamma_uv
#print axioms Hopf.Ambient.Axis.gamma_uv
#check @Hopf.Ambient.Axis.gamma_vv
#print axioms Hopf.Ambient.Axis.gamma_vv
#check @Hopf.Ambient.Axis.hessian
#print axioms Hopf.Ambient.Axis.hessian
#check @Hopf.Ambient.Axis.numerator
#print axioms Hopf.Ambient.Axis.numerator
#check @Hopf.Ambient.axis_section
#print axioms Hopf.Ambient.axis_section
#check @Hopf.Ambient.axis_curve
#print axioms Hopf.Ambient.axis_curve
#check @Hopf.Ambient.axis_coefficients
#print axioms Hopf.Ambient.axis_coefficients
#check @Hopf.Ambient.axis_center_bound
#print axioms Hopf.Ambient.axis_center_bound
#check @Hopf.Ambient.exact_upper_minimum
#print axioms Hopf.Ambient.exact_upper_minimum
#check @Hopf.Ambient.estimate_at_zero
#print axioms Hopf.Ambient.estimate_at_zero
#check @Hopf.Ambient.coefficients_of_spatial
#print axioms Hopf.Ambient.coefficients_of_spatial
#check @Hopf.Ambient.theoremI_of_spatial
#print axioms Hopf.Ambient.theoremI_of_spatial
#check @Hopf.Ambient.one_sided_of_spatial
#print axioms Hopf.Ambient.one_sided_of_spatial
