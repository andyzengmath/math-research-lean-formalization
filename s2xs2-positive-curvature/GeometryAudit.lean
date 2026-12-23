import Hopf

/-!
# Independent import check of the real metric, curvature and remaining hypotheses
-/

#print Hopf.Ambient.unitSphereProduct
#print Hopf.Ambient.tangentAt
#print Hopf.Ambient.Independent
#print Hopf.Ambient.Frame
#print Hopf.Ambient.star
#print Hopf.Ambient.initial
#print Hopf.Ambient.hLabel
#print Hopf.Ambient.kLabel
#print Hopf.Ambient.dInitial
#print Hopf.Ambient.lowerL
#print Hopf.Ambient.pTerm
#print Hopf.Ambient.qTerm
#print Hopf.Ambient.correction
#print Hopf.Ambient.deformed
#print Hopf.Ambient.g
#print Hopf.Ambient.Rationality.Input
#print Hopf.Ambient.Rationality.Regular
#print Hopf.Ambient.chart
#print Hopf.Ambient.chartInv
#print Hopf.Ambient.proj
#print Hopf.Ambient.velocity
#print Hopf.Ambient.chartPair
#print Hopf.Ambient.chartMetric
#print Hopf.Ambient.christoffel
#print Hopf.Ambient.lower
#print Hopf.Ambient.gamma
#print Hopf.Ambient.curvature
#print Hopf.Ambient.curvNum
#print Hopf.Ambient.areaSq
#print Hopf.Ambient.sectionValue
#print Hopf.Ambient.sec
#print Hopf.Ambient.Positive
#print Hopf.Ambient.Admissible
#print Hopf.Ambient.normalFrames
#print Hopf.Ambient.sheared
#print Hopf.Ambient.curve
#print Hopf.Ambient.firstCoeff
#print Hopf.Ambient.secondCoeff
#print Hopf.Ambient.equatorFrame
#print Hopf.Ambient.axisFrame
#print Hopf.Ambient.SpatialBounds
#print Hopf.Ambient.CenterBound
#print Hopf.Ambient.CoefficientEstimates
#print Hopf.Ambient.CurvatureConclusion
#print Hopf.Reduced
#print Hopf.Local
#print Hopf.Constants
#print Hopf.Expansion
#print Hopf.Uniform
#print Hopf.Bracket

#check @Hopf.AngleRotation.transport
#print axioms Hopf.AngleRotation.transport
#check @Hopf.angleW_values
#print axioms Hopf.angleW_values
#check @Hopf.angleD₁_values
#print axioms Hopf.angleD₁_values
#check @Hopf.angle_paired
#print axioms Hopf.angle_paired
#check @Hopf.angle_cubic_term
#print axioms Hopf.angle_cubic_term
#check @Hopf.uniform_taylor
#print axioms Hopf.uniform_taylor
#check @Hopf.Ambient.star_torus_entries
#print axioms Hopf.Ambient.star_torus_entries
#check @Hopf.Ambient.initial_torusVector
#print axioms Hopf.Ambient.initial_torusVector
#check @Hopf.Ambient.initial_equator_entries
#print axioms Hopf.Ambient.initial_equator_entries
#check @Hopf.Ambient.pTerm_eq_zero_of_heights
#print axioms Hopf.Ambient.pTerm_eq_zero_of_heights
#check @Hopf.Ambient.cometric_torus_normal_entries
#print axioms Hopf.Ambient.cometric_torus_normal_entries
#check @Hopf.Ambient.star_torus_normal
#print axioms Hopf.Ambient.star_torus_normal
#check @Hopf.Ambient.compact_product
#print axioms Hopf.Ambient.compact_product
#check @Hopf.Ambient.uniform_positive
#print axioms Hopf.Ambient.uniform_positive
#check @Hopf.Ambient.smooth_initial
#print axioms Hopf.Ambient.smooth_initial
#check @Hopf.Ambient.g_smooth_at
#print axioms Hopf.Ambient.g_smooth_at
#check @Hopf.Ambient.g_symm
#print axioms Hopf.Ambient.g_symm
#check @Hopf.Ambient.g_linear
#print axioms Hopf.Ambient.g_linear
#check @Hopf.Ambient.g_uniform_positive
#print axioms Hopf.Ambient.g_uniform_positive
#check @Hopf.Ambient.g_rational
#print axioms Hopf.Ambient.g_rational
#check @Hopf.Ambient.lowerL_eq_koszul
#print axioms Hopf.Ambient.lowerL_eq_koszul
#check @Hopf.Ambient.koszul_fields_tangent
#print axioms Hopf.Ambient.koszul_fields_tangent
#check @Hopf.Ambient.lowerL_koszul_entries
#print axioms Hopf.Ambient.lowerL_koszul_entries
#check @Hopf.Ambient.deriv_g_at_zero
#print axioms Hopf.Ambient.deriv_g_at_zero
#check @Hopf.Ambient.fderiv_pTensor_uu
#print axioms Hopf.Ambient.fderiv_pTensor_uu
#check @Hopf.Ambient.fderiv_pTensor_uv
#print axioms Hopf.Ambient.fderiv_pTensor_uv
#check @Hopf.Ambient.fderiv_pTensor_vv
#print axioms Hopf.Ambient.fderiv_pTensor_vv
#check @Hopf.Ambient.qTerm_equator_entries
#print axioms Hopf.Ambient.qTerm_equator_entries
#check @Hopf.Ambient.g_mirror
#print axioms Hopf.Ambient.g_mirror
#check @Hopf.Ambient.shear_mirror
#print axioms Hopf.Ambient.shear_mirror
#check @Hopf.Ambient.chartInv_chart
#print axioms Hopf.Ambient.chartInv_chart
#check @Hopf.Ambient.chart_chartInv
#print axioms Hopf.Ambient.chart_chartInv
#check @Hopf.Ambient.smooth_chart
#print axioms Hopf.Ambient.smooth_chart
#check @Hopf.Ambient.smooth_chartInv
#print axioms Hopf.Ambient.smooth_chartInv
#check @Hopf.Ambient.chart_unit
#print axioms Hopf.Ambient.chart_unit
#check @Hopf.Ambient.chart_fderiv_zero
#print axioms Hopf.Ambient.chart_fderiv_zero
#check @Hopf.Ambient.chart_fderiv_tangent
#print axioms Hopf.Ambient.chart_fderiv_tangent
#check @Hopf.Ambient.smooth_chartMetric
#print axioms Hopf.Ambient.smooth_chartMetric
#check @Hopf.Ambient.chartMetric_tangent
#print axioms Hopf.Ambient.chartMetric_tangent
#check @Hopf.Ambient.chartMetric_at_center
#print axioms Hopf.Ambient.chartMetric_at_center
run_cmd do
  let decl ← Lean.getConstInfo ``Hopf.Ambient.chartMetric_positive
  Lean.logInfo m!"{decl.name} : {decl.type}"
#print axioms Hopf.Ambient.chartMetric_positive
#check @Hopf.Ambient.chart_christoffel_tangent
#print axioms Hopf.Ambient.chart_christoffel_tangent
#check @Hopf.Ambient.christoffel_symm
#print axioms Hopf.Ambient.christoffel_symm
#check @Hopf.Ambient.metric_compatible
#print axioms Hopf.Ambient.metric_compatible
#check @Hopf.Ambient.curvature_formula
#print axioms Hopf.Ambient.curvature_formula
#check @Hopf.Ambient.chart_curvature_tangent
#print axioms Hopf.Ambient.chart_curvature_tangent
#check @Hopf.Ambient.sec_eq_curvature
#print axioms Hopf.Ambient.sec_eq_curvature
run_cmd do
  let decl ← Lean.getConstInfo ``Hopf.Ambient.frame_area_pos
  Lean.logInfo m!"{decl.name} : {decl.type}"
#print axioms Hopf.Ambient.frame_area_pos
#check @Hopf.Ambient.curvNum_basis
#print axioms Hopf.Ambient.curvNum_basis
#check @Hopf.Ambient.sectionValue_basis
#print axioms Hopf.Ambient.sectionValue_basis
#check @Hopf.Ambient.smooth_sectionValue
#print axioms Hopf.Ambient.smooth_sectionValue
#check @Hopf.Ambient.compact_normalFrames
#print axioms Hopf.Ambient.compact_normalFrames
#check @Hopf.Ambient.normalize_frame
#print axioms Hopf.Ambient.normalize_frame
#check @Hopf.Ambient.sec_minimum
#print axioms Hopf.Ambient.sec_minimum
#check @Hopf.Ambient.curve_normalize
#print axioms Hopf.Ambient.curve_normalize
#check @Hopf.Ambient.curve_eq
#print axioms Hopf.Ambient.curve_eq
#check @Hopf.Ambient.curvature_taylor
#print axioms Hopf.Ambient.curvature_taylor
#check @Hopf.Ambient.chartMetric_mirror
#print axioms Hopf.Ambient.chartMetric_mirror
#check @Hopf.Ambient.curvNum_linear_pullback
#print axioms Hopf.Ambient.curvNum_linear_pullback
#check @Hopf.Ambient.sectionValue_mirror
#print axioms Hopf.Ambient.sectionValue_mirror
#check @Hopf.Ambient.curve_equator_even
#print axioms Hopf.Ambient.curve_equator_even
#check @Hopf.Ambient.angular_metric
#print axioms Hopf.Ambient.angular_metric
#check @Hopf.Ambient.angular_first
#print axioms Hopf.Ambient.angular_first
#check @Hopf.Ambient.angular_second
#print axioms Hopf.Ambient.angular_second
#check @Hopf.Ambient.equator_gamma
#print axioms Hopf.Ambient.equator_gamma
#check @Hopf.Ambient.equator_zero
#print axioms Hopf.Ambient.equator_zero
#check @Hopf.Ambient.equator_firstCoeff
#print axioms Hopf.Ambient.equator_firstCoeff
#check @Hopf.Ambient.axis_rotation
#print axioms Hopf.Ambient.axis_rotation
#check @Hopf.Ambient.curve_axis
#print axioms Hopf.Ambient.curve_axis
#check @Hopf.Ambient.axis_zero_and_linear
#print axioms Hopf.Ambient.axis_zero_and_linear
#check @Hopf.Ambient.uniform_of_coefficients
#print axioms Hopf.Ambient.uniform_of_coefficients
#check @Hopf.Ambient.uniform_of_estimates
#print axioms Hopf.Ambient.uniform_of_estimates
#check @Hopf.Ambient.conclusion_of_uniform
#print axioms Hopf.Ambient.conclusion_of_uniform
#check @Hopf.Ambient.theoremI_of_estimates
#print axioms Hopf.Ambient.theoremI_of_estimates
