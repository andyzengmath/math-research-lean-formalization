import Hopf

/-!
# The normal variation operators and the translated Taylor polynomial
-/

#print Hopf.Ambient.Surface.Param
#print Hopf.Ambient.Surface.eU
#print Hopf.Ambient.Surface.eV
#print Hopf.Ambient.Surface.d
#print Hopf.Ambient.Surface.angularCurl
#print Hopf.Ambient.Surface.flux2
#print Hopf.Ambient.Normal.Cov
#print Hopf.Ambient.Normal.Block
#print Hopf.Ambient.Normal.Columns
#print Hopf.Ambient.Normal.Motion
#print Hopf.Ambient.Normal.Hessian
#print Hopf.Ambient.Normal.Data
#print Hopf.Ambient.Normal.κ
#print Hopf.Ambient.Normal.jet
#print Hopf.Ambient.Normal.slope
#print Hopf.Ambient.Normal.columns
#print Hopf.Ambient.Normal.normalD
#print Hopf.Ambient.Normal.jacobi
#print Hopf.Ambient.Normal.J
#print Hopf.Ambient.Normal.J₀
#print Hopf.Ambient.Normal.G
#print Hopf.Ambient.Normal.crossG
#print Hopf.Ambient.Normal.Ecol
#print Hopf.Ambient.Normal.firstPart
#print Hopf.Ambient.Normal.L
#print Hopf.Ambient.Normal.contraction
#print Hopf.Ambient.Normal.Xi
#print Hopf.Ambient.Normal.T
#print Hopf.Ambient.Normal.comm
#print Hopf.Ambient.Normal.Space
#print Hopf.Ambient.Normal.Dual
#print Hopf.Ambient.Normal.Metric
#print Hopf.Ambient.Normal.First
#print Hopf.Ambient.Normal.Tensor
#print Hopf.Ambient.Normal.Second
#print Hopf.Ambient.Normal.hor
#print Hopf.Ambient.Normal.ver
#print Hopf.Ambient.Normal.sym
#print Hopf.Ambient.Normal.lowered
#print Hopf.Ambient.Normal.block
#print Hopf.Ambient.Normal.drift
#print Hopf.Ambient.Normal.coeff
#print Hopf.Ambient.Normal.shape
#print Hopf.Ambient.Normal.D
#print Hopf.Ambient.Normal.restriction
#print Hopf.Ambient.Normal.curlQ
#print Hopf.Ambient.Normal.Regular
#print Hopf.Ambient.Normal.Adapted
#print Hopf.Ambient.Normal.TangentZero
#print Hopf.Ambient.Normal.firstEntry
#print Hopf.Ambient.Normal.bothEntry
#print Hopf.Ambient.Normal.traceCurl
#print Hopf.Ambient.Normal.combine
#print Hopf.Ambient.Normal.incline
#print Hopf.Ambient.Normal.affine
#print Hopf.Ambient.Normal.point
#print Hopf.Ambient.Normal.side
#print Hopf.Ambient.Normal.graph
#print Hopf.Ambient.Normal.inducedEntry
#print Hopf.Ambient.Normal.angularTerm
#print Hopf.Ambient.Normal.secondPart
#print Hopf.Ambient.Normal.gamma4
#print Hopf.Ambient.Normal.riemann
#print Hopf.Ambient.Normal.Change
#print Hopf.Ambient.Normal.polynomial
#print Hopf.Ambient.Normal.metricValue
#print Hopf.Ambient.Normal.determinant
#print Hopf.Ambient.Normal.angular
#print Hopf.Ambient.Normal.DoubleDual
#print Hopf.Ambient.Normal.Cometric
#print Hopf.Ambient.Normal.pairing
#print Hopf.Ambient.Normal.raised
#print Hopf.Ambient.Normal.christ
#print Hopf.Ambient.Normal.acceleration
#print Hopf.Ambient.Normal.productTerm
#print Hopf.Ambient.Normal.correction
#print Hopf.Ambient.Normal.numerator
#print Hopf.Ambient.Normal.curvature
#print Hopf.Ambient.Normal.columnRate
#print Hopf.Ambient.Normal.varied
#print Hopf.Ambient.Normal.coordinate
#print Hopf.Ambient.Normal.gram
#print Hopf.Ambient.Normal.project
#print Hopf.Ambient.Normal.along
#print Hopf.Ambient.Normal.H
#print Hopf.Ambient.Normal.translationConstant
#print Hopf.Ambient.Normal.dualD
#print Hopf.Ambient.Normal.taylor
#print Hopf.Ambient.Normal.metricNormal
#print Hopf.Ambient.Normal.metricShape
#print Hopf.Ambient.Normal.F
#print Hopf.Ambient.Normal.path
#print Hopf.Ambient.Normal.planeHessian
#print Hopf.Ambient.Normal.prescribe
#print Hopf.Ambient.Normal.immersion
#print Hopf.Ambient.Normal.lowerGraph
#print Hopf.Ambient.Normal.graphNormal
#print Hopf.Ambient.Normal.graphShape
#print Hopf.Ambient.Normal.normalConnection
#print Hopf.Ambient.Normal.realize
#print Hopf.Ambient.Normal.latitudeCutoff

#check Hopf.Ambient.Normal.lowered_apply
#print axioms Hopf.Ambient.Normal.lowered_apply
#check Hopf.Ambient.Normal.drift_apply
#print axioms Hopf.Ambient.Normal.drift_apply
#check Hopf.Ambient.Normal.B_apply
#print axioms Hopf.Ambient.Normal.B_apply
#check Hopf.Ambient.Normal.U_apply
#print axioms Hopf.Ambient.Normal.U_apply
#check Hopf.Ambient.Normal.A_apply
#print axioms Hopf.Ambient.Normal.A_apply
#check Hopf.Ambient.Normal.combine_apply
#print axioms Hopf.Ambient.Normal.combine_apply
#check Hopf.Ambient.Normal.combine_u
#print axioms Hopf.Ambient.Normal.combine_u
#check Hopf.Ambient.Normal.combine_v
#print axioms Hopf.Ambient.Normal.combine_v
#check Hopf.Ambient.Normal.affine_center
#print axioms Hopf.Ambient.Normal.affine_center
#check Hopf.Ambient.Normal.smooth_affine
#print axioms Hopf.Ambient.Normal.smooth_affine
#check Hopf.Ambient.Normal.d_affine
#print axioms Hopf.Ambient.Normal.d_affine
#check Hopf.Ambient.Normal.jet_affine
#print axioms Hopf.Ambient.Normal.jet_affine
#check Hopf.Ambient.Normal.J_affine
#print axioms Hopf.Ambient.Normal.J_affine
#check Hopf.Ambient.Normal.graph_center
#print axioms Hopf.Ambient.Normal.graph_center
#check Hopf.Ambient.Normal.graph_zero
#print axioms Hopf.Ambient.Normal.graph_zero
#check Hopf.Ambient.Normal.point_zero
#print axioms Hopf.Ambient.Normal.point_zero
#check Hopf.Ambient.Normal.side_zero
#print axioms Hopf.Ambient.Normal.side_zero
#check Hopf.Ambient.Normal.side_combine
#print axioms Hopf.Ambient.Normal.side_combine
#check Hopf.Ambient.Normal.graph_combine
#print axioms Hopf.Ambient.Normal.graph_combine
#check Hopf.Ambient.Normal.smooth_graph
#print axioms Hopf.Ambient.Normal.smooth_graph
#check Hopf.Ambient.Normal.d_graph
#print axioms Hopf.Ambient.Normal.d_graph
#check Hopf.Ambient.Normal.dd_inducedEntry
#print axioms Hopf.Ambient.Normal.dd_inducedEntry
#check Hopf.Ambient.Normal.angularTerm_eq
#print axioms Hopf.Ambient.Normal.angularTerm_eq
#check Hopf.Ambient.Normal.Regular.smooth_angularTerm
#print axioms Hopf.Ambient.Normal.Regular.smooth_angularTerm
#check Hopf.Ambient.Normal.angularTerm_zero
#print axioms Hopf.Ambient.Normal.angularTerm_zero
#check Hopf.Ambient.Normal.gamma4_lower
#print axioms Hopf.Ambient.Normal.gamma4_lower
#check Hopf.Ambient.Normal.gamma4_symm
#print axioms Hopf.Ambient.Normal.gamma4_symm
#check Hopf.Ambient.Normal.gamma4_compatible
#print axioms Hopf.Ambient.Normal.gamma4_compatible
#check Hopf.Ambient.Normal.riemann_numerator
#print axioms Hopf.Ambient.Normal.riemann_numerator
#check Hopf.Ambient.Normal.diff_apply
#print axioms Hopf.Ambient.Normal.diff_apply
#check Hopf.Ambient.Normal.diff_add
#print axioms Hopf.Ambient.Normal.diff_add
#check Hopf.Ambient.Normal.mixed_apply
#print axioms Hopf.Ambient.Normal.mixed_apply
#check Hopf.Ambient.Normal.mixed_bilinear
#print axioms Hopf.Ambient.Normal.mixed_bilinear
#check Hopf.Ambient.Normal.diff_shift
#print axioms Hopf.Ambient.Normal.diff_shift
#check Hopf.Ambient.Normal.mixed_shift
#print axioms Hopf.Ambient.Normal.mixed_shift
#check Hopf.Ambient.Normal.diff_slice
#print axioms Hopf.Ambient.Normal.diff_slice
#check Hopf.Ambient.Normal.mixed_slice
#print axioms Hopf.Ambient.Normal.mixed_slice
#check Hopf.Ambient.Normal.polynomial_zero
#print axioms Hopf.Ambient.Normal.polynomial_zero
#check Hopf.Ambient.Normal.smooth_polynomial
#print axioms Hopf.Ambient.Normal.smooth_polynomial
#check Hopf.Ambient.Normal.diff_polynomial
#print axioms Hopf.Ambient.Normal.diff_polynomial
#check Hopf.Ambient.Normal.diff_metric
#print axioms Hopf.Ambient.Normal.diff_metric
#check Hopf.Ambient.Normal.smooth_shift
#print axioms Hopf.Ambient.Normal.smooth_shift
#check Hopf.Ambient.Normal.diff_metric_entry
#print axioms Hopf.Ambient.Normal.diff_metric_entry
#check Hopf.Ambient.Normal.mixed_metric_entry
#print axioms Hopf.Ambient.Normal.mixed_metric_entry
#check Hopf.Ambient.Normal.diff_inducedEntry
#print axioms Hopf.Ambient.Normal.diff_inducedEntry
#check Hopf.Ambient.Normal.mixed_inducedEntry
#print axioms Hopf.Ambient.Normal.mixed_inducedEntry
#check Hopf.Ambient.Normal.Regular.onTorus
#print axioms Hopf.Ambient.Normal.Regular.onTorus
#check Hopf.Ambient.Normal.Regular.diff_angularTerm
#print axioms Hopf.Ambient.Normal.Regular.diff_angularTerm
#check Hopf.Ambient.Normal.Regular.mixed_angularTerm
#print axioms Hopf.Ambient.Normal.Regular.mixed_angularTerm
#check Hopf.Ambient.Normal.Regular.smooth_B
#print axioms Hopf.Ambient.Normal.Regular.smooth_B
#check Hopf.Ambient.Normal.Regular.smooth_D
#print axioms Hopf.Ambient.Normal.Regular.smooth_D
#check Hopf.Ambient.Normal.Regular.smooth_J
#print axioms Hopf.Ambient.Normal.Regular.smooth_J
#check Hopf.Ambient.Normal.Regular.smooth_T
#print axioms Hopf.Ambient.Normal.Regular.smooth_T
#check Hopf.Ambient.Normal.Regular.symm_first
#print axioms Hopf.Ambient.Normal.Regular.symm_first
#check Hopf.Ambient.Normal.Regular.energy
#print axioms Hopf.Ambient.Normal.Regular.energy
#check Hopf.Ambient.Normal.Regular.near
#print axioms Hopf.Ambient.Normal.Regular.near
#check Hopf.Ambient.Normal.diff_hor_entry
#print axioms Hopf.Ambient.Normal.diff_hor_entry
#check Hopf.Ambient.Normal.TangentZero.horizontal
#print axioms Hopf.Ambient.Normal.TangentZero.horizontal
#check Hopf.Ambient.Normal.Adapted.mixed
#print axioms Hopf.Ambient.Normal.Adapted.mixed
#check Hopf.Ambient.Normal.normal_derivative
#print axioms Hopf.Ambient.Normal.normal_derivative
#check Hopf.Ambient.Normal.Adapted.normal
#print axioms Hopf.Ambient.Normal.Adapted.normal
#check Hopf.Ambient.Normal.Adapted.second_normal
#print axioms Hopf.Ambient.Normal.Adapted.second_normal
#check Hopf.Ambient.Normal.Adapted.firstEntry_zero
#print axioms Hopf.Ambient.Normal.Adapted.firstEntry_zero
#check Hopf.Ambient.Normal.curl_of_gradient
#print axioms Hopf.Ambient.Normal.curl_of_gradient
#check Hopf.Ambient.Normal.curl_firstEntry
#print axioms Hopf.Ambient.Normal.curl_firstEntry
#check Hopf.Ambient.Normal.curl_bothEntry
#print axioms Hopf.Ambient.Normal.curl_bothEntry
#check Hopf.Ambient.Normal.jet_weight
#print axioms Hopf.Ambient.Normal.jet_weight
#check Hopf.Ambient.Normal.J_weight
#print axioms Hopf.Ambient.Normal.J_weight
#check Hopf.Ambient.Normal.crossG_expand
#print axioms Hopf.Ambient.Normal.crossG_expand
#check Hopf.Ambient.Normal.crossG_comm
#print axioms Hopf.Ambient.Normal.crossG_comm
#check Hopf.Ambient.Normal.crossG_right_add
#print axioms Hopf.Ambient.Normal.crossG_right_add
#check Hopf.Ambient.Normal.crossG_right_smul
#print axioms Hopf.Ambient.Normal.crossG_right_smul
#check Hopf.Ambient.Normal.L_congr
#print axioms Hopf.Ambient.Normal.L_congr
#check Hopf.Ambient.Normal.L_weight
#print axioms Hopf.Ambient.Normal.L_weight
#check Hopf.Ambient.Normal.L_add
#print axioms Hopf.Ambient.Normal.L_add
#check Hopf.Ambient.Normal.L_smul
#print axioms Hopf.Ambient.Normal.L_smul
#check Hopf.Ambient.Normal.L_T_of_naturality
#print axioms Hopf.Ambient.Normal.L_T_of_naturality
#check Hopf.Ambient.Normal.L_jet
#print axioms Hopf.Ambient.Normal.L_jet
#check Hopf.Ambient.Normal.L_jet_of_J_eq_zero
#print axioms Hopf.Ambient.Normal.L_jet_of_J_eq_zero
#check Hopf.Ambient.Normal.comm_jet
#print axioms Hopf.Ambient.Normal.comm_jet
#check Hopf.Ambient.Normal.split_space
#print axioms Hopf.Ambient.Normal.split_space
#check Hopf.Ambient.Normal.Adapted.B_symmetric
#print axioms Hopf.Ambient.Normal.Adapted.B_symmetric
#check Hopf.Ambient.Normal.Adapted.on_ver
#print axioms Hopf.Ambient.Normal.Adapted.on_ver
#check Hopf.Ambient.Normal.Adapted.B_invertible
#print axioms Hopf.Ambient.Normal.Adapted.B_invertible
#check Hopf.Ambient.Normal.Adapted.inverse_vertical
#print axioms Hopf.Ambient.Normal.Adapted.inverse_vertical
#check Hopf.Ambient.Normal.trace_constant
#print axioms Hopf.Ambient.Normal.trace_constant
#check Hopf.Ambient.Normal.Adapted.angular_zero
#print axioms Hopf.Ambient.Normal.Adapted.angular_zero
#check Hopf.Ambient.Normal.TangentZero.angular_zero
#print axioms Hopf.Ambient.Normal.TangentZero.angular_zero
#check Hopf.Ambient.Normal.Adapted.angular_first
#print axioms Hopf.Ambient.Normal.Adapted.angular_first
#check Hopf.Ambient.Normal.Regular.angular_first
#print axioms Hopf.Ambient.Normal.Regular.angular_first
#check Hopf.Ambient.Normal.Regular.angular_mixed
#print axioms Hopf.Ambient.Normal.Regular.angular_mixed
#check Hopf.Ambient.Normal.Regular.curl_J_symm
#print axioms Hopf.Ambient.Normal.Regular.curl_J_symm
#check Hopf.Ambient.Normal.Adapted.L_J_symm
#print axioms Hopf.Ambient.Normal.Adapted.L_J_symm
#check Hopf.Ambient.Normal.smooth_metricValue
#print axioms Hopf.Ambient.Normal.smooth_metricValue
#check Hopf.Ambient.Normal.smooth_side
#print axioms Hopf.Ambient.Normal.smooth_side
#check Hopf.Ambient.Normal.smooth_determinant
#print axioms Hopf.Ambient.Normal.smooth_determinant
#check Hopf.Ambient.Normal.metricValue_zero
#print axioms Hopf.Ambient.Normal.metricValue_zero
#check Hopf.Ambient.Normal.Adapted.determinant_zero
#print axioms Hopf.Ambient.Normal.Adapted.determinant_zero
#check Hopf.Ambient.Normal.smooth_angular
#print axioms Hopf.Ambient.Normal.smooth_angular
#check Hopf.Ambient.Normal.Adapted.angular_origin
#print axioms Hopf.Ambient.Normal.Adapted.angular_origin
#check Hopf.Ambient.Normal.Adapted.diff_angular
#print axioms Hopf.Ambient.Normal.Adapted.diff_angular
#check Hopf.Ambient.Normal.pairing_apply
#print axioms Hopf.Ambient.Normal.pairing_apply
#check Hopf.Ambient.Normal.Adapted.smooth_raised
#print axioms Hopf.Ambient.Normal.Adapted.smooth_raised
#check Hopf.Ambient.Normal.Adapted.raised_zero
#print axioms Hopf.Ambient.Normal.Adapted.raised_zero
#check Hopf.Ambient.Normal.first_zero_product
#print axioms Hopf.Ambient.Normal.first_zero_product
#check Hopf.Ambient.Normal.second_zero_product
#print axioms Hopf.Ambient.Normal.second_zero_product
#check Hopf.Ambient.Normal.Regular.smooth_christ
#print axioms Hopf.Ambient.Normal.Regular.smooth_christ
#check Hopf.Ambient.Normal.Adapted.christ_zero
#print axioms Hopf.Ambient.Normal.Adapted.christ_zero
#check Hopf.Ambient.Normal.Adapted.christ_horizontal
#print axioms Hopf.Ambient.Normal.Adapted.christ_horizontal
#check Hopf.Ambient.Normal.Adapted.christ_vertical
#print axioms Hopf.Ambient.Normal.Adapted.christ_vertical
#check Hopf.Ambient.Normal.TangentZero.christ_horizontal
#print axioms Hopf.Ambient.Normal.TangentZero.christ_horizontal
#check Hopf.Ambient.Normal.smooth_acceleration
#print axioms Hopf.Ambient.Normal.smooth_acceleration
#check Hopf.Ambient.Normal.Adapted.acceleration_zero
#print axioms Hopf.Ambient.Normal.Adapted.acceleration_zero
#check Hopf.Ambient.Normal.Adapted.acceleration_horizontal
#print axioms Hopf.Ambient.Normal.Adapted.acceleration_horizontal
#check Hopf.Ambient.Normal.Adapted.acceleration_vertical
#print axioms Hopf.Ambient.Normal.Adapted.acceleration_vertical
#check Hopf.Ambient.Normal.columnRate_eq
#print axioms Hopf.Ambient.Normal.columnRate_eq
#check Hopf.Ambient.Normal.fderiv_varied
#print axioms Hopf.Ambient.Normal.fderiv_varied
#check Hopf.Ambient.Normal.curvature_eq
#print axioms Hopf.Ambient.Normal.curvature_eq
#check Hopf.Ambient.Normal.project_normal
#print axioms Hopf.Ambient.Normal.project_normal
#check Hopf.Ambient.Normal.project_initial
#print axioms Hopf.Ambient.Normal.project_initial
#check Hopf.Ambient.Normal.smooth_project
#print axioms Hopf.Ambient.Normal.smooth_project
#check Hopf.Ambient.Normal.mixed_polynomial
#print axioms Hopf.Ambient.Normal.mixed_polynomial
#check Hopf.Ambient.Normal.first_normalized
#print axioms Hopf.Ambient.Normal.first_normalized
#check Hopf.Ambient.Normal.mixed_normalized
#print axioms Hopf.Ambient.Normal.mixed_normalized
#check Hopf.Ambient.Normal.smooth_productTerm
#print axioms Hopf.Ambient.Normal.smooth_productTerm
#check Hopf.Ambient.Normal.diff_productTerm
#print axioms Hopf.Ambient.Normal.diff_productTerm
#check Hopf.Ambient.Normal.mixed_productTerm
#print axioms Hopf.Ambient.Normal.mixed_productTerm
#check Hopf.Ambient.Normal.smooth_correction
#print axioms Hopf.Ambient.Normal.smooth_correction
#check Hopf.Ambient.Normal.diff_correction
#print axioms Hopf.Ambient.Normal.diff_correction
#check Hopf.Ambient.Normal.second_sub
#print axioms Hopf.Ambient.Normal.second_sub
#check Hopf.Ambient.Normal.mixed_correction
#print axioms Hopf.Ambient.Normal.mixed_correction
#check Hopf.Ambient.Normal.smooth_numerator
#print axioms Hopf.Ambient.Normal.smooth_numerator
#check Hopf.Ambient.Normal.diff_numerator
#print axioms Hopf.Ambient.Normal.diff_numerator
#check Hopf.Ambient.Normal.Adapted.numerator_zero
#print axioms Hopf.Ambient.Normal.Adapted.numerator_zero
#check Hopf.Ambient.Normal.smooth_curvature
#print axioms Hopf.Ambient.Normal.smooth_curvature
#check Hopf.Ambient.Normal.Adapted.curvature_zero
#print axioms Hopf.Ambient.Normal.Adapted.curvature_zero
#check Hopf.Ambient.Normal.curvature_stationary
#print axioms Hopf.Ambient.Normal.curvature_stationary
#check Hopf.Ambient.Normal.mixed_curvature
#print axioms Hopf.Ambient.Normal.mixed_curvature
#check Hopf.Ambient.Normal.tangentZero_zero
#print axioms Hopf.Ambient.Normal.tangentZero_zero
#check Hopf.Ambient.Normal.Adapted.smooth_along
#print axioms Hopf.Ambient.Normal.Adapted.smooth_along
#check Hopf.Ambient.Normal.Adapted.H_symmetric
#print axioms Hopf.Ambient.Normal.Adapted.H_symmetric
#check Hopf.Ambient.Normal.Adapted.H_affine
#print axioms Hopf.Ambient.Normal.Adapted.H_affine
#check Hopf.Ambient.Normal.naturality
#print axioms Hopf.Ambient.Normal.naturality
#check Hopf.Ambient.Normal.commutator
#print axioms Hopf.Ambient.Normal.commutator
#check Hopf.Ambient.Normal.crossG_T
#print axioms Hopf.Ambient.Normal.crossG_T
#check Hopf.Ambient.Normal.translate_quadratic
#print axioms Hopf.Ambient.Normal.translate_quadratic
#check Hopf.Ambient.Normal.dualD_apply
#print axioms Hopf.Ambient.Normal.dualD_apply
#check Hopf.Ambient.Normal.J_const
#print axioms Hopf.Ambient.Normal.J_const
#check Hopf.Ambient.Normal.L_displacement
#print axioms Hopf.Ambient.Normal.L_displacement
#check Hopf.Ambient.Normal.L_blocks
#print axioms Hopf.Ambient.Normal.L_blocks
#check Hopf.Ambient.Normal.metric_variation
#print axioms Hopf.Ambient.Normal.metric_variation
#check Hopf.Ambient.Normal.full_hessian
#print axioms Hopf.Ambient.Normal.full_hessian
#check Hopf.Ambient.Normal.variation
#print axioms Hopf.Ambient.Normal.variation
#check Hopf.Ambient.Normal.translated_variation
#print axioms Hopf.Ambient.Normal.translated_variation
#check Hopf.Ambient.Normal.perturb_sym
#print axioms Hopf.Ambient.Normal.perturb_sym
#check Hopf.Ambient.Normal.normal_regime
#print axioms Hopf.Ambient.Normal.normal_regime
#check Hopf.Ambient.Normal.projected_metric
#print axioms Hopf.Ambient.Normal.projected_metric
#check Hopf.Ambient.Normal.path_eq
#print axioms Hopf.Ambient.Normal.path_eq
#check Hopf.Ambient.Normal.Adapted.planeHessian_eq
#print axioms Hopf.Ambient.Normal.Adapted.planeHessian_eq
#check Hopf.Ambient.Normal.taylor_germ
#print axioms Hopf.Ambient.Normal.taylor_germ
#check Hopf.Ambient.Normal.prescribe_apply
#print axioms Hopf.Ambient.Normal.prescribe_apply
#check Hopf.Ambient.Normal.prescribe_vertical
#print axioms Hopf.Ambient.Normal.prescribe_vertical
#check Hopf.Ambient.Normal.prescribe_sym
#print axioms Hopf.Ambient.Normal.prescribe_sym
#check Hopf.Ambient.Normal.prescribe_zero_of_cutoff
#print axioms Hopf.Ambient.Normal.prescribe_zero_of_cutoff
#check Hopf.Ambient.Normal.prescribe_on_equator
#print axioms Hopf.Ambient.Normal.prescribe_on_equator
#check Hopf.Ambient.Normal.prescribe_entries
#print axioms Hopf.Ambient.Normal.prescribe_entries
#check Hopf.Ambient.Normal.smoothAt_prescribe
#print axioms Hopf.Ambient.Normal.smoothAt_prescribe
#check Hopf.Ambient.Normal.smooth_prescribe
#print axioms Hopf.Ambient.Normal.smooth_prescribe
#check Hopf.Ambient.Normal.tangentZero_prescribe
#print axioms Hopf.Ambient.Normal.tangentZero_prescribe
#check Hopf.Ambient.Normal.D_prescribe
#print axioms Hopf.Ambient.Normal.D_prescribe
#check Hopf.Ambient.Normal.periodic_prescribe
#print axioms Hopf.Ambient.Normal.periodic_prescribe
#check Hopf.Ambient.Normal.path_critical
#print axioms Hopf.Ambient.Normal.path_critical
#check Hopf.Ambient.Normal.transverse_differential
#print axioms Hopf.Ambient.Normal.transverse_differential
#check Hopf.Ambient.Normal.normal_variation
#print axioms Hopf.Ambient.Normal.normal_variation
#check Hopf.Ambient.Normal.normal_naturality
#print axioms Hopf.Ambient.Normal.normal_naturality
#check Hopf.Ambient.Normal.rotation_translation
#print axioms Hopf.Ambient.Normal.rotation_translation
#check Hopf.Ambient.Normal.realizes_jet
#print axioms Hopf.Ambient.Normal.realizes_jet
#check Hopf.Ambient.Normal.tilt_identity
#print axioms Hopf.Ambient.Normal.tilt_identity
#check Hopf.Ambient.Normal.immersion_eq_point
#print axioms Hopf.Ambient.Normal.immersion_eq_point
#check Hopf.Ambient.Normal.incline_jet
#print axioms Hopf.Ambient.Normal.incline_jet
#check Hopf.Ambient.Normal.d_immersion
#print axioms Hopf.Ambient.Normal.d_immersion
#check Hopf.Ambient.Normal.dd_immersion
#print axioms Hopf.Ambient.Normal.dd_immersion
#check Hopf.Ambient.Normal.lowerGraph_eq
#print axioms Hopf.Ambient.Normal.lowerGraph_eq
#check Hopf.Ambient.Normal.Adapted.hasDerivAt_lowerGraph
#print axioms Hopf.Ambient.Normal.Adapted.hasDerivAt_lowerGraph
#check Hopf.Ambient.Normal.projected_graph
#print axioms Hopf.Ambient.Normal.projected_graph
#check Hopf.Ambient.Normal.connection_lower
#print axioms Hopf.Ambient.Normal.connection_lower
#check Hopf.Ambient.Normal.normalD_eq
#print axioms Hopf.Ambient.Normal.normalD_eq
#check Hopf.Ambient.Normal.dualD_eq
#print axioms Hopf.Ambient.Normal.dualD_eq
#check Hopf.Ambient.Normal.dual_product
#print axioms Hopf.Ambient.Normal.dual_product
#check Hopf.Ambient.Normal.realized_translation
#print axioms Hopf.Ambient.Normal.realized_translation
#check Hopf.Ambient.Normal.smooth_latitudeCutoff
#print axioms Hopf.Ambient.Normal.smooth_latitudeCutoff
#check Hopf.Ambient.Normal.latitudeCutoff_near
#print axioms Hopf.Ambient.Normal.latitudeCutoff_near
#check Hopf.Ambient.Normal.latitudeCutoff_outside
#print axioms Hopf.Ambient.Normal.latitudeCutoff_outside
#check Hopf.Ambient.Normal.jet_weight_lift
#print axioms Hopf.Ambient.Normal.jet_weight_lift
#check Hopf.Ambient.Normal.J_weight_lift
#print axioms Hopf.Ambient.Normal.J_weight_lift
#check Hopf.Ambient.Normal.L_weight_lift
#print axioms Hopf.Ambient.Normal.L_weight_lift
#check Hopf.Ambient.Normal.T_periodic
#print axioms Hopf.Ambient.Normal.T_periodic
#check Hopf.Ambient.Normal.comm_periodic
#print axioms Hopf.Ambient.Normal.comm_periodic
#check Hopf.Ambient.Normal.slope_periodic
#print axioms Hopf.Ambient.Normal.slope_periodic
#check Hopf.Ambient.Normal.supported_prescription
#print axioms Hopf.Ambient.Normal.supported_prescription
