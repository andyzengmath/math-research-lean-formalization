import Hopf

/-!
# Independent import check of background curvature, its zero set and second variation
-/

#print Hopf.Ambient.Frame
#print Hopf.Ambient.cometricOp
#print Hopf.Ambient.starOp
#print Hopf.Ambient.solve3
#print Hopf.Ambient.star
#print Hopf.Ambient.curvNum
#print Hopf.Ambient.sectionValue
#print Hopf.Ambient.sec
#print Hopf.Ambient.Cheeger.Vec
#print Hopf.Ambient.Cheeger.Total
#print Hopf.Ambient.Cheeger.pair
#print Hopf.Ambient.Cheeger.vertical
#print Hopf.Ambient.Cheeger.lift
#print Hopf.Ambient.Cheeger.spin
#print Hopf.Ambient.Cheeger.D
#print Hopf.Ambient.Cheeger.twist
#print Hopf.Ambient.Cheeger.defect
#print Hopf.Ambient.Cheeger.omega
#print Hopf.Ambient.Cheeger.second
#print Hopf.Ambient.Cheeger.position
#print Hopf.Ambient.Cheeger.field
#print Hopf.Ambient.Cheeger.connection
#print Hopf.Ambient.Cheeger.residual
#print Hopf.Ambient.Cheeger.normalPart
#print Hopf.Ambient.Cheeger.crossSq
#print Hopf.Ambient.Cheeger.areas
#print Hopf.Ambient.Cheeger.comm
#print Hopf.Ambient.Cheeger.numerator
#print Hopf.Ambient.Cheeger.curl
#print Hopf.Ambient.Cheeger.aligned
#print Hopf.Ambient.Cheeger.OnTorus
#print Hopf.Ambient.Cheeger.zeroCross
#print Hopf.Ambient.Cheeger.down
#print Hopf.Ambient.Cheeger.energy
#print Hopf.Ambient.Cheeger.areaX
#print Hopf.Ambient.Cheeger.areaY
#print Hopf.Ambient.Cheeger.areaRot
#print Hopf.Ambient.Cheeger.weight
#print Hopf.Ambient.Cheeger.FrameCurve
#print Hopf.Ambient.normalFrames
#print Hopf.Ambient.baseValue
#print Hopf.Ambient.linearValue
#print Hopf.Ambient.quadraticValue
#print Hopf.Ambient.offDiagonal
#print Hopf.Ambient.scaledAt
#print Hopf.Ambient.TorusControl
#print Hopf.Ambient.CurvatureConclusion
#print Hopf.Scaled

#check @Hopf.Ambient.fderiv_lower
#print axioms Hopf.Ambient.fderiv_lower
#check @Hopf.Ambient.Cheeger.lift_derivatives
#print axioms Hopf.Ambient.Cheeger.lift_derivatives
#check @Hopf.Ambient.Cheeger.lift_moment
#print axioms Hopf.Ambient.Cheeger.lift_moment
#check @Hopf.Ambient.Cheeger.lift_tangent
#print axioms Hopf.Ambient.Cheeger.lift_tangent
#check @Hopf.Ambient.Cheeger.lift_metric
#print axioms Hopf.Ambient.Cheeger.lift_metric
#check @Hopf.Ambient.Cheeger.position_smooth
#print axioms Hopf.Ambient.Cheeger.position_smooth
#check @Hopf.Ambient.Cheeger.field_smooth
#print axioms Hopf.Ambient.Cheeger.field_smooth
#check @Hopf.Ambient.Cheeger.field_proj
#print axioms Hopf.Ambient.Cheeger.field_proj
#check @Hopf.Ambient.Cheeger.field_perp
#print axioms Hopf.Ambient.Cheeger.field_perp
#check @Hopf.Ambient.Cheeger.field_moment
#print axioms Hopf.Ambient.Cheeger.field_moment
#check @Hopf.Ambient.Cheeger.field_center
#print axioms Hopf.Ambient.Cheeger.field_center
#check @Hopf.Ambient.Cheeger.field_metric
#print axioms Hopf.Ambient.Cheeger.field_metric
#check @Hopf.Ambient.Cheeger.field_derivatives
#print axioms Hopf.Ambient.Cheeger.field_derivatives
#check @Hopf.Ambient.Cheeger.lift_lower
#print axioms Hopf.Ambient.Cheeger.lift_lower
#check @Hopf.Ambient.Cheeger.lift_lower_d
#print axioms Hopf.Ambient.Cheeger.lift_lower_d
#check @Hopf.Ambient.Cheeger.connection_symm
#print axioms Hopf.Ambient.Cheeger.connection_symm
#check @Hopf.Ambient.Cheeger.tangent_pair
#print axioms Hopf.Ambient.Cheeger.tangent_pair
#check @Hopf.Ambient.Cheeger.residual_orthogonal
#print axioms Hopf.Ambient.Cheeger.residual_orthogonal
#check @Hopf.Ambient.Cheeger.residual_pair
#print axioms Hopf.Ambient.Cheeger.residual_pair
#check @Hopf.Ambient.Cheeger.normal_pair
#print axioms Hopf.Ambient.Cheeger.normal_pair
#check @Hopf.Ambient.Cheeger.normal_orthogonal
#print axioms Hopf.Ambient.Cheeger.normal_orthogonal
#check @Hopf.Ambient.Cheeger.normal_coords
#print axioms Hopf.Ambient.Cheeger.normal_coords
#check @Hopf.Ambient.Cheeger.pair_lift
#print axioms Hopf.Ambient.Cheeger.pair_lift
#check @Hopf.Ambient.Cheeger.horizontal_orthogonal
#print axioms Hopf.Ambient.Cheeger.horizontal_orthogonal
#check @Hopf.Ambient.Cheeger.normal_identification
#print axioms Hopf.Ambient.Cheeger.normal_identification
#check @Hopf.Ambient.Cheeger.lagrange
#print axioms Hopf.Ambient.Cheeger.lagrange
#check @Hopf.Ambient.Cheeger.normal_areas
#print axioms Hopf.Ambient.Cheeger.normal_areas
#check @Hopf.Ambient.Cheeger.split_areas
#print axioms Hopf.Ambient.Cheeger.split_areas
#check @Hopf.Ambient.Cheeger.pair_symm
#print axioms Hopf.Ambient.Cheeger.pair_symm
#check @Hopf.Ambient.Cheeger.pair_add
#print axioms Hopf.Ambient.Cheeger.pair_add
#check @Hopf.Ambient.Cheeger.pair_sub
#print axioms Hopf.Ambient.Cheeger.pair_sub
#check @Hopf.Ambient.Cheeger.pair_smul
#print axioms Hopf.Ambient.Cheeger.pair_smul
#check @Hopf.Ambient.Cheeger.pair_add_right
#print axioms Hopf.Ambient.Cheeger.pair_add_right
#check @Hopf.Ambient.Cheeger.pair_sub_right
#print axioms Hopf.Ambient.Cheeger.pair_sub_right
#check @Hopf.Ambient.Cheeger.pair_smul_right
#print axioms Hopf.Ambient.Cheeger.pair_smul_right
#check @Hopf.Ambient.Cheeger.pair_nonneg
#print axioms Hopf.Ambient.Cheeger.pair_nonneg
#check @Hopf.Ambient.Cheeger.dot_zero_iff
#print axioms Hopf.Ambient.Cheeger.dot_zero_iff
#check @Hopf.Ambient.Cheeger.pair_zero_iff
#print axioms Hopf.Ambient.Cheeger.pair_zero_iff
#check @Hopf.Ambient.Cheeger.pair_vertical
#print axioms Hopf.Ambient.Cheeger.pair_vertical
#check @Hopf.Ambient.Cheeger.defect_swap
#print axioms Hopf.Ambient.Cheeger.defect_swap
#check @Hopf.Ambient.Cheeger.down_lift
#print axioms Hopf.Ambient.Cheeger.down_lift
#check @Hopf.Ambient.Cheeger.independent_lifts
#print axioms Hopf.Ambient.Cheeger.independent_lifts
#check @Hopf.Ambient.Cheeger.torus_of_zero
#print axioms Hopf.Ambient.Cheeger.torus_of_zero
#check @Hopf.Ambient.Cheeger.background_zero_iff_torus
#print axioms Hopf.Ambient.Cheeger.background_zero_iff_torus
#check @Hopf.Ambient.Cheeger.background_positive_iff
#print axioms Hopf.Ambient.Cheeger.background_positive_iff
#check @Hopf.Ambient.Cheeger.vertical_solve
#print axioms Hopf.Ambient.Cheeger.vertical_solve
#check @Hopf.Ambient.Cheeger.solve_nonneg
#print axioms Hopf.Ambient.Cheeger.solve_nonneg
#check @Hopf.Ambient.Cheeger.energy_lower
#print axioms Hopf.Ambient.Cheeger.energy_lower
#check @Hopf.Ambient.Cheeger.energy_nonneg
#print axioms Hopf.Ambient.Cheeger.energy_nonneg
#check @Hopf.Ambient.Cheeger.energy_zero_iff
#print axioms Hopf.Ambient.Cheeger.energy_zero_iff
#check @Hopf.Ambient.Cheeger.curl_square
#print axioms Hopf.Ambient.Cheeger.curl_square
run_cmd do
  let decl ← Lean.getConstInfo ``Hopf.Ambient.Cheeger.weight_pos
  Lean.logInfo m!"{decl.name} : {decl.type}"
#print axioms Hopf.Ambient.Cheeger.weight_pos
#check @Hopf.Ambient.Cheeger.numerator_background
#print axioms Hopf.Ambient.Cheeger.numerator_background
#check @Hopf.Ambient.Cheeger.background_formula
#print axioms Hopf.Ambient.Cheeger.background_formula
#check @Hopf.Ambient.Cheeger.background_nonneg
#print axioms Hopf.Ambient.Cheeger.background_nonneg
#check @Hopf.Ambient.Cheeger.background_zero_iff_cross
#print axioms Hopf.Ambient.Cheeger.background_zero_iff_cross
#check @Hopf.Ambient.Cheeger.lift_smooth
#print axioms Hopf.Ambient.Cheeger.lift_smooth
#check @Hopf.Ambient.Cheeger.areas_smooth
#print axioms Hopf.Ambient.Cheeger.areas_smooth
#check @Hopf.Ambient.Cheeger.weight_smooth
#print axioms Hopf.Ambient.Cheeger.weight_smooth
#check @Hopf.Ambient.Cheeger.common_normal
#print axioms Hopf.Ambient.Cheeger.common_normal
#check @Hopf.Ambient.Cheeger.gauss_numerator
#print axioms Hopf.Ambient.Cheeger.gauss_numerator
#check @Hopf.Ambient.Cheeger.position_center
#print axioms Hopf.Ambient.Cheeger.position_center
#check @Hopf.Ambient.Cheeger.residual_skew
#print axioms Hopf.Ambient.Cheeger.residual_skew
#check @Hopf.Ambient.Cheeger.residual_symmetric
#print axioms Hopf.Ambient.Cheeger.residual_symmetric
#check @Hopf.Ambient.Cheeger.curl_pairing
#print axioms Hopf.Ambient.Cheeger.curl_pairing
#check @Hopf.Ambient.Cheeger.comm_pair
#print axioms Hopf.Ambient.Cheeger.comm_pair
#check @Hopf.Ambient.Cheeger.lift_curvature
#print axioms Hopf.Ambient.Cheeger.lift_curvature
#check @Hopf.Ambient.Cheeger.aligned_down
#print axioms Hopf.Ambient.Cheeger.aligned_down
#check @Hopf.Ambient.Cheeger.zero_of_torus
#print axioms Hopf.Ambient.Cheeger.zero_of_torus
#check @Hopf.Ambient.Cheeger.D_smooth
#print axioms Hopf.Ambient.Cheeger.D_smooth
#check @Hopf.Ambient.Cheeger.pair_derivative
#print axioms Hopf.Ambient.Cheeger.pair_derivative
#check @Hopf.Ambient.Cheeger.moving_commutator
#print axioms Hopf.Ambient.Cheeger.moving_commutator
#check @Hopf.Ambient.Cheeger.energy_second
#print axioms Hopf.Ambient.Cheeger.energy_second
#check @Hopf.Ambient.Cheeger.background_second
#print axioms Hopf.Ambient.Cheeger.background_second
#check @Hopf.Ambient.Cheeger.background_second_zero_iff
#print axioms Hopf.Ambient.Cheeger.background_second_zero_iff
#check @Hopf.Ambient.background_limit
#print axioms Hopf.Ambient.background_limit
#check @Hopf.Ambient.torus_control_iff_low
#print axioms Hopf.Ambient.torus_control_iff_low
#check @Hopf.Ambient.torus_control_iff_spatial
#print axioms Hopf.Ambient.torus_control_iff_spatial
#check @Hopf.Ambient.theoremI_of_torus_control
#print axioms Hopf.Ambient.theoremI_of_torus_control
