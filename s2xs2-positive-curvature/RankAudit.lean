import Hopf

/-!
# Independent import check for the area differential and the regular equations
-/

#print Hopf.Ambient.Frame
#print Hopf.Ambient.Independent
#print Hopf.Ambient.unitSphereProduct
#print Hopf.Ambient.tangentAt
#print Hopf.Ambient.sec
#print Hopf.Ambient.normalFrames
#print Hopf.Ambient.Cheeger.Vec
#print Hopf.Ambient.Cheeger.Total
#print Hopf.Ambient.Cheeger.lift
#print Hopf.Ambient.Cheeger.aligned
#print Hopf.Ambient.Cheeger.OnTorus
#print Hopf.Ambient.Cheeger.areaX
#print Hopf.Ambient.Cheeger.areaY
#print Hopf.Ambient.Cheeger.areaRot
#print Hopf.Ambient.Cheeger.FrameCurve
#print Hopf.Ambient.Cheeger.moment
#print Hopf.Ambient.Cheeger.axial
#print Hopf.Ambient.Cheeger.tangentRate
#print Hopf.Ambient.Cheeger.flagRate
#print Hopf.Ambient.Cheeger.axisRate
#print Hopf.Ambient.Cheeger.crossRate
#print Hopf.Ambient.Cheeger.areaRate
#print Hopf.Ambient.Cheeger.transverse
#print Hopf.Ambient.Cheeger.Through
#print Hopf.Ambient.Cheeger.flags
#print Hopf.Ambient.Cheeger.projectFlags
#print Hopf.Ambient.Cheeger.flagAreas
#print Hopf.Ambient.Cheeger.areaTriple
#print Hopf.Ambient.Cheeger.Columns
#print Hopf.Ambient.Cheeger.columns
#print Hopf.Ambient.Cheeger.angularColumns
#print Hopf.Ambient.Cheeger.frameSpeed
#print Hopf.Ambient.Cheeger.flagSpeed
#print Hopf.Ambient.Cheeger.areaSpeed
#print Hopf.Ambient.Cheeger.encode
#print Hopf.Ambient.Cheeger.decode
#print Hopf.Ambient.Cheeger.Four
#print Hopf.Ambient.Cheeger.screen
#print Hopf.Ambient.Cheeger.visible
#print Hopf.Ambient.Cheeger.transverseMap
#print Hopf.Ambient.Cheeger.torusVelocity
#print Hopf.Ambient.Cheeger.areaNormSq
#print Hopf.Ambient.Cheeger.constraintMap
#print Hopf.Ambient.Cheeger.flagSpace
#print Hopf.Ambient.Cheeger.areaRateMap
#print Hopf.Ambient.Cheeger.admissibleFlags
#print Hopf.Ambient.Cheeger.frameMap
#print Hopf.Ambient.Cheeger.areaMap
#print Hopf.Ambient.Cheeger.frameSpace
#print Hopf.Ambient.Cheeger.torusSpace
#print Hopf.Ambient.Cheeger.sphereEquations
#print Hopf.Ambient.Cheeger.levelEquations

#check @Hopf.Ambient.Cheeger.lift_flag_pair
#print axioms Hopf.Ambient.Cheeger.lift_flag_pair
#check @Hopf.Ambient.Cheeger.moment_tangent
#print axioms Hopf.Ambient.Cheeger.moment_tangent
#check @Hopf.Ambient.Cheeger.flags_tangent
#print axioms Hopf.Ambient.Cheeger.flags_tangent
#check @Hopf.Ambient.Cheeger.projectFlags_tangent
#print axioms Hopf.Ambient.Cheeger.projectFlags_tangent
#check @Hopf.Ambient.Cheeger.lift_down
#print axioms Hopf.Ambient.Cheeger.lift_down
#check @Hopf.Ambient.Cheeger.project_flags
#print axioms Hopf.Ambient.Cheeger.project_flags
#check @Hopf.Ambient.Cheeger.flags_project
#print axioms Hopf.Ambient.Cheeger.flags_project
#check @Hopf.Ambient.Cheeger.areas_eq_flags
#print axioms Hopf.Ambient.Cheeger.areas_eq_flags
#check @Hopf.Ambient.Cheeger.axial_project
#print axioms Hopf.Ambient.Cheeger.axial_project
#check @Hopf.Ambient.Cheeger.flag_basis
#print axioms Hopf.Ambient.Cheeger.flag_basis
#check @Hopf.Ambient.Cheeger.areaRate_kernel
#print axioms Hopf.Ambient.Cheeger.areaRate_kernel
#check @Hopf.Ambient.Cheeger.derivFst
#print axioms Hopf.Ambient.Cheeger.derivFst
#check @Hopf.Ambient.Cheeger.derivSnd
#print axioms Hopf.Ambient.Cheeger.derivSnd
#check @Hopf.Ambient.Cheeger.derivDot
#print axioms Hopf.Ambient.Cheeger.derivDot
#check @Hopf.Ambient.Cheeger.flagRate_realized
#print axioms Hopf.Ambient.Cheeger.flagRate_realized
#check @Hopf.Ambient.Cheeger.areaRate_range
#print axioms Hopf.Ambient.Cheeger.areaRate_range
#check @Hopf.Ambient.Cheeger.axisRate_realized
#print axioms Hopf.Ambient.Cheeger.axisRate_realized
#check @Hopf.Ambient.Cheeger.columns_smooth_iff
#print axioms Hopf.Ambient.Cheeger.columns_smooth_iff
#check @Hopf.Ambient.Cheeger.flags_smooth
#print axioms Hopf.Ambient.Cheeger.flags_smooth
#check @Hopf.Ambient.Cheeger.projectFlags_smooth
#print axioms Hopf.Ambient.Cheeger.projectFlags_smooth
#check @Hopf.Ambient.Cheeger.angularColumns_smooth
#print axioms Hopf.Ambient.Cheeger.angularColumns_smooth
#check @Hopf.Ambient.Cheeger.decode_flags
#print axioms Hopf.Ambient.Cheeger.decode_flags
#check @Hopf.Ambient.Cheeger.decode_smooth
#print axioms Hopf.Ambient.Cheeger.decode_smooth
#check @Hopf.Ambient.Cheeger.encode_smooth
#print axioms Hopf.Ambient.Cheeger.encode_smooth
#check @Hopf.Ambient.Cheeger.flagSpeed_eq
#print axioms Hopf.Ambient.Cheeger.flagSpeed_eq
#check @Hopf.Ambient.Cheeger.frameSpeed_eq
#print axioms Hopf.Ambient.Cheeger.frameSpeed_eq
#check @Hopf.Ambient.Cheeger.frameSpeed_iff
#print axioms Hopf.Ambient.Cheeger.frameSpeed_iff
#check @Hopf.Ambient.Cheeger.flagSpeed_valid
#print axioms Hopf.Ambient.Cheeger.flagSpeed_valid
#check @Hopf.Ambient.Cheeger.areaSpeed_eq
#print axioms Hopf.Ambient.Cheeger.areaSpeed_eq
#check @Hopf.Ambient.Cheeger.areaSpeed_eq_of_frameSpeed
#print axioms Hopf.Ambient.Cheeger.areaSpeed_eq_of_frameSpeed
#check @Hopf.Ambient.Cheeger.areaSpeed_components
#print axioms Hopf.Ambient.Cheeger.areaSpeed_components
#check @Hopf.Ambient.Cheeger.second_zero_iff_areaSpeed
#print axioms Hopf.Ambient.Cheeger.second_zero_iff_areaSpeed
#check @Hopf.Ambient.Cheeger.independent_near_columns
#print axioms Hopf.Ambient.Cheeger.independent_near_columns
#check @Hopf.Ambient.Cheeger.project_curve
#print axioms Hopf.Ambient.Cheeger.project_curve
#check @Hopf.Ambient.Cheeger.flagSpeed_realized
#print axioms Hopf.Ambient.Cheeger.flagSpeed_realized
#check @Hopf.Ambient.Cheeger.areaSpeed_range
#print axioms Hopf.Ambient.Cheeger.areaSpeed_range
#check @Hopf.Ambient.Cheeger.screen_left_inverse
#print axioms Hopf.Ambient.Cheeger.screen_left_inverse
#check @Hopf.Ambient.Cheeger.transverseMap_injective
#print axioms Hopf.Ambient.Cheeger.transverseMap_injective
#check @Hopf.Ambient.Cheeger.orthogonal_expansion
#print axioms Hopf.Ambient.Cheeger.orthogonal_expansion
#check @Hopf.Ambient.Cheeger.transverseMap_range
#print axioms Hopf.Ambient.Cheeger.transverseMap_range
#check @Hopf.Ambient.Cheeger.area_rank_four
#print axioms Hopf.Ambient.Cheeger.area_rank_four
#check @Hopf.Ambient.Cheeger.areaSpeed_zero_iff_torusVelocity
#print axioms Hopf.Ambient.Cheeger.areaSpeed_zero_iff_torusVelocity
#check @Hopf.Ambient.Cheeger.second_zero_iff_torusVelocity
#print axioms Hopf.Ambient.Cheeger.second_zero_iff_torusVelocity
#check @Hopf.Ambient.Cheeger.second_pos_iff_transverse
#print axioms Hopf.Ambient.Cheeger.second_pos_iff_transverse
#check @Hopf.Ambient.Cheeger.weight_lower
#print axioms Hopf.Ambient.Cheeger.weight_lower
#check @Hopf.Ambient.Cheeger.background_lower
#print axioms Hopf.Ambient.Cheeger.background_lower
#check @Hopf.Ambient.Cheeger.second_lower
#print axioms Hopf.Ambient.Cheeger.second_lower
#check @Hopf.Ambient.Cheeger.mem_flagSpace
#print axioms Hopf.Ambient.Cheeger.mem_flagSpace
#check @Hopf.Ambient.Cheeger.constraint_surjective
#print axioms Hopf.Ambient.Cheeger.constraint_surjective
#check @Hopf.Ambient.Cheeger.finrank_flagSpace
#print axioms Hopf.Ambient.Cheeger.finrank_flagSpace
#check @Hopf.Ambient.Cheeger.areaRateMap_apply
#print axioms Hopf.Ambient.Cheeger.areaRateMap_apply
#check @Hopf.Ambient.Cheeger.finrank_admissibleFlags
#print axioms Hopf.Ambient.Cheeger.finrank_admissibleFlags
#check @Hopf.Ambient.Cheeger.frameMap_injective
#print axioms Hopf.Ambient.Cheeger.frameMap_injective
#check @Hopf.Ambient.Cheeger.mem_frameSpace
#print axioms Hopf.Ambient.Cheeger.mem_frameSpace
#check @Hopf.Ambient.Cheeger.mem_areaRange
#print axioms Hopf.Ambient.Cheeger.mem_areaRange
#check @Hopf.Ambient.Cheeger.mem_torusSpace
#print axioms Hopf.Ambient.Cheeger.mem_torusSpace
#check @Hopf.Ambient.Cheeger.finrank_frameSpace
#print axioms Hopf.Ambient.Cheeger.finrank_frameSpace
#check @Hopf.Ambient.Cheeger.finrank_areaMap
#print axioms Hopf.Ambient.Cheeger.finrank_areaMap
#check @Hopf.Ambient.Cheeger.finrank_torusSpace
#print axioms Hopf.Ambient.Cheeger.finrank_torusSpace
#check @Hopf.Ambient.Cheeger.torus_codimension_four
#print axioms Hopf.Ambient.Cheeger.torus_codimension_four
#check @Hopf.Ambient.Cheeger.second_zero_iff_mem_torusSpace
#print axioms Hopf.Ambient.Cheeger.second_zero_iff_mem_torusSpace
#check @Hopf.Ambient.Cheeger.axial_visible
#print axioms Hopf.Ambient.Cheeger.axial_visible
#check @Hopf.Ambient.Cheeger.screen_zero_iff
#print axioms Hopf.Ambient.Cheeger.screen_zero_iff
#check @Hopf.Ambient.Cheeger.sphereEquations_zero
#print axioms Hopf.Ambient.Cheeger.sphereEquations_zero
#check @Hopf.Ambient.Cheeger.sphereEquations_smooth
#print axioms Hopf.Ambient.Cheeger.sphereEquations_smooth
#check @Hopf.Ambient.Cheeger.sphereEquations_deriv
#print axioms Hopf.Ambient.Cheeger.sphereEquations_deriv
#check @Hopf.Ambient.Cheeger.sphereEquations_fderiv
#print axioms Hopf.Ambient.Cheeger.sphereEquations_fderiv
#check @Hopf.Ambient.Cheeger.sphereEquations_surjective
#print axioms Hopf.Ambient.Cheeger.sphereEquations_surjective
#check @Hopf.Ambient.Cheeger.level_frame
#print axioms Hopf.Ambient.Cheeger.level_frame
#check @Hopf.Ambient.Cheeger.level_smooth
#print axioms Hopf.Ambient.Cheeger.level_smooth
#check @Hopf.Ambient.Cheeger.level_first
#print axioms Hopf.Ambient.Cheeger.level_first
#check @Hopf.Ambient.Cheeger.level_along_frame
#print axioms Hopf.Ambient.Cheeger.level_along_frame
#check @Hopf.Ambient.Cheeger.level_surjective
#print axioms Hopf.Ambient.Cheeger.level_surjective
#check @Hopf.Ambient.Cheeger.level_kernel
#print axioms Hopf.Ambient.Cheeger.level_kernel
#check @Hopf.Ambient.Cheeger.visible_near
#print axioms Hopf.Ambient.Cheeger.visible_near
#check @Hopf.Ambient.Cheeger.areaTriple_zero_iff
#print axioms Hopf.Ambient.Cheeger.areaTriple_zero_iff
#check @Hopf.Ambient.Cheeger.level_zero_iff
#print axioms Hopf.Ambient.Cheeger.level_zero_iff
#check @Hopf.Ambient.Cheeger.regular_level
#print axioms Hopf.Ambient.Cheeger.regular_level
