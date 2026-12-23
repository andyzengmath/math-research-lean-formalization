import Hopf

/-!
# Independent check of the pointwise shear derivative criterion
-/

#print Hopf.Ambient.Frame
#print Hopf.Ambient.E
#print Hopf.Ambient.V6
#print Hopf.Ambient.V3
#print Hopf.Ambient.unitSphereProduct
#print Hopf.Ambient.tangentAt
#print Hopf.Ambient.Independent
#print Hopf.Ambient.eC
#print Hopf.Ambient.dot
#print Hopf.Ambient.dot6
#print Hopf.Ambient.cross
#print Hopf.Ambient.Eu
#print Hopf.Ambient.Ev
#print Hopf.Ambient.zs
#print Hopf.Ambient.zt
#print Hopf.Ambient.chart
#print Hopf.Ambient.chart3
#print Hopf.Ambient.chartInv
#print Hopf.Ambient.chartInv3
#print Hopf.Ambient.proj
#print Hopf.Ambient.Admissible
#print Hopf.Ambient.normalFrames
#print Hopf.Ambient.offDiagonal
#print Hopf.Ambient.Form
#print Hopf.Ambient.Symmetric
#print Hopf.Ambient.Positive
#print Hopf.Ambient.Cheeger.Vec
#print Hopf.Ambient.Cheeger.Four
#print Hopf.Ambient.Cheeger.Columns
#print Hopf.Ambient.Cheeger.columns
#print Hopf.Ambient.Cheeger.aligned
#print Hopf.Ambient.Cheeger.FrameCurve
#print Hopf.Ambient.Cheeger.frameSpeed
#print Hopf.Ambient.Cheeger.admissibleFlags
#print Hopf.Ambient.Cheeger.frameMap
#print Hopf.Ambient.Cheeger.frameSpace
#print Hopf.Ambient.chartMetric
#print Hopf.Ambient.gamma
#print Hopf.Ambient.curvNum
#print Hopf.Ambient.areaSq
#print Hopf.Ambient.sectionValue
#print Hopf.Ambient.sec
#print Hopf.Ambient.Deformation.displace
#print Hopf.Ambient.Deformation.verticalSq
#print Hopf.Ambient.Deformation.heightSq
#print Hopf.Ambient.Deformation.heightBound
#print Hopf.Ambient.Deformation.HeightComparison
#print Hopf.Ambient.Cheeger.torusSpace
#print Hopf.Ambient.Cheeger.OnTorus
#print Hopf.Ambient.Cheeger.torusVelocity
#print Hopf.Ambient.Cheeger.sphereEquations
#print Hopf.Ambient.Cheeger.levelEquations
#print Hopf.Ambient.Cheeger.areaTriple
#print Hopf.Ambient.Cheeger.screen
#print Hopf.Ambient.Cheeger.constraintMap
#print Hopf.Ambient.equatorFrame
#print Hopf.Ambient.axisFrame
#print Hopf.Ambient.shear
#print Hopf.Ambient.L
#print Hopf.Ambient.lam
#print Hopf.Ambient.sheared
#print Hopf.Ambient.curve
#print Hopf.Ambient.firstCoeff
#print Hopf.Ambient.secondCoeff
#print Hopf.Ambient.baseValue
#print Hopf.Ambient.linearValue
#print Hopf.Ambient.quadraticValue
#print Hopf.Ambient.scaledAt
#print Hopf.Scaled
#print Hopf.Ambient.ScaledControl
#print Hopf.Ambient.SpatialBounds
#print Hopf.Ambient.CurvatureConclusion
#print Hopf.Ambient.Deformation.heights
#print Hopf.Ambient.Deformation.liftHeights
#print Hopf.Ambient.Deformation.equatorSpace
#print Hopf.Ambient.Deformation.equatorVelocity
#print Hopf.Ambient.Deformation.SamePlane
#print Hopf.Ambient.Deformation.EquatorialControl
#print Hopf.Ambient.Deformation.shearSlope
#print Hopf.Ambient.Deformation.jetZero
#print Hopf.Ambient.Deformation.tiltHeights
#print Hopf.Ambient.Deformation.ShearJets
#print Hopf.Ambient.Deformation.EquatorialJets
#print Hopf.Ambient.Deformation.CenterJets
#print Hopf.Ambient.Deformation.equatorCorrection
#print Hopf.Ambient.Deformation.flatResidual
#print Hopf.Ambient.Deformation.TangentBounds
#print Hopf.Ambient.Deformation.ShearError
#print Hopf.Ambient.Deformation.AngularJets
#print Hopf.Ambient.Deformation.slopeJet
#print Hopf.Ambient.Deformation.tiltA
#print Hopf.Ambient.Deformation.tiltB
#print Hopf.Ambient.Deformation.tiltPair
#print Hopf.Ambient.Deformation.verticalSlope
#print Hopf.Ambient.Deformation.DirectionalJets
#print Hopf.Ambient.Deformation.RotationJets

#check @Hopf.Ambient.Cheeger.level_kernel_of_surjective
#print axioms Hopf.Ambient.Cheeger.level_kernel_of_surjective
#check @Hopf.Ambient.Deformation.frameSpace_eq_kernel
#print axioms Hopf.Ambient.Deformation.frameSpace_eq_kernel
#check @Hopf.Ambient.Deformation.area_norm_sq_le
#print axioms Hopf.Ambient.Deformation.area_norm_sq_le
#check @Hopf.Ambient.Deformation.time_jet_bound
#print axioms Hopf.Ambient.Deformation.time_jet_bound
#check @Hopf.Ambient.Deformation.spatial_taylor
#print axioms Hopf.Ambient.Deformation.spatial_taylor
#check @Hopf.Ambient.Deformation.kernel_distance
#print axioms Hopf.Ambient.Deformation.kernel_distance
#check @Hopf.Ambient.Deformation.sheared_basis
#print axioms Hopf.Ambient.Deformation.sheared_basis
#check @Hopf.Ambient.Deformation.curve_equator_basis
#print axioms Hopf.Ambient.Deformation.curve_equator_basis
#check @Hopf.Ambient.Deformation.equatorial_linear
#print axioms Hopf.Ambient.Deformation.equatorial_linear
#check @Hopf.Ambient.Deformation.linear_smooth_at
#print axioms Hopf.Ambient.Deformation.linear_smooth_at
#check @Hopf.Ambient.Deformation.shearSlope_equator
#print axioms Hopf.Ambient.Deformation.shearSlope_equator
#check @Hopf.Ambient.Deformation.shearSlope_heights
#print axioms Hopf.Ambient.Deformation.shearSlope_heights
#check @Hopf.Ambient.Deformation.lift_in_torus
#print axioms Hopf.Ambient.Deformation.lift_in_torus
#check @Hopf.Ambient.Deformation.equatorial_torus
#print axioms Hopf.Ambient.Deformation.equatorial_torus
#check @Hopf.Ambient.Deformation.equatorSpace_le_torus
#print axioms Hopf.Ambient.Deformation.equatorSpace_le_torus
#check @Hopf.Ambient.Deformation.tiltHeights_range
#print axioms Hopf.Ambient.Deformation.tiltHeights_range
#check @Hopf.Ambient.Deformation.finrank_tiltHeights
#print axioms Hopf.Ambient.Deformation.finrank_tiltHeights
#check @Hopf.Ambient.Deformation.frame_jets
#print axioms Hopf.Ambient.Deformation.frame_jets
#check @Hopf.Ambient.Deformation.torus_jets
#print axioms Hopf.Ambient.Deformation.torus_jets
#check @Hopf.Ambient.Deformation.approximate_kernel
#print axioms Hopf.Ambient.Deformation.approximate_kernel
#check @Hopf.Ambient.Deformation.spatial_derivative_smooth

#print axioms Hopf.Ambient.Deformation.spatial_derivative_smooth

#check @Hopf.Ambient.Deformation.spatial_slice
#print axioms Hopf.Ambient.Deformation.spatial_slice
#check @Hopf.Ambient.Deformation.slope_time_bound
#print axioms Hopf.Ambient.Deformation.slope_time_bound
#check @Hopf.Ambient.Deformation.quadratic_time_bound
#print axioms Hopf.Ambient.Deformation.quadratic_time_bound
#check @Hopf.Ambient.Deformation.center_jet_bounds
#print axioms Hopf.Ambient.Deformation.center_jet_bounds
#check @Hopf.Ambient.Deformation.equatorCorrection_limit
#print axioms Hopf.Ambient.Deformation.equatorCorrection_limit
#check @Hopf.Ambient.Deformation.equator_correction
#print axioms Hopf.Ambient.Deformation.equator_correction
#check @Hopf.Ambient.Deformation.flat_level_zero
#print axioms Hopf.Ambient.Deformation.flat_level_zero
#check @Hopf.Ambient.Deformation.residual_energy
#print axioms Hopf.Ambient.Deformation.residual_energy
#check @Hopf.Ambient.Deformation.tangent_bounds
#print axioms Hopf.Ambient.Deformation.tangent_bounds
#check @Hopf.Ambient.Deformation.jet_slope_bound
#print axioms Hopf.Ambient.Deformation.jet_slope_bound
#check @Hopf.Ambient.Deformation.jet_absorption
#print axioms Hopf.Ambient.Deformation.jet_absorption
#check @Hopf.Ambient.Deformation.shear_error_near
#print axioms Hopf.Ambient.Deformation.shear_error_near
#check @Hopf.Ambient.Deformation.corrected_energy
#print axioms Hopf.Ambient.Deformation.corrected_energy
#check @Hopf.Ambient.Deformation.scaled_of_jets
#print axioms Hopf.Ambient.Deformation.scaled_of_jets
#check @Hopf.Ambient.Deformation.equatorial_control_of_jets
#print axioms Hopf.Ambient.Deformation.equatorial_control_of_jets
#check @Hopf.Ambient.Deformation.theoremI_of_equatorial_jets
#print axioms Hopf.Ambient.Deformation.theoremI_of_equatorial_jets
#check @Hopf.Ambient.Deformation.SamePlane.symm
#print axioms Hopf.Ambient.Deformation.SamePlane.symm
#check @Hopf.Ambient.Deformation.SamePlane.sheared_eq
#print axioms Hopf.Ambient.Deformation.SamePlane.sheared_eq
#check @Hopf.Ambient.Deformation.SamePlane.onTorus
#print axioms Hopf.Ambient.Deformation.SamePlane.onTorus
#check @Hopf.Ambient.Deformation.rebase_curve
#print axioms Hopf.Ambient.Deformation.rebase_curve
#check @Hopf.Ambient.Deformation.slope_rebase
#print axioms Hopf.Ambient.Deformation.slope_rebase
#check @Hopf.Ambient.Deformation.SamePlane.quadratic_eq
#print axioms Hopf.Ambient.Deformation.SamePlane.quadratic_eq
#check @Hopf.Ambient.Deformation.shearJets_rebase
#print axioms Hopf.Ambient.Deformation.shearJets_rebase
#check @Hopf.Ambient.Deformation.angular_height
#print axioms Hopf.Ambient.Deformation.angular_height
#check @Hopf.Ambient.Deformation.angular_jets_iff
#print axioms Hopf.Ambient.Deformation.angular_jets_iff
#check @Hopf.Ambient.Deformation.axis_quadratic_jet
#print axioms Hopf.Ambient.Deformation.axis_quadratic_jet
#check @Hopf.Ambient.Deformation.theoremI_of_angular_jets
#print axioms Hopf.Ambient.Deformation.theoremI_of_angular_jets
#check @Hopf.Ambient.Deformation.angular_normal
#print axioms Hopf.Ambient.Deformation.angular_normal
#check @Hopf.Ambient.Deformation.slopeJet_apply
#print axioms Hopf.Ambient.Deformation.slopeJet_apply
#check @Hopf.Ambient.Deformation.tiltA_realized
#print axioms Hopf.Ambient.Deformation.tiltA_realized
#check @Hopf.Ambient.Deformation.tiltB_realized
#print axioms Hopf.Ambient.Deformation.tiltB_realized
#check @Hopf.Ambient.Deformation.tiltPair_injective
#print axioms Hopf.Ambient.Deformation.tiltPair_injective
#check @Hopf.Ambient.Deformation.tilt_decomposition
#print axioms Hopf.Ambient.Deformation.tilt_decomposition
#check @Hopf.Ambient.Deformation.tilt_pair_zero
#print axioms Hopf.Ambient.Deformation.tilt_pair_zero
#check @Hopf.Ambient.Deformation.height_functional_zero
#print axioms Hopf.Ambient.Deformation.height_functional_zero
#check @Hopf.Ambient.Deformation.tilt_span
#print axioms Hopf.Ambient.Deformation.tilt_span
#check @Hopf.Ambient.Deformation.directional_jets_iff
#print axioms Hopf.Ambient.Deformation.directional_jets_iff
#check @Hopf.Ambient.Deformation.angular_tilts
#print axioms Hopf.Ambient.Deformation.angular_tilts
#check @Hopf.Ambient.Deformation.rotation_jets_iff
#print axioms Hopf.Ambient.Deformation.rotation_jets_iff
#check @Hopf.Ambient.Deformation.scaled_control_of_rotation_jets
#print axioms Hopf.Ambient.Deformation.scaled_control_of_rotation_jets
#check @Hopf.Ambient.Deformation.theoremI_of_rotation_jets
#print axioms Hopf.Ambient.Deformation.theoremI_of_rotation_jets
