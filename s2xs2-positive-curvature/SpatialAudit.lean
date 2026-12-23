import Hopf

/-!
# Independent check of the coefficient inequalities and the compactness reduction
-/

#print Hopf.rDeriv
#print Hopf.Constants
#print Hopf.Within
#print Hopf.Local
#print Hopf.Reduced
#print Hopf.Scaled
#print Hopf.Ambient.Frame
#print Hopf.Ambient.unitSphereProduct
#print Hopf.Ambient.tangentAt
#print Hopf.Ambient.normalFrames
#print Hopf.Ambient.offDiagonal
#print Hopf.Ambient.sheared
#print Hopf.Ambient.curve
#print Hopf.Ambient.firstCoeff
#print Hopf.Ambient.secondCoeff
#print Hopf.Ambient.baseValue
#print Hopf.Ambient.linearValue
#print Hopf.Ambient.quadraticValue
#print Hopf.Ambient.scaledAt
#print Hopf.Ambient.SpatialBounds
#print Hopf.Ambient.ScaledControl
#print Hopf.Ambient.LocalControl
#print Hopf.Ambient.LowControl
#print Hopf.Ambient.LocalFailure
#print Hopf.Ambient.CurvatureConclusion

#check @Hopf.smooth_rDeriv
#print axioms Hopf.smooth_rDeriv
#check @Hopf.Scaled.nonneg
#print axioms Hopf.Scaled.nonneg
#check @Hopf.Scaled.mono
#print axioms Hopf.Scaled.mono
#check @Hopf.local_of_scaled
#print axioms Hopf.local_of_scaled
#check @Hopf.scaled_of_local
#print axioms Hopf.scaled_of_local
#check @Hopf.Ambient.smooth_sheared_at
#print axioms Hopf.Ambient.smooth_sheared_at
#check @Hopf.Ambient.offDiagonal_dense
#print axioms Hopf.Ambient.offDiagonal_dense
#check @Hopf.Ambient.normalize_coefficients
#print axioms Hopf.Ambient.normalize_coefficients
#check @Hopf.Ambient.coefficients_smooth
#print axioms Hopf.Ambient.coefficients_smooth
#check @Hopf.Ambient.scaled_near_positive
#print axioms Hopf.Ambient.scaled_near_positive
#check @Hopf.Ambient.scaled_of_closure
#print axioms Hopf.Ambient.scaled_of_closure
#check @Hopf.Ambient.uniform_offDiagonal
#print axioms Hopf.Ambient.uniform_offDiagonal
#check @Hopf.Ambient.scaledControl_of_local
#print axioms Hopf.Ambient.scaledControl_of_local
#check @Hopf.Ambient.spatial_of_scaled
#print axioms Hopf.Ambient.spatial_of_scaled
#check @Hopf.Ambient.theoremI_of_local_control
#print axioms Hopf.Ambient.theoremI_of_local_control
#check @Hopf.Ambient.scaled_exterior
#print axioms Hopf.Ambient.scaled_exterior
#check @Hopf.Ambient.local_control_of_low
#print axioms Hopf.Ambient.local_control_of_low
#check @Hopf.Ambient.low_of_spatial
#print axioms Hopf.Ambient.low_of_spatial
#check @Hopf.Ambient.low_control_iff_spatial
#print axioms Hopf.Ambient.low_control_iff_spatial
#check @Hopf.Ambient.low_control_iff_scaled
#print axioms Hopf.Ambient.low_control_iff_scaled
#check @Hopf.Ambient.minimum_below_cutoff
#print axioms Hopf.Ambient.minimum_below_cutoff
#check @Hopf.Ambient.failure_iff
#print axioms Hopf.Ambient.failure_iff
#check @Hopf.Ambient.failure_iff_no_spatial_estimate
#print axioms Hopf.Ambient.failure_iff_no_spatial_estimate
#check @Hopf.Ambient.failure_of_not_conclusion
#print axioms Hopf.Ambient.failure_of_not_conclusion
#check @Hopf.Ambient.theoremI_of_low_control
#print axioms Hopf.Ambient.theoremI_of_low_control
