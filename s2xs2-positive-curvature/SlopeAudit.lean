import Hopf

/-!
# Independent check of the curvature on four-slope graphs at the background
-/

#print Hopf.Ambient.Frame
#print Hopf.Ambient.unitSphereProduct
#print Hopf.Ambient.tangentAt
#print Hopf.Ambient.Independent
#print Hopf.Ambient.torusVector
#print Hopf.Ambient.dot
#print Hopf.Ambient.cross
#print Hopf.Ambient.Cheeger.Vec
#print Hopf.Ambient.Cheeger.Total
#print Hopf.Ambient.Cheeger.axial
#print Hopf.Ambient.Cheeger.lift
#print Hopf.Ambient.Cheeger.areaX
#print Hopf.Ambient.Cheeger.areaY
#print Hopf.Ambient.Cheeger.areaRot
#print Hopf.Ambient.Cheeger.energy
#print Hopf.Ambient.Cheeger.numerator
#print Hopf.Ambient.Cheeger.OnTorus
#print Hopf.Ambient.Cheeger.Columns
#print Hopf.Ambient.Cheeger.frameSpace
#print Hopf.Ambient.Cheeger.torusSpace
#print Hopf.Ambient.Cheeger.Four
#print Hopf.Ambient.Cheeger.frameSpeed
#print Hopf.Ambient.Cheeger.FrameCurve
#print Hopf.Ambient.areaSq
#print Hopf.Ambient.sectionValue
#print Hopf.Ambient.sec
#print Hopf.Ambient.Deformation.Anchor
#print Hopf.Ambient.Deformation.anchors
#print Hopf.Ambient.Deformation.tiltSq
#print Hopf.Ambient.Deformation.fixedCoefficient
#print Hopf.Profile.q11
#print Hopf.Profile.q12
#print Hopf.Profile.q22
#print Hopf.Profile.slopeForm
#print Hopf.Profile.ell1
#print Hopf.Profile.ell2
#print Hopf.Profile.t0
#print Hopf.Profile.slopeNumerator
#print Hopf.Ambient.Slope.dColumn
#print Hopf.Ambient.Slope.eColumn
#print Hopf.Ambient.Slope.liftScale
#print Hopf.Ambient.Slope.horizE
#print Hopf.Ambient.Slope.rotationArea
#print Hopf.Ambient.Slope.channel
#print Hopf.Ambient.Slope.graph
#print Hopf.Ambient.Slope.quadratic
#print Hopf.Ambient.Slope.quartic
#print Hopf.Ambient.Slope.gram
#print Hopf.Ambient.Slope.mixed
#print Hopf.Ambient.Slope.slopeVector

#check @Hopf.Ambient.Slope.graph_curve
#print axioms Hopf.Ambient.Slope.graph_curve
#check @Hopf.Ambient.Slope.horizontal
#print axioms Hopf.Ambient.Slope.horizontal
#check @Hopf.Ambient.Slope.energy_split
#print axioms Hopf.Ambient.Slope.energy_split
#check @Hopf.Ambient.Slope.lift_areas
#print axioms Hopf.Ambient.Slope.lift_areas
#check @Hopf.Ambient.Slope.channel_eq
#print axioms Hopf.Ambient.Slope.channel_eq
#check @Hopf.Ambient.Slope.residual_eq
#print axioms Hopf.Ambient.Slope.residual_eq
#check @Hopf.Ambient.Slope.quartic_nonneg
#print axioms Hopf.Ambient.Slope.quartic_nonneg
#check @Hopf.Ambient.Slope.quadratic_nonneg
#print axioms Hopf.Ambient.Slope.quadratic_nonneg
#check @Hopf.Ambient.Slope.quadratic_zero
#print axioms Hopf.Ambient.Slope.quadratic_zero
#check @Hopf.Ambient.Slope.graph_gram
#print axioms Hopf.Ambient.Slope.graph_gram
#check @Hopf.Ambient.Slope.gram_zero
#print axioms Hopf.Ambient.Slope.gram_zero
#check @Hopf.Ambient.Slope.gram_pos
#print axioms Hopf.Ambient.Slope.gram_pos
#check @Hopf.Ambient.Slope.numerator_margin
#print axioms Hopf.Ambient.Slope.numerator_margin
#check @Hopf.Ambient.Slope.slope_margin
#print axioms Hopf.Ambient.Slope.slope_margin
#check @Hopf.Ambient.Slope.bounds
#print axioms Hopf.Ambient.Slope.bounds
#check @Hopf.Ambient.Slope.graph_numerator
#print axioms Hopf.Ambient.Slope.graph_numerator
#check @Hopf.Ambient.Slope.graph_numerator_lower
#print axioms Hopf.Ambient.Slope.graph_numerator_lower
#check @Hopf.Ambient.Slope.graph_formula
#print axioms Hopf.Ambient.Slope.graph_formula
#check @Hopf.Ambient.Slope.graph_zero_iff
#print axioms Hopf.Ambient.Slope.graph_zero_iff
#check @Hopf.Ambient.Slope.quadratic_scale
#print axioms Hopf.Ambient.Slope.quadratic_scale
#check @Hopf.Ambient.Slope.graph_ray_zero
#print axioms Hopf.Ambient.Slope.graph_ray_zero
#check @Hopf.Ambient.Slope.graph_second
#print axioms Hopf.Ambient.Slope.graph_second
#check @Hopf.Ambient.Slope.graph_kernel
#print axioms Hopf.Ambient.Slope.graph_kernel
#check @Hopf.Ambient.Slope.graph_speed
#print axioms Hopf.Ambient.Slope.graph_speed
#check @Hopf.Ambient.Slope.slope_complement
#print axioms Hopf.Ambient.Slope.slope_complement
