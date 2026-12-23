import Hopf

/-!
# Independent check of the uniform slope remainder and the interior curvature bound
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
#print Hopf.Ambient.normalFrames
#print Hopf.Ambient.Cheeger.Vec
#print Hopf.Ambient.Cheeger.Four
#print Hopf.Ambient.Cheeger.aligned
#print Hopf.Ambient.Cheeger.OnTorus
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
#print Hopf.Ambient.Deformation.U
#print Hopf.Ambient.Deformation.V
#print Hopf.Ambient.Deformation.stepU
#print Hopf.Ambient.Deformation.stepV
#print Hopf.Ambient.Deformation.angleGraph
#print Hopf.Ambient.Deformation.response
#print Hopf.Ambient.Deformation.fixedFactor
#print Hopf.Ambient.Deformation.tiltSq
#print Hopf.Ambient.Deformation.fixedCoefficient
#print Hopf.Ambient.Slope.dColumn
#print Hopf.Ambient.Slope.eColumn
#print Hopf.Ambient.Slope.graph
#print Hopf.Ambient.Slope.quadratic
#print Hopf.Ambient.Slope.quartic
#print Hopf.Ambient.Slope.gram
#print Hopf.Ambient.Slope.mixed
#print Hopf.Profile.q11
#print Hopf.Profile.q12
#print Hopf.Profile.q22
#print Hopf.Profile.slopeForm
#print Hopf.Profile.ell1
#print Hopf.Profile.ell2
#print Hopf.Profile.t0
#print Hopf.Profile.slopeNumerator
#print Hopf.Ambient.Deformation.graphPlane
#print Hopf.Ambient.Deformation.graphQ
#print Hopf.Ambient.Deformation.graphL
#print Hopf.Ambient.Deformation.graphResponse
#print Hopf.Ambient.Deformation.slopeCovector
#print Hopf.Ambient.Deformation.SlopeData
#print Hopf.Ambient.Deformation.slopeRegion
#print Hopf.Ambient.Deformation.slopeWeight
#print Hopf.Ambient.Deformation.baseQuot
#print Hopf.Ambient.Deformation.scaledResponse
#print Hopf.Ambient.Deformation.graphPolynomial
#print Hopf.Ambient.Deformation.AnchorFrame
#print Hopf.Ambient.Deformation.anchorSlice
#print Hopf.Ambient.Deformation.sliceBound

#check @Hopf.Ambient.Deformation.graphQ_smul
#print axioms Hopf.Ambient.Deformation.graphQ_smul
#check @Hopf.Ambient.Deformation.graphL_smul
#print axioms Hopf.Ambient.Deformation.graphL_smul
#check @Hopf.Ambient.Deformation.graphResponse_smul
#print axioms Hopf.Ambient.Deformation.graphResponse_smul
#check @Hopf.Ambient.Deformation.graph_time
#print axioms Hopf.Ambient.Deformation.graph_time
#check @Hopf.Ambient.Deformation.smooth_graphResponse
#print axioms Hopf.Ambient.Deformation.smooth_graphResponse
#check @Hopf.Ambient.Deformation.smooth_slopeCovector
#print axioms Hopf.Ambient.Deformation.smooth_slopeCovector
#check @Hopf.Ambient.Deformation.slope_line
#print axioms Hopf.Ambient.Deformation.slope_line
#check @Hopf.Ambient.Deformation.slopeCovector_zero
#print axioms Hopf.Ambient.Deformation.slopeCovector_zero
#check @Hopf.Ambient.Deformation.angle_even
#print axioms Hopf.Ambient.Deformation.angle_even
#check @Hopf.Ambient.Deformation.slopeCovector_equator
#print axioms Hopf.Ambient.Deformation.slopeCovector_equator
#check @Hopf.Ambient.Deformation.dilate_pair
#print axioms Hopf.Ambient.Deformation.dilate_pair
#check @Hopf.Ambient.Deformation.compact_slopeRegion
#print axioms Hopf.Ambient.Deformation.compact_slopeRegion
#check @Hopf.Ambient.Deformation.continuous_slopeWeight
#print axioms Hopf.Ambient.Deformation.continuous_slopeWeight
#check @Hopf.Ambient.Deformation.tilt_le_one
#print axioms Hopf.Ambient.Deformation.tilt_le_one
#check @Hopf.Ambient.Deformation.slopeWeight_zero
#print axioms Hopf.Ambient.Deformation.slopeWeight_zero
#check @Hopf.Ambient.Deformation.slope_near
#print axioms Hopf.Ambient.Deformation.slope_near
#check @Hopf.Ambient.Deformation.slope_mean
#print axioms Hopf.Ambient.Deformation.slope_mean
#check @Hopf.Ambient.Deformation.interior_form
#print axioms Hopf.Ambient.Deformation.interior_form
#check @Hopf.Ambient.Deformation.baseQuot_exact
#print axioms Hopf.Ambient.Deformation.baseQuot_exact
#check @Hopf.Ambient.Deformation.baseQuot_zero
#print axioms Hopf.Ambient.Deformation.baseQuot_zero
#check @Hopf.Ambient.Deformation.baseQuot_smooth
#print axioms Hopf.Ambient.Deformation.baseQuot_smooth
#check @Hopf.Ambient.Deformation.baseQuot_vanish
#print axioms Hopf.Ambient.Deformation.baseQuot_vanish
#check @Hopf.Ambient.Deformation.scaledResponse_exact
#print axioms Hopf.Ambient.Deformation.scaledResponse_exact
#check @Hopf.Ambient.Deformation.scaledResponse_zero
#print axioms Hopf.Ambient.Deformation.scaledResponse_zero
#check @Hopf.Ambient.Deformation.smooth_scaledResponse
#print axioms Hopf.Ambient.Deformation.smooth_scaledResponse
#check @Hopf.Ambient.Deformation.scaledResponse_vanish
#print axioms Hopf.Ambient.Deformation.scaledResponse_vanish
#check @Hopf.Ambient.Deformation.scaledResponse_uniform
#print axioms Hopf.Ambient.Deformation.scaledResponse_uniform
#check @Hopf.Ambient.Deformation.graph_uniform
#print axioms Hopf.Ambient.Deformation.graph_uniform
#check @Hopf.Ambient.Deformation.graphPolynomial_lower
#print axioms Hopf.Ambient.Deformation.graphPolynomial_lower
#check @Hopf.Ambient.Deformation.interior_graph_estimate
#print axioms Hopf.Ambient.Deformation.interior_graph_estimate
#check @Hopf.Ambient.Deformation.compact_anchorSlice
#print axioms Hopf.Ambient.Deformation.compact_anchorSlice
#check @Hopf.Ambient.Deformation.interior_from_flat
#print axioms Hopf.Ambient.Deformation.interior_from_flat
#check @Hopf.Ambient.Deformation.graph_coverage
#print axioms Hopf.Ambient.Deformation.graph_coverage
#check @Hopf.Ambient.Deformation.interior_anchor
#print axioms Hopf.Ambient.Deformation.interior_anchor
#check @Hopf.Ambient.Deformation.aligned_of_interior
#print axioms Hopf.Ambient.Deformation.aligned_of_interior
#check @Hopf.Ambient.Deformation.interior_compare
#print axioms Hopf.Ambient.Deformation.interior_compare
#check @Hopf.Ambient.Deformation.interior_curvature
#print axioms Hopf.Ambient.Deformation.interior_curvature
#check @Hopf.Ambient.Deformation.endpoint_frames
#print axioms Hopf.Ambient.Deformation.endpoint_frames
