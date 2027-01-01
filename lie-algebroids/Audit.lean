import GlobalResolutions
import Lean.Util.CollectAxioms

/-!
Run with `lake env lean Audit.lean`. Inspect the transitive axiom sets of
all declarations loaded from this package, including generated declarations.
Fail on any dependency outside the three standard Lean axioms. Then print
the signatures and axiom sets of the main results.
-/

open Lean in
run_cmd do
  let env ← getEnv
  let mut count : Nat := 0
  let mut modules : Nat := 0
  let mut found : NameSet := {}
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`GlobalResolutions).isPrefixOf mod then
      modules := modules + 1
      for decl in data.constNames do
        count := count + 1
        for ax in ← collectAxioms decl do
          unless [`propext, `Classical.choice, `Quot.sound].contains ax do
            throwError m!"{decl} depends on {ax}"
          found := found.insert ax
  if count == 0 then
    throwError "Empty declaration audit"
  logInfo m!"Inspected {count} declarations from {modules} modules. Axioms used {found.toList}"

#check GlobalResolutions.Smooth.weight_one_iff
#print axioms GlobalResolutions.Smooth.weight_one_iff

#check GlobalResolutions.Smooth.degreeOneEquiv
#print axioms GlobalResolutions.Smooth.degreeOneEquiv

#check GlobalResolutions.Smooth.hadamard
#print axioms GlobalResolutions.Smooth.hadamard

#check GlobalResolutions.Smooth.body_anchor
#print axioms GlobalResolutions.Smooth.body_anchor

#check GlobalResolutions.Smooth.sectionAnchor
#print axioms GlobalResolutions.Smooth.sectionAnchor

#check GlobalResolutions.Smooth.sectionAnchor_apply
#print axioms GlobalResolutions.Smooth.sectionAnchor_apply

#check GlobalResolutions.Smooth.freeSectionAnchor
#print axioms GlobalResolutions.Smooth.freeSectionAnchor

#check GlobalResolutions.Smooth.freeSectionAnchor_single
#print axioms GlobalResolutions.Smooth.freeSectionAnchor_single

#check GlobalResolutions.Smooth.freeSectionAnchor_finite
#print axioms GlobalResolutions.Smooth.freeSectionAnchor_finite

#check GlobalResolutions.Smooth.free_body_anchor
#print axioms GlobalResolutions.Smooth.free_body_anchor

#check GlobalResolutions.Smooth.support_subset_coordinates
#print axioms GlobalResolutions.Smooth.support_subset_coordinates

#check GlobalResolutions.Smooth.freeSectionAnchor_apply
#print axioms GlobalResolutions.Smooth.freeSectionAnchor_apply

#check GlobalResolutions.Smooth.fiberAnchor
#print axioms GlobalResolutions.Smooth.fiberAnchor

#check GlobalResolutions.Smooth.freeSectionAnchor_eq_fderiv
#print axioms GlobalResolutions.Smooth.freeSectionAnchor_eq_fderiv

#check GlobalResolutions.Affine.division
#print axioms GlobalResolutions.Affine.division

#check GlobalResolutions.Affine.dx_primitive
#print axioms GlobalResolutions.Affine.dx_primitive

#check GlobalResolutions.Affine.syzygy
#print axioms GlobalResolutions.Affine.syzygy

#check GlobalResolutions.Affine.affine_resolution
#print axioms GlobalResolutions.Affine.affine_resolution

#check GlobalResolutions.Affine.Q_function
#print axioms GlobalResolutions.Affine.Q_function

#check GlobalResolutions.Affine.Q_first
#print axioms GlobalResolutions.Affine.Q_first

#check GlobalResolutions.Affine.Q_second
#print axioms GlobalResolutions.Affine.Q_second

#check GlobalResolutions.Affine.Q_eta
#print axioms GlobalResolutions.Affine.Q_eta

#check GlobalResolutions.Affine.Q_leibniz
#print axioms GlobalResolutions.Affine.Q_leibniz

#check GlobalResolutions.Affine.Q_squared
#print axioms GlobalResolutions.Affine.Q_squared

#check GlobalResolutions.Affine.phi_integral
#print axioms GlobalResolutions.Affine.phi_integral

#check GlobalResolutions.Affine.smooth_phi
#print axioms GlobalResolutions.Affine.smooth_phi

#check GlobalResolutions.Affine.exp_Z
#print axioms GlobalResolutions.Affine.exp_Z

#check GlobalResolutions.Affine.PosAff.matrix_act
#print axioms GlobalResolutions.Affine.PosAff.matrix_act

#check GlobalResolutions.Affine.PosAff.smooth_iff
#print axioms GlobalResolutions.Affine.PosAff.smooth_iff

#check GlobalResolutions.Affine.exp_boundary
#print axioms GlobalResolutions.Affine.exp_boundary

#check GlobalResolutions.Affine.boundary_tangent
#print axioms GlobalResolutions.Affine.boundary_tangent

#check GlobalResolutions.Affine.smooth_boundary
#print axioms GlobalResolutions.Affine.smooth_boundary

#check GlobalResolutions.Affine.affine_crossed_module
#print axioms GlobalResolutions.Affine.affine_crossed_module

#check GlobalResolutions.Affine.boundary_eq_one_iff
#print axioms GlobalResolutions.Affine.boundary_eq_one_iff

#check GlobalResolutions.Affine.secondIsotropy_origin
#print axioms GlobalResolutions.Affine.secondIsotropy_origin

#check GlobalResolutions.Affine.secondIsotropy_off_origin
#print axioms GlobalResolutions.Affine.secondIsotropy_off_origin

#check GlobalResolutions.Affine.isotropy_family_iff
#print axioms GlobalResolutions.Affine.isotropy_family_iff

#check GlobalResolutions.Affine.Cell.interchange
#print axioms GlobalResolutions.Affine.Cell.interchange

#check GlobalResolutions.Affine.Cell.isotropyEquiv
#print axioms GlobalResolutions.Affine.Cell.isotropyEquiv

#check GlobalResolutions.Affine.Cell.isotropy_vertical
#print axioms GlobalResolutions.Affine.Cell.isotropy_vertical

#check GlobalResolutions.Affine.Cell.smooth_isotropy
#print axioms GlobalResolutions.Affine.Cell.smooth_isotropy

#check GlobalResolutions.Affine.Duskin.pasting
#print axioms GlobalResolutions.Affine.Duskin.pasting

#check GlobalResolutions.Affine.Duskin.equivNerve
#print axioms GlobalResolutions.Affine.Duskin.equivNerve

#check GlobalResolutions.Affine.Duskin.extend_pull
#print axioms GlobalResolutions.Affine.Duskin.extend_pull

#check GlobalResolutions.Affine.Duskin.simplexEquiv
#print axioms GlobalResolutions.Affine.Duskin.simplexEquiv

#check GlobalResolutions.Affine.Duskin.smooth_iff_chart
#print axioms GlobalResolutions.Affine.Duskin.smooth_iff_chart

#check GlobalResolutions.Affine.DuskinHorn.smooth_iff_chart
#print axioms GlobalResolutions.Affine.DuskinHorn.smooth_iff_chart

#check GlobalResolutions.Affine.Horn.projection_formula
#print axioms GlobalResolutions.Affine.Horn.projection_formula

#check GlobalResolutions.Affine.Duskin.horn_projection
#print axioms GlobalResolutions.Affine.Duskin.horn_projection

#check GlobalResolutions.Affine.Duskin.horn_submersion
#print axioms GlobalResolutions.Affine.Duskin.horn_submersion

#check GlobalResolutions.Affine.Duskin.smooth_filler
#print axioms GlobalResolutions.Affine.Duskin.smooth_filler

#check GlobalResolutions.Affine.Duskin.higher_horn_unique
#print axioms GlobalResolutions.Affine.Duskin.higher_horn_unique

#check GlobalResolutions.Affine.Nerve.matchingEquiv
#print axioms GlobalResolutions.Affine.Nerve.matchingEquiv

#check GlobalResolutions.Affine.strictNerve_kan
#print axioms GlobalResolutions.Affine.strictNerve_kan

#check GlobalResolutions.Affine.strictNerve_unique
#print axioms GlobalResolutions.Affine.strictNerve_unique

#check GlobalResolutions.Affine.smoothNerve_kan
#print axioms GlobalResolutions.Affine.smoothNerve_kan

#check GlobalResolutions.Affine.smoothNerve_unique
#print axioms GlobalResolutions.Affine.smoothNerve_unique

#check GlobalResolutions.Affine.boundary_d₂
#print axioms GlobalResolutions.Affine.boundary_d₂

#check GlobalResolutions.Affine.action_anchor
#print axioms GlobalResolutions.Affine.action_anchor

#check GlobalResolutions.Affine.Q_anchor
#print axioms GlobalResolutions.Affine.Q_anchor

#check GlobalResolutions.Affine.affine_source_data
#print axioms GlobalResolutions.Affine.affine_source_data

#check GlobalResolutions.Affine.radial_extends
#print axioms GlobalResolutions.Affine.radial_extends

#check GlobalResolutions.Affine.radial_derivative
#print axioms GlobalResolutions.Affine.radial_derivative

#check GlobalResolutions.Affine.radial_derivative_within
#print axioms GlobalResolutions.Affine.radial_derivative_within

#check GlobalResolutions.Affine.corrected_extends
#print axioms GlobalResolutions.Affine.corrected_extends

#check GlobalResolutions.Affine.flat_correction
#print axioms GlobalResolutions.Affine.flat_correction

#check GlobalResolutions.Affine.potential_right
#print axioms GlobalResolutions.Affine.potential_right

#check GlobalResolutions.Affine.Flat.closed_weighted
#print axioms GlobalResolutions.Affine.Flat.closed_weighted

#check GlobalResolutions.Affine.Flat.potential
#print axioms GlobalResolutions.Affine.Flat.potential

#check GlobalResolutions.Affine.IsPotential.unique
#print axioms GlobalResolutions.Affine.IsPotential.unique

#check GlobalResolutions.Affine.flat_potential
#print axioms GlobalResolutions.Affine.flat_potential

#check GlobalResolutions.Affine.potential_extends
#print axioms GlobalResolutions.Affine.potential_extends

#check GlobalResolutions.Affine.BaseEquation.orbit
#print axioms GlobalResolutions.Affine.BaseEquation.orbit

#check GlobalResolutions.Affine.simplex_potential
#print axioms GlobalResolutions.Affine.simplex_potential

#check GlobalResolutions.Affine.formMatrix_correction
#print axioms GlobalResolutions.Affine.formMatrix_correction

#check GlobalResolutions.Affine.flat_iff_zero_curvature
#print axioms GlobalResolutions.Affine.flat_iff_zero_curvature

#check GlobalResolutions.Affine.isPotential_iff_log_derivative
#print axioms GlobalResolutions.Affine.isPotential_iff_log_derivative

#check GlobalResolutions.Affine.rank_uniform_flat_correction
#print axioms GlobalResolutions.Affine.rank_uniform_flat_correction

#check GlobalResolutions.Affine.SmoothFamily.pullback
#print axioms GlobalResolutions.Affine.SmoothFamily.pullback

#check GlobalResolutions.Affine.SmoothFamily.in_chart
#print axioms GlobalResolutions.Affine.SmoothFamily.in_chart

#check GlobalResolutions.Affine.smoothFamily_iff_charts
#print axioms GlobalResolutions.Affine.smoothFamily_iff_charts

#check GlobalResolutions.Affine.SmoothFamily.slice
#print axioms GlobalResolutions.Affine.SmoothFamily.slice

#check GlobalResolutions.Affine.familyPotential_pullback
#print axioms GlobalResolutions.Affine.familyPotential_pullback

#check GlobalResolutions.Affine.corrected_smooth
#print axioms GlobalResolutions.Affine.corrected_smooth

#check GlobalResolutions.Affine.familyPotential_smooth
#print axioms GlobalResolutions.Affine.familyPotential_smooth

#check GlobalResolutions.Affine.manifold_flat_potential
#print axioms GlobalResolutions.Affine.manifold_flat_potential

#check GlobalResolutions.Affine.manifold_flat_correction
#print axioms GlobalResolutions.Affine.manifold_flat_correction

#check GlobalResolutions.Affine.twoSlots_apply
#print axioms GlobalResolutions.Affine.twoSlots_apply

#check GlobalResolutions.Affine.exterior_two_eval
#print axioms GlobalResolutions.Affine.exterior_two_eval

#check GlobalResolutions.Affine.exterior_one_eval
#print axioms GlobalResolutions.Affine.exterior_one_eval

#check GlobalResolutions.Affine.curl_integral
#print axioms GlobalResolutions.Affine.curl_integral

#check GlobalResolutions.Affine.radialTwo_extends
#print axioms GlobalResolutions.Affine.radialTwo_extends

#check GlobalResolutions.Affine.radialTwo_edge
#print axioms GlobalResolutions.Affine.radialTwo_edge

#check GlobalResolutions.Affine.twoDensity_curl
#print axioms GlobalResolutions.Affine.twoDensity_curl

#check GlobalResolutions.Affine.radialTwo_derivative
#print axioms GlobalResolutions.Affine.radialTwo_derivative

#check GlobalResolutions.Affine.radialTwo_poincare
#print axioms GlobalResolutions.Affine.radialTwo_poincare

#check GlobalResolutions.Affine.radialTwo_pullback
#print axioms GlobalResolutions.Affine.radialTwo_pullback

#check GlobalResolutions.Affine.relativePrimitive_pullback
#print axioms GlobalResolutions.Affine.relativePrimitive_pullback

#check GlobalResolutions.Affine.relativePrimitive_smooth
#print axioms GlobalResolutions.Affine.relativePrimitive_smooth

#check GlobalResolutions.Affine.simplex_two_form_primitive
#print axioms GlobalResolutions.Affine.simplex_two_form_primitive

#check GlobalResolutions.Affine.primitive_on_incident_face
#print axioms GlobalResolutions.Affine.primitive_on_incident_face

#check GlobalResolutions.Affine.MCSimplex.flat_solution
#print axioms GlobalResolutions.Affine.MCSimplex.flat_solution

#check GlobalResolutions.Affine.edgeForm_face
#print axioms GlobalResolutions.Affine.edgeForm_face

#check GlobalResolutions.Affine.edgeForm_smooth
#print axioms GlobalResolutions.Affine.edgeForm_smooth

#check GlobalResolutions.Affine.matrix_solution_unique
#print axioms GlobalResolutions.Affine.matrix_solution_unique

#check GlobalResolutions.Affine.edgeSolution_entries
#print axioms GlobalResolutions.Affine.edgeSolution_entries

#check GlobalResolutions.Affine.edgeSolution_zero
#print axioms GlobalResolutions.Affine.edgeSolution_zero

#check GlobalResolutions.Affine.edgeSolution_deriv
#print axioms GlobalResolutions.Affine.edgeSolution_deriv

#check GlobalResolutions.Affine.edgeSolution_unique
#print axioms GlobalResolutions.Affine.edgeSolution_unique

#check GlobalResolutions.Affine.edgeSolution_smooth
#print axioms GlobalResolutions.Affine.edgeSolution_smooth

#check GlobalResolutions.Affine.edgeHolonomy_smooth
#print axioms GlobalResolutions.Affine.edgeHolonomy_smooth

#check GlobalResolutions.Affine.edgeHolonomy_refl
#print axioms GlobalResolutions.Affine.edgeHolonomy_refl

#check GlobalResolutions.Affine.edgeIntegral_deriv
#print axioms GlobalResolutions.Affine.edgeIntegral_deriv

#check GlobalResolutions.Affine.gauge_product_deriv
#print axioms GlobalResolutions.Affine.gauge_product_deriv

#check GlobalResolutions.Affine.edgeSolution_gauge
#print axioms GlobalResolutions.Affine.edgeSolution_gauge

#check GlobalResolutions.Affine.MCSimplex.holonomy_smooth
#print axioms GlobalResolutions.Affine.MCSimplex.holonomy_smooth

#check GlobalResolutions.Affine.MCSimplex.gauged_edge
#print axioms GlobalResolutions.Affine.MCSimplex.gauged_edge

#check GlobalResolutions.Affine.MCSimplex.gauged_holonomy
#print axioms GlobalResolutions.Affine.MCSimplex.gauged_holonomy

#check GlobalResolutions.Affine.MCSimplex.gauged_holonomy_matrix
#print axioms GlobalResolutions.Affine.MCSimplex.gauged_holonomy_matrix

#check GlobalResolutions.Affine.MCSimplex.root_holonomy
#print axioms GlobalResolutions.Affine.MCSimplex.root_holonomy

#check GlobalResolutions.Affine.MCSimplex.holonomy_base
#print axioms GlobalResolutions.Affine.MCSimplex.holonomy_base

#check GlobalResolutions.Affine.MCSimplex.holonomy_reverse
#print axioms GlobalResolutions.Affine.MCSimplex.holonomy_reverse

#check GlobalResolutions.Affine.MCSimplex.rooted_composition
#print axioms GlobalResolutions.Affine.MCSimplex.rooted_composition

#check GlobalResolutions.Affine.closed_iff
#print axioms GlobalResolutions.Affine.closed_iff

#check GlobalResolutions.Affine.boundary_iff
#print axioms GlobalResolutions.Affine.boundary_iff

#check GlobalResolutions.Affine.scalarCohomology
#print axioms GlobalResolutions.Affine.scalarCohomology

#check GlobalResolutions.Affine.scalarCohomology_mk
#print axioms GlobalResolutions.Affine.scalarCohomology_mk

#check GlobalResolutions.Affine.scalarCohomology_eta
#print axioms GlobalResolutions.Affine.scalarCohomology_eta

#check GlobalResolutions.Affine.Homogeneous.mul
#print axioms GlobalResolutions.Affine.Homogeneous.mul

#check GlobalResolutions.Affine.Homogeneous.differential
#print axioms GlobalResolutions.Affine.Homogeneous.differential

#check GlobalResolutions.Affine.scalarCohomology_graded
#print axioms GlobalResolutions.Affine.scalarCohomology_graded

#check GlobalResolutions.Affine.odd_cohomology
#print axioms GlobalResolutions.Affine.odd_cohomology

#check GlobalResolutions.Cotensor.constantEquiv
#print axioms GlobalResolutions.Cotensor.constantEquiv

#check GlobalResolutions.Cotensor.emptyEquiv
#print axioms GlobalResolutions.Cotensor.emptyEquiv

#check GlobalResolutions.ProjectiveLifting.liftsAgainst_iff_projective
#print axioms GlobalResolutions.ProjectiveLifting.liftsAgainst_iff_projective

#check GlobalResolutions.LinearComparison.comparison
#print axioms GlobalResolutions.LinearComparison.comparison

#check GlobalResolutions.Frame.ofDiagram
#print axioms GlobalResolutions.Frame.ofDiagram

#check GlobalResolutions.Frame.boundary_rlp
#print axioms GlobalResolutions.Frame.boundary_rlp

#check GlobalResolutions.Coherent.nerve_contraction
#print axioms GlobalResolutions.Coherent.nerve_contraction

#check GlobalResolutions.coherent_resolutions
#print axioms GlobalResolutions.coherent_resolutions

#check GlobalResolutions.coherent_resolutions_of_property
#print axioms GlobalResolutions.coherent_resolutions_of_property

#check GlobalResolutions.nonempty_geometricResolution
#print axioms GlobalResolutions.nonempty_geometricResolution

#check GlobalResolutions.nonempty_iso_mapPoly
#print axioms GlobalResolutions.nonempty_iso_mapPoly

#check GlobalResolutions.coherent_geometric_resolutions
#print axioms GlobalResolutions.coherent_geometric_resolutions

#check GlobalResolutions.vectorFieldEquiv
#print axioms GlobalResolutions.vectorFieldEquiv

#check GlobalResolutions.IsBundleResolution.finite_projective_resolution
#print axioms GlobalResolutions.IsBundleResolution.finite_projective_resolution

#check GlobalResolutions.finite_projective_resolution_of_isSheafMap
#print axioms GlobalResolutions.finite_projective_resolution_of_isSheafMap

#check GlobalResolutions.IsBundleResolution.exists_geometricResolution
#print axioms GlobalResolutions.IsBundleResolution.exists_geometricResolution

#check GlobalResolutions.IsBundleResolution.coherent_geometric_resolutions
#print axioms GlobalResolutions.IsBundleResolution.coherent_geometric_resolutions

#check GlobalResolutions.SingularFoliation.isQuasiEquivalence_cePull
#print axioms GlobalResolutions.SingularFoliation.isQuasiEquivalence_cePull

#check GlobalResolutions.Relative.field_splitting
#print axioms GlobalResolutions.Relative.field_splitting

#check GlobalResolutions.Relative.tensor_corner
#print axioms GlobalResolutions.Relative.tensor_corner

#check GlobalResolutions.Relative.Restriction.comparison
#print axioms GlobalResolutions.Relative.Restriction.comparison

#check GlobalResolutions.Relative.trivialFibrations_forgetToField
#print axioms GlobalResolutions.Relative.trivialFibrations_forgetToField

#check GlobalResolutions.Relative.relative_preserves_over_ring
#print axioms GlobalResolutions.Relative.relative_preserves_over_ring

#check GlobalResolutions.Relative.OverCotensor.constantIso
#print axioms GlobalResolutions.Relative.OverCotensor.constantIso

#check GlobalResolutions.Relative.OverCotensor.emptyTerminal
#print axioms GlobalResolutions.Relative.OverCotensor.emptyTerminal

#check GlobalResolutions.Relative.OverCotensor.lift
#print axioms GlobalResolutions.Relative.OverCotensor.lift

#check GlobalResolutions.Relative.cotensor_resolutions_over_ring
#print axioms GlobalResolutions.Relative.cotensor_resolutions_over_ring

#check GlobalResolutions.Poly.IsPoly.iff_mem_span
#print axioms GlobalResolutions.Poly.IsPoly.iff_mem_span

#check GlobalResolutions.Poly.chartIso
#print axioms GlobalResolutions.Poly.chartIso

#check GlobalResolutions.Poly.above_dimension
#print axioms GlobalResolutions.Poly.above_dimension

#check GlobalResolutions.Poly.extend_facets
#print axioms GlobalResolutions.Poly.extend_facets

#check GlobalResolutions.Poly.extend_boundary
#print axioms GlobalResolutions.Poly.extend_boundary

#check GlobalResolutions.Poly.restriction_surjective
#print axioms GlobalResolutions.Poly.restriction_surjective

#check GlobalResolutions.Poly.unit_vertex
#print axioms GlobalResolutions.Poly.unit_vertex

#check GlobalResolutions.Poly.boundary_zero
#print axioms GlobalResolutions.Poly.boundary_zero

#check GlobalResolutions.Poly.constantCell
#print axioms GlobalResolutions.Poly.constantCell

#check GlobalResolutions.Poly.constantBoundary
#print axioms GlobalResolutions.Poly.constantBoundary

#check GlobalResolutions.Poly.lift
#print axioms GlobalResolutions.Poly.lift

#check GlobalResolutions.Poly.zero_comparison
#print axioms GlobalResolutions.Poly.zero_comparison

#check GlobalResolutions.Poly.polynomial_resolutions
#print axioms GlobalResolutions.Poly.polynomial_resolutions

#check GlobalResolutions.Relative.tensor_preservesFiniteLimits
#print axioms GlobalResolutions.Relative.tensor_preservesFiniteLimits

#check GlobalResolutions.Relative.tensorBy_mono
#print axioms GlobalResolutions.Relative.tensorBy_mono

#check GlobalResolutions.Relative.anchor_preservesFiniteLimits
#print axioms GlobalResolutions.Relative.anchor_preservesFiniteLimits

#check GlobalResolutions.Poly.hasLimit_boundary
#print axioms GlobalResolutions.Poly.hasLimit_boundary

#check GlobalResolutions.Poly.preserves_boundary
#print axioms GlobalResolutions.Poly.preserves_boundary

#check GlobalResolutions.Poly.boundaryConeIsLimit
#print axioms GlobalResolutions.Poly.boundaryConeIsLimit

#check GlobalResolutions.Poly.matchingIso
#print axioms GlobalResolutions.Poly.matchingIso

#check GlobalResolutions.Poly.matchingIso_π
#print axioms GlobalResolutions.Poly.matchingIso_π

#check GlobalResolutions.Poly.matchingIso_restrict
#print axioms GlobalResolutions.Poly.matchingIso_restrict

#check GlobalResolutions.Poly.endpoint_isPullback
#print axioms GlobalResolutions.Poly.endpoint_isPullback

#check GlobalResolutions.Poly.toBoundary_endpoint
#print axioms GlobalResolutions.Poly.toBoundary_endpoint

#check GlobalResolutions.Poly.strictMatching_π
#print axioms GlobalResolutions.Poly.strictMatching_π

#check GlobalResolutions.Poly.strictMatching_restrict
#print axioms GlobalResolutions.Poly.strictMatching_restrict

#check GlobalResolutions.Poly.CellData.squares
#print axioms GlobalResolutions.Poly.CellData.squares

#check GlobalResolutions.Poly.CellData.mapsToTargetIso
#print axioms GlobalResolutions.Poly.CellData.mapsToTargetIso

#check GlobalResolutions.Poly.mapping_rlp
#print axioms GlobalResolutions.Poly.mapping_rlp

#check GlobalResolutions.Poly.anchored_mapping_of_trivial
#print axioms GlobalResolutions.Poly.anchored_mapping_of_trivial

#check GlobalResolutions.Poly.anchored_mapping
#print axioms GlobalResolutions.Poly.anchored_mapping

#check GlobalResolutions.Poly.resolutions_of_cells
#print axioms GlobalResolutions.Poly.resolutions_of_cells

#check GlobalResolutions.Integration.enriched
#print axioms GlobalResolutions.Integration.enriched

#check GlobalResolutions.Integration.comparison_on_Homs
#print axioms GlobalResolutions.Integration.comparison_on_Homs

#check GlobalResolutions.Integration.comparison_on_objects
#print axioms GlobalResolutions.Integration.comparison_on_objects

#check GlobalResolutions.Cohesive.ClosedFiltration.exists_smooth_transport
#print axioms GlobalResolutions.Cohesive.ClosedFiltration.exists_smooth_transport

#check GlobalResolutions.Cohesive.Cylinder.contraction
#print axioms GlobalResolutions.Cohesive.Cylinder.contraction

#check GlobalResolutions.Raw.normalized_homotopyEquivalence
#print axioms GlobalResolutions.Raw.normalized_homotopyEquivalence

#check GlobalResolutions.Raw.Plots.matrix_homotopyEquivalence
#print axioms GlobalResolutions.Raw.Plots.matrix_homotopyEquivalence

#check GlobalResolutions.Raw.Plots.mixed_homotopyEquivalence
#print axioms GlobalResolutions.Raw.Plots.mixed_homotopyEquivalence

#check GlobalResolutions.Convention.T_D
#print axioms GlobalResolutions.Convention.T_D

#check GlobalResolutions.Kernel.ordered_volume
#print axioms GlobalResolutions.Kernel.ordered_volume

#check GlobalResolutions.Kernel.Family.smooth_series
#print axioms GlobalResolutions.Kernel.Family.smooth_series

#check GlobalResolutions.Kernel.norm_iteratedFDeriv_orderedProduct
#print axioms GlobalResolutions.Kernel.norm_iteratedFDeriv_orderedProduct

#check GlobalResolutions.Kernel.aestronglyMeasurable_iteratedFDeriv
#print axioms GlobalResolutions.Kernel.aestronglyMeasurable_iteratedFDeriv

#check GlobalResolutions.Kernel.ProductWord.bounded
#print axioms GlobalResolutions.Kernel.ProductWord.bounded

#check GlobalResolutions.Kernel.ProductFamily.controlled
#print axioms GlobalResolutions.Kernel.ProductFamily.controlled

#check GlobalResolutions.Kernel.ProductFamily.smooth_series
#print axioms GlobalResolutions.Kernel.ProductFamily.smooth_series

#check GlobalResolutions.Kernel.factor_bounds
#print axioms GlobalResolutions.Kernel.factor_bounds

#check GlobalResolutions.Kernel.theta_on_interval
#print axioms GlobalResolutions.Kernel.theta_on_interval

#check GlobalResolutions.Kernel.lipschitz_theta
#print axioms GlobalResolutions.Kernel.lipschitz_theta

#check GlobalResolutions.Kernel.theta_fderiv_finite
#print axioms GlobalResolutions.Kernel.theta_fderiv_finite

#check GlobalResolutions.Kernel.ae_slotPath
#print axioms GlobalResolutions.Kernel.ae_slotPath

#check GlobalResolutions.Kernel.TimeShuffle.chenExponent_eq_sum_prefix
#print axioms GlobalResolutions.Kernel.TimeShuffle.chenExponent_eq_sum_prefix

#check GlobalResolutions.Kernel.TimeShuffle.topValue_ae
#print axioms GlobalResolutions.Kernel.TimeShuffle.topValue_ae

#check GlobalResolutions.Kernel.TimeShuffle.Raw.integral_topValue_zero
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.integral_topValue_zero

#check GlobalResolutions.Kernel.TimeShuffle.Raw.topValue_succ
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.topValue_succ

#check GlobalResolutions.Kernel.TimeShuffle.topValue_edge_ae
#print axioms GlobalResolutions.Kernel.TimeShuffle.topValue_edge_ae

#check GlobalResolutions.Kernel.TimeShuffle.integral_topValue_edge
#print axioms GlobalResolutions.Kernel.TimeShuffle.integral_topValue_edge

#check GlobalResolutions.Kernel.FormSeries.integrand_ae
#print axioms GlobalResolutions.Kernel.FormSeries.integrand_ae

#check GlobalResolutions.Kernel.FormSeries.controlled
#print axioms GlobalResolutions.Kernel.FormSeries.controlled

#check GlobalResolutions.Kernel.FormSeries.integral_derivatives
#print axioms GlobalResolutions.Kernel.FormSeries.integral_derivatives

#check GlobalResolutions.Kernel.FormSeries.integrable
#print axioms GlobalResolutions.Kernel.FormSeries.integrable

#check GlobalResolutions.Kernel.FormSeries.factorial_estimate
#print axioms GlobalResolutions.Kernel.FormSeries.factorial_estimate

#check GlobalResolutions.Kernel.FormSeries.smooth_series
#print axioms GlobalResolutions.Kernel.FormSeries.smooth_series

#check GlobalResolutions.Kernel.FormSeries.iteratedFDeriv_tsum_words
#print axioms GlobalResolutions.Kernel.FormSeries.iteratedFDeriv_tsum_words

#check GlobalResolutions.Kernel.FormSeries.iteratedFDeriv_tsum_mul
#print axioms GlobalResolutions.Kernel.FormSeries.iteratedFDeriv_tsum_mul

#check GlobalResolutions.Kernel.glue_extensions
#print axioms GlobalResolutions.Kernel.glue_extensions

#check GlobalResolutions.Kernel.LocalCoefficients.extend
#print axioms GlobalResolutions.Kernel.LocalCoefficients.extend

#check GlobalResolutions.Kernel.FormSeries.extend_sum
#print axioms GlobalResolutions.Kernel.FormSeries.extend_sum

#check GlobalResolutions.Kernel.FormSeries.factorial_estimate_within
#print axioms GlobalResolutions.Kernel.FormSeries.factorial_estimate_within

#check GlobalResolutions.Kernel.FormSeries.smooth_series_within
#print axioms GlobalResolutions.Kernel.FormSeries.smooth_series_within

#check GlobalResolutions.Kernel.FormSeries.word_series_within
#print axioms GlobalResolutions.Kernel.FormSeries.word_series_within

#check GlobalResolutions.Kernel.FormSeries.product_series_within
#print axioms GlobalResolutions.Kernel.FormSeries.product_series_within

#check GlobalResolutions.Kernel.FormSeries.word_product_series_within
#print axioms GlobalResolutions.Kernel.FormSeries.word_product_series_within

#check GlobalResolutions.Kernel.Twist.blocks_injective
#print axioms GlobalResolutions.Kernel.Twist.blocks_injective

#check GlobalResolutions.Kernel.Twist.count_blocks
#print axioms GlobalResolutions.Kernel.Twist.count_blocks

#check GlobalResolutions.Kernel.Twist.length_blocks
#print axioms GlobalResolutions.Kernel.Twist.length_blocks

#check GlobalResolutions.Kernel.Twist.sum_slotDegree_sub_one
#print axioms GlobalResolutions.Kernel.Twist.sum_slotDegree_sub_one

#check GlobalResolutions.Kernel.Twist.weighted_slotDegree_sub_one
#print axioms GlobalResolutions.Kernel.Twist.weighted_slotDegree_sub_one

#check GlobalResolutions.Kernel.Twist.conjugateSign_modEq
#print axioms GlobalResolutions.Kernel.Twist.conjugateSign_modEq

#check GlobalResolutions.Kernel.Twist.unsuspension_identity
#print axioms GlobalResolutions.Kernel.Twist.unsuspension_identity

#check GlobalResolutions.Kernel.Twist.integral_phase
#print axioms GlobalResolutions.Kernel.Twist.integral_phase

#check GlobalResolutions.Kernel.Twist.sum_internalDegree
#print axioms GlobalResolutions.Kernel.Twist.sum_internalDegree

#check GlobalResolutions.Kernel.Twist.insertion_phase
#print axioms GlobalResolutions.Kernel.Twist.insertion_phase

#check GlobalResolutions.Kernel.Twist.rawTerm_support
#print axioms GlobalResolutions.Kernel.Twist.rawTerm_support

#check GlobalResolutions.Kernel.Twist.fullWord_eq
#print axioms GlobalResolutions.Kernel.Twist.fullWord_eq

#check GlobalResolutions.Kernel.Twist.rawTerm_integrable
#print axioms GlobalResolutions.Kernel.Twist.rawTerm_integrable

#check GlobalResolutions.Kernel.Twist.MarkedWord.pattern_encode
#print axioms GlobalResolutions.Kernel.Twist.MarkedWord.pattern_encode

#check GlobalResolutions.Kernel.Twist.MarkedWord.component_slots
#print axioms GlobalResolutions.Kernel.Twist.MarkedWord.component_slots

#check GlobalResolutions.Kernel.Twist.History.encode_injective
#print axioms GlobalResolutions.Kernel.Twist.History.encode_injective

#check GlobalResolutions.Kernel.Twist.historyEquiv
#print axioms GlobalResolutions.Kernel.Twist.historyEquiv

#check GlobalResolutions.Kernel.Twist.connectionCount_eq
#print axioms GlobalResolutions.Kernel.Twist.connectionCount_eq

#check GlobalResolutions.Kernel.Twist.connectionEquiv
#print axioms GlobalResolutions.Kernel.Twist.connectionEquiv

#check GlobalResolutions.Kernel.Twist.finite_connections
#print axioms GlobalResolutions.Kernel.Twist.finite_connections

#check GlobalResolutions.Kernel.Twist.connectionGroup_eq
#print axioms GlobalResolutions.Kernel.Twist.connectionGroup_eq

#check GlobalResolutions.Kernel.Twist.term_eq_signed
#print axioms GlobalResolutions.Kernel.Twist.term_eq_signed

#check GlobalResolutions.Kernel.Twist.term_eq_selected
#print axioms GlobalResolutions.Kernel.Twist.term_eq_selected

#check GlobalResolutions.Kernel.Twist.hasSum_terms
#print axioms GlobalResolutions.Kernel.Twist.hasSum_terms

#check GlobalResolutions.Kernel.Twist.hasSum_blocks
#print axioms GlobalResolutions.Kernel.Twist.hasSum_blocks

#check GlobalResolutions.Kernel.Twist.taylor_eq_grouped
#print axioms GlobalResolutions.Kernel.Twist.taylor_eq_grouped

#check GlobalResolutions.Kernel.Twist.extend_taylor
#print axioms GlobalResolutions.Kernel.Twist.extend_taylor

#check GlobalResolutions.Kernel.Twist.factorial_estimate
#print axioms GlobalResolutions.Kernel.Twist.factorial_estimate

#check GlobalResolutions.Kernel.Twist.normal_terms
#print axioms GlobalResolutions.Kernel.Twist.normal_terms

#check GlobalResolutions.Kernel.Twist.normal_taylor
#print axioms GlobalResolutions.Kernel.Twist.normal_taylor

#check GlobalResolutions.Kernel.Twist.normal_expansion
#print axioms GlobalResolutions.Kernel.Twist.normal_expansion

#check GlobalResolutions.Kernel.Twist.Normal.hasSum_derivative
#print axioms GlobalResolutions.Kernel.Twist.Normal.hasSum_derivative

#check GlobalResolutions.Kernel.Twist.Normal.mul
#print axioms GlobalResolutions.Kernel.Twist.Normal.mul

#check GlobalResolutions.Kernel.Twist.normal_pairs
#print axioms GlobalResolutions.Kernel.Twist.normal_pairs

#check GlobalResolutions.Kernel.Twist.normal_taylor_product
#print axioms GlobalResolutions.Kernel.Twist.normal_taylor_product

#check GlobalResolutions.Kernel.Twist.fullWord_edge
#print axioms GlobalResolutions.Kernel.Twist.fullWord_edge

#check GlobalResolutions.Kernel.Twist.objectValue_eq
#print axioms GlobalResolutions.Kernel.Twist.objectValue_eq

#check GlobalResolutions.Kernel.Twist.extend_object
#print axioms GlobalResolutions.Kernel.Twist.extend_object

#check GlobalResolutions.Kernel.Twist.normal_object_series
#print axioms GlobalResolutions.Kernel.Twist.normal_object_series

#check GlobalResolutions.Kernel.Twist.objectValue_edge_exp
#print axioms GlobalResolutions.Kernel.Twist.objectValue_edge_exp

#check GlobalResolutions.Kernel.Twist.objectValue_edge_zero
#print axioms GlobalResolutions.Kernel.Twist.objectValue_edge_zero

#check GlobalResolutions.Kernel.Twist.normal_vertex_object
#print axioms GlobalResolutions.Kernel.Twist.normal_vertex_object

#check GlobalResolutions.Kernel.Twist.normal_vertex_unary
#print axioms GlobalResolutions.Kernel.Twist.normal_vertex_unary

#check GlobalResolutions.Kernel.Twist.normal_vertex_higher
#print axioms GlobalResolutions.Kernel.Twist.normal_vertex_higher

#check GlobalResolutions.Kernel.Twist.taylor_reparam
#print axioms GlobalResolutions.Kernel.Twist.taylor_reparam

#check GlobalResolutions.Kernel.Twist.normal_reparam
#print axioms GlobalResolutions.Kernel.Twist.normal_reparam

#check GlobalResolutions.Kernel.Twist.Grading.block_support
#print axioms GlobalResolutions.Kernel.Twist.Grading.block_support

#check GlobalResolutions.Kernel.Twist.matrix_taylor
#print axioms GlobalResolutions.Kernel.Twist.matrix_taylor

#check GlobalResolutions.Kernel.FormSeries.integral_derivatives_within
#print axioms GlobalResolutions.Kernel.FormSeries.integral_derivatives_within

#check GlobalResolutions.Kernel.Twist.top_derivatives
#print axioms GlobalResolutions.Kernel.Twist.top_derivatives

#check GlobalResolutions.Kernel.Twist.raw_derivatives
#print axioms GlobalResolutions.Kernel.Twist.raw_derivatives

#check GlobalResolutions.Kernel.Twist.rawTerm_derivatives
#print axioms GlobalResolutions.Kernel.Twist.rawTerm_derivatives

#check GlobalResolutions.Kernel.Twist.normal_chart
#print axioms GlobalResolutions.Kernel.Twist.normal_chart

#check GlobalResolutions.Kernel.Twist.smooth_taylor
#print axioms GlobalResolutions.Kernel.Twist.smooth_taylor

#check GlobalResolutions.Kernel.Twist.smooth_object
#print axioms GlobalResolutions.Kernel.Twist.smooth_object

#check GlobalResolutions.Kernel.Twist.Normal.sigma
#print axioms GlobalResolutions.Kernel.Twist.Normal.sigma

#check GlobalResolutions.Kernel.Twist.Normal.disjointSum
#print axioms GlobalResolutions.Kernel.Twist.Normal.disjointSum

#check GlobalResolutions.Kernel.Bar.blocks_from_shape
#print axioms GlobalResolutions.Kernel.Bar.blocks_from_shape

#check GlobalResolutions.Kernel.Bar.unique_input
#print axioms GlobalResolutions.Kernel.Bar.unique_input

#check GlobalResolutions.Kernel.Bar.Occurrence.replacement_labels
#print axioms GlobalResolutions.Kernel.Bar.Occurrence.replacement_labels

#check GlobalResolutions.Kernel.Bar.changeEquiv_apply
#print axioms GlobalResolutions.Kernel.Bar.changeEquiv_apply

#check GlobalResolutions.Kernel.Bar.Position.operand_list
#print axioms GlobalResolutions.Kernel.Bar.Position.operand_list

#check GlobalResolutions.Kernel.Bar.Position.replace_list
#print axioms GlobalResolutions.Kernel.Bar.Position.replace_list

#check GlobalResolutions.Kernel.Bar.Position.replace_degrees
#print axioms GlobalResolutions.Kernel.Bar.Position.replace_degrees

#check GlobalResolutions.Kernel.Bar.Position.input_newSlot
#print axioms GlobalResolutions.Kernel.Bar.Position.input_newSlot

#check GlobalResolutions.Kernel.Bar.Position.assignments_result
#print axioms GlobalResolutions.Kernel.Bar.Position.assignments_result

#check GlobalResolutions.Kernel.Bar.Position.assignments_operands
#print axioms GlobalResolutions.Kernel.Bar.Position.assignments_operands

#check GlobalResolutions.Kernel.Bar.Cut.join_pair
#print axioms GlobalResolutions.Kernel.Bar.Cut.join_pair

#check GlobalResolutions.Kernel.Bar.Cut.labels_split
#print axioms GlobalResolutions.Kernel.Bar.Cut.labels_split

#check GlobalResolutions.Kernel.Bar.Cut.frontInput_original
#print axioms GlobalResolutions.Kernel.Bar.Cut.frontInput_original

#check GlobalResolutions.Kernel.Bar.Cut.backInput_original
#print axioms GlobalResolutions.Kernel.Bar.Cut.backInput_original

#check GlobalResolutions.Kernel.Bar.prefixDegree_eq_slots
#print axioms GlobalResolutions.Kernel.Bar.prefixDegree_eq_slots

#check GlobalResolutions.Kernel.Bar.Operation.sign_eq
#print axioms GlobalResolutions.Kernel.Bar.Operation.sign_eq

#check GlobalResolutions.Kernel.Bar.Operation.term_eq
#print axioms GlobalResolutions.Kernel.Bar.Operation.term_eq

#check GlobalResolutions.Kernel.Bar.Operation.refined_eq_suspended
#print axioms GlobalResolutions.Kernel.Bar.Operation.refined_eq_suspended

#check GlobalResolutions.Kernel.Bar.Operation.outputDegree_new
#print axioms GlobalResolutions.Kernel.Bar.Operation.outputDegree_new

#check GlobalResolutions.Kernel.Bar.cutTerm_eq_suspended
#print axioms GlobalResolutions.Kernel.Bar.cutTerm_eq_suspended

#check GlobalResolutions.Kernel.Bar.cutExpanded_eq_suspended
#print axioms GlobalResolutions.Kernel.Bar.cutExpanded_eq_suspended

#check GlobalResolutions.Kernel.Bar.faceTerm_eq_suspended
#print axioms GlobalResolutions.Kernel.Bar.faceTerm_eq_suspended

#check GlobalResolutions.Kernel.Bar.uniqueDiffOn_ordered
#print axioms GlobalResolutions.Kernel.Bar.uniqueDiffOn_ordered

#check GlobalResolutions.Kernel.Bar.exteriorDerivative_eq_extDeriv
#print axioms GlobalResolutions.Kernel.Bar.exteriorDerivative_eq_extDeriv

#check GlobalResolutions.Kernel.Bar.SmoothForm.exteriorDerivative_exteriorDerivative
#print axioms GlobalResolutions.Kernel.Bar.SmoothForm.exteriorDerivative_exteriorDerivative

#check GlobalResolutions.Kernel.Bar.SmoothForms.differential
#print axioms GlobalResolutions.Kernel.Bar.SmoothForms.differential

#check GlobalResolutions.Kernel.Bar.wedge_apply
#print axioms GlobalResolutions.Kernel.Bar.wedge_apply

#check GlobalResolutions.Kernel.Bar.product_eval
#print axioms GlobalResolutions.Kernel.Bar.product_eval

#check GlobalResolutions.Kernel.Bar.product_zero_apply
#print axioms GlobalResolutions.Kernel.Bar.product_zero_apply

#check GlobalResolutions.Kernel.Bar.SmoothForms.product
#print axioms GlobalResolutions.Kernel.Bar.SmoothForms.product

#check GlobalResolutions.Kernel.Bar.Face.map_omitVertex
#print axioms GlobalResolutions.Kernel.Bar.Face.map_omitVertex

#check GlobalResolutions.Kernel.Bar.Face.map_front
#print axioms GlobalResolutions.Kernel.Bar.Face.map_front

#check GlobalResolutions.Kernel.Bar.Face.map_back
#print axioms GlobalResolutions.Kernel.Bar.Face.map_back

#check GlobalResolutions.Kernel.Bar.Face.pullForm_eq_zero
#print axioms GlobalResolutions.Kernel.Bar.Face.pullForm_eq_zero

#check GlobalResolutions.Kernel.Bar.SmoothForms.pull
#print axioms GlobalResolutions.Kernel.Bar.SmoothForms.pull

#check GlobalResolutions.Kernel.Bar.Operation.smooth_inputs
#print axioms GlobalResolutions.Kernel.Bar.Operation.smooth_inputs

#check GlobalResolutions.Kernel.Bar.Operation.smooth_pieceInputs
#print axioms GlobalResolutions.Kernel.Bar.Operation.smooth_pieceInputs

#check GlobalResolutions.Kernel.Bar.Operation.value_eq_sum
#print axioms GlobalResolutions.Kernel.Bar.Operation.value_eq_sum

#check GlobalResolutions.Kernel.Bar.expanded_sum_input
#print axioms GlobalResolutions.Kernel.Bar.expanded_sum_input

#check GlobalResolutions.Kernel.Bar.Operation.refined_eq_sum_parts
#print axioms GlobalResolutions.Kernel.Bar.Operation.refined_eq_sum_parts

#check GlobalResolutions.Kernel.Bar.Operation.term_eq_original_sum
#print axioms GlobalResolutions.Kernel.Bar.Operation.term_eq_original_sum

#check GlobalResolutions.Kernel.Bar.Operation.originalPart_off
#print axioms GlobalResolutions.Kernel.Bar.Operation.originalPart_off

#check GlobalResolutions.Kernel.Bar.Operation.original_support
#print axioms GlobalResolutions.Kernel.Bar.Operation.original_support

#check GlobalResolutions.Kernel.Bar.originalFaceTerm_support
#print axioms GlobalResolutions.Kernel.Bar.originalFaceTerm_support

#check GlobalResolutions.Kernel.Bar.originalCutTerm_support
#print axioms GlobalResolutions.Kernel.Bar.originalCutTerm_support

#check GlobalResolutions.Kernel.Bar.Operation.normal_components
#print axioms GlobalResolutions.Kernel.Bar.Operation.normal_components

#check GlobalResolutions.Kernel.Bar.Operation.normal_original
#print axioms GlobalResolutions.Kernel.Bar.Operation.normal_original

#check GlobalResolutions.Kernel.Bar.normal_original_faces
#print axioms GlobalResolutions.Kernel.Bar.normal_original_faces

#check GlobalResolutions.Kernel.Bar.normal_original_cuts
#print axioms GlobalResolutions.Kernel.Bar.normal_original_cuts

#check GlobalResolutions.Kernel.Bar.normal_allCuts
#print axioms GlobalResolutions.Kernel.Bar.normal_allCuts

#check GlobalResolutions.Kernel.Bar.normal_inputTerm
#print axioms GlobalResolutions.Kernel.Bar.normal_inputTerm

#check GlobalResolutions.Kernel.Bar.normal_outputTerm
#print axioms GlobalResolutions.Kernel.Bar.normal_outputTerm

#check GlobalResolutions.Kernel.Bar.normal_inputWord
#print axioms GlobalResolutions.Kernel.Bar.normal_inputWord

#check GlobalResolutions.Kernel.Bar.normal_outputWord
#print axioms GlobalResolutions.Kernel.Bar.normal_outputWord

#check GlobalResolutions.Kernel.Bar.normal_inputGroup
#print axioms GlobalResolutions.Kernel.Bar.normal_inputGroup

#check GlobalResolutions.Kernel.Bar.normal_outputGroup
#print axioms GlobalResolutions.Kernel.Bar.normal_outputGroup

#check GlobalResolutions.Kernel.Bar.extends_inputSum
#print axioms GlobalResolutions.Kernel.Bar.extends_inputSum

#check GlobalResolutions.Kernel.Bar.extends_outputSum
#print axioms GlobalResolutions.Kernel.Bar.extends_outputSum

#check GlobalResolutions.Kernel.Bar.inputSum_family
#print axioms GlobalResolutions.Kernel.Bar.inputSum_family

#check GlobalResolutions.Kernel.Bar.outputSum_family
#print axioms GlobalResolutions.Kernel.Bar.outputSum_family

#check GlobalResolutions.Kernel.Bar.normal_bar_chart
#print axioms GlobalResolutions.Kernel.Bar.normal_bar_chart

#check GlobalResolutions.Kernel.Bar.smooth_bar
#print axioms GlobalResolutions.Kernel.Bar.smooth_bar

#check GlobalResolutions.Kernel.Bar.Change.sum_steps
#print axioms GlobalResolutions.Kernel.Bar.Change.sum_steps

#check GlobalResolutions.Kernel.Bar.Operation.shift_inputs
#print axioms GlobalResolutions.Kernel.Bar.Operation.shift_inputs

#check GlobalResolutions.Kernel.Bar.expanded_mem_shift
#print axioms GlobalResolutions.Kernel.Bar.expanded_mem_shift

#check GlobalResolutions.Kernel.Bar.Operation.original_mem_shift
#print axioms GlobalResolutions.Kernel.Bar.Operation.original_mem_shift

#check GlobalResolutions.Kernel.Bar.cutFactors_endpoints
#print axioms GlobalResolutions.Kernel.Bar.cutFactors_endpoints

#check GlobalResolutions.Kernel.Bar.inputTerm_mem_shift
#print axioms GlobalResolutions.Kernel.Bar.inputTerm_mem_shift

#check GlobalResolutions.Kernel.Bar.outputTerm_mem_shift
#print axioms GlobalResolutions.Kernel.Bar.outputTerm_mem_shift

#check GlobalResolutions.Kernel.Bar.inputSum_endpoints
#print axioms GlobalResolutions.Kernel.Bar.inputSum_endpoints

#check GlobalResolutions.Kernel.Bar.outputSum_endpoints
#print axioms GlobalResolutions.Kernel.Bar.outputSum_endpoints

#check GlobalResolutions.Kernel.Bar.Operation.binary_total_vertex_unary
#print axioms GlobalResolutions.Kernel.Bar.Operation.binary_total_vertex_unary

#check GlobalResolutions.Kernel.Bar.Operation.binary_total_vertex_binary
#print axioms GlobalResolutions.Kernel.Bar.Operation.binary_total_vertex_binary

#check GlobalResolutions.Kernel.Bar.allCuts_vertex_eq_binary_total
#print axioms GlobalResolutions.Kernel.Bar.allCuts_vertex_eq_binary_total

#check GlobalResolutions.Kernel.Bar.sums_eq_vertex
#print axioms GlobalResolutions.Kernel.Bar.sums_eq_vertex

#check GlobalResolutions.Kernel.Bar.inputWord_support
#print axioms GlobalResolutions.Kernel.Bar.inputWord_support

#check GlobalResolutions.Kernel.Bar.outputWord_support
#print axioms GlobalResolutions.Kernel.Bar.outputWord_support

#check GlobalResolutions.Kernel.Bar.sums_eq_of_contributing
#print axioms GlobalResolutions.Kernel.Bar.sums_eq_of_contributing

#check GlobalResolutions.Raw.splits_eq_sum
#print axioms GlobalResolutions.Raw.splits_eq_sum

#check GlobalResolutions.Raw.signedProduct_eq_mul
#print axioms GlobalResolutions.Raw.signedProduct_eq_mul

#check GlobalResolutions.Raw.full_eq
#print axioms GlobalResolutions.Raw.full_eq

#check GlobalResolutions.Raw.edge_flat
#print axioms GlobalResolutions.Raw.edge_flat

#check GlobalResolutions.Raw.add_edge_curvature
#print axioms GlobalResolutions.Raw.add_edge_curvature

#check GlobalResolutions.Raw.add_edge_mc_iff
#print axioms GlobalResolutions.Raw.add_edge_mc_iff

#check GlobalResolutions.Raw.full_twisted
#print axioms GlobalResolutions.Raw.full_twisted

#check GlobalResolutions.Raw.Cochain.Normalized.full
#print axioms GlobalResolutions.Raw.Cochain.Normalized.full

#check GlobalResolutions.Raw.Cochain.Normalized.signedProduct
#print axioms GlobalResolutions.Raw.Cochain.Normalized.signedProduct

#check GlobalResolutions.Kernel.Bar.Change.sum_unary
#print axioms GlobalResolutions.Kernel.Bar.Change.sum_unary

#check GlobalResolutions.Kernel.Bar.Change.sum_binary
#print axioms GlobalResolutions.Kernel.Bar.Change.sum_binary

#check GlobalResolutions.Kernel.Bar.Change.dStruct_replace
#print axioms GlobalResolutions.Kernel.Bar.Change.dStruct_replace

#check GlobalResolutions.Kernel.Bar.Change.dStruct_degrees
#print axioms GlobalResolutions.Kernel.Bar.Change.dStruct_degrees

#check GlobalResolutions.Kernel.Bar.Change.dMap_replace
#print axioms GlobalResolutions.Kernel.Bar.Change.dMap_replace

#check GlobalResolutions.Kernel.Bar.Change.dMap_degrees
#print axioms GlobalResolutions.Kernel.Bar.Change.dMap_degrees

#check GlobalResolutions.Kernel.Bar.Change.mapPair_replace
#print axioms GlobalResolutions.Kernel.Bar.Change.mapPair_replace

#check GlobalResolutions.Kernel.Bar.Change.mapPair_degrees
#print axioms GlobalResolutions.Kernel.Bar.Change.mapPair_degrees

#check GlobalResolutions.Kernel.Bar.Change.dStruct_sign
#print axioms GlobalResolutions.Kernel.Bar.Change.dStruct_sign

#check GlobalResolutions.Kernel.Bar.Change.structPair_sign
#print axioms GlobalResolutions.Kernel.Bar.Change.structPair_sign

#check GlobalResolutions.Kernel.Bar.Change.dMap_sign
#print axioms GlobalResolutions.Kernel.Bar.Change.dMap_sign

#check GlobalResolutions.Kernel.Bar.Change.leftStruct_sign
#print axioms GlobalResolutions.Kernel.Bar.Change.leftStruct_sign

#check GlobalResolutions.Kernel.Bar.Change.rightStruct_sign
#print axioms GlobalResolutions.Kernel.Bar.Change.rightStruct_sign

#check GlobalResolutions.Kernel.Bar.Change.mapPair_sign
#print axioms GlobalResolutions.Kernel.Bar.Change.mapPair_sign

#check GlobalResolutions.Kernel.Bar.series_congr
#print axioms GlobalResolutions.Kernel.Bar.series_congr

#check GlobalResolutions.Kernel.Bar.series_sum_input
#print axioms GlobalResolutions.Kernel.Bar.series_sum_input

#check GlobalResolutions.Kernel.Bar.series_smul_input_on
#print axioms GlobalResolutions.Kernel.Bar.series_smul_input_on

#check GlobalResolutions.Kernel.Bar.series_zero_input
#print axioms GlobalResolutions.Kernel.Bar.series_zero_input

#check GlobalResolutions.Kernel.Bar.Change.series_add
#print axioms GlobalResolutions.Kernel.Bar.Change.series_add

#check GlobalResolutions.Kernel.Bar.Change.series_smul
#print axioms GlobalResolutions.Kernel.Bar.Change.series_smul

#check GlobalResolutions.Kernel.Bar.Change.series_zero
#print axioms GlobalResolutions.Kernel.Bar.Change.series_zero

#check GlobalResolutions.Kernel.Bar.curvatureTerms_zero
#print axioms GlobalResolutions.Kernel.Bar.curvatureTerms_zero

#check GlobalResolutions.Kernel.Bar.homTerms_zero
#print axioms GlobalResolutions.Kernel.Bar.homTerms_zero

#check GlobalResolutions.Kernel.Bar.compositionTerms_zero
#print axioms GlobalResolutions.Kernel.Bar.compositionTerms_zero

#check GlobalResolutions.Kernel.Bar.compositionTerms_one
#print axioms GlobalResolutions.Kernel.Bar.compositionTerms_one

#check GlobalResolutions.Kernel.Bar.inputSum_eq
#print axioms GlobalResolutions.Kernel.Bar.inputSum_eq

#check GlobalResolutions.Kernel.Bar.inputSum_of_flat
#print axioms GlobalResolutions.Kernel.Bar.inputSum_of_flat

#check GlobalResolutions.Kernel.Bar.bare_split
#print axioms GlobalResolutions.Kernel.Bar.bare_split

#check GlobalResolutions.Kernel.Bar.cutSign_normalized
#print axioms GlobalResolutions.Kernel.Bar.cutSign_normalized

#check GlobalResolutions.Kernel.Bar.cutExponent_source
#print axioms GlobalResolutions.Kernel.Bar.cutExponent_source

#check GlobalResolutions.Kernel.Bar.cutExponent_target
#print axioms GlobalResolutions.Kernel.Bar.cutExponent_target

#check GlobalResolutions.Kernel.Bar.Face.pull_comp
#print axioms GlobalResolutions.Kernel.Bar.Face.pull_comp

#check GlobalResolutions.Kernel.Bar.Face.pullback_faceSeries
#print axioms GlobalResolutions.Kernel.Bar.Face.pullback_faceSeries

#check GlobalResolutions.Kernel.Bar.Face.pull_product
#print axioms GlobalResolutions.Kernel.Bar.Face.pull_product

#check GlobalResolutions.Kernel.Bar.Face.pull_differential
#print axioms GlobalResolutions.Kernel.Bar.Face.pull_differential

#check GlobalResolutions.Kernel.Bar.Face.pull_curvature
#print axioms GlobalResolutions.Kernel.Bar.Face.pull_curvature

#check GlobalResolutions.Kernel.Bar.Face.pull_homDifferential
#print axioms GlobalResolutions.Kernel.Bar.Face.pull_homDifferential

#check GlobalResolutions.Kernel.Bar.FlatAt.pull
#print axioms GlobalResolutions.Kernel.Bar.FlatAt.pull

#check GlobalResolutions.Kernel.Bar.Face.ext_normalized
#print axioms GlobalResolutions.Kernel.Bar.Face.ext_normalized

#check GlobalResolutions.Kernel.Bar.faceSeries_normalized
#print axioms GlobalResolutions.Kernel.Bar.faceSeries_normalized

#check GlobalResolutions.Kernel.Bar.faceSeries_taylor
#print axioms GlobalResolutions.Kernel.Bar.faceSeries_taylor

#check GlobalResolutions.Kernel.Bar.faceSeries_vertex_object
#print axioms GlobalResolutions.Kernel.Bar.faceSeries_vertex_object

#check GlobalResolutions.Kernel.Bar.faceSeries_vertex_unary
#print axioms GlobalResolutions.Kernel.Bar.faceSeries_vertex_unary

#check GlobalResolutions.Kernel.Bar.faceSeries_vertex_higher
#print axioms GlobalResolutions.Kernel.Bar.faceSeries_vertex_higher

#check GlobalResolutions.Kernel.Bar.fullFaces_eq
#print axioms GlobalResolutions.Kernel.Bar.fullFaces_eq

#check GlobalResolutions.Kernel.Bar.splitProduct_eq
#print axioms GlobalResolutions.Kernel.Bar.splitProduct_eq

#check GlobalResolutions.Kernel.Bar.allCuts_neg
#print axioms GlobalResolutions.Kernel.Bar.allCuts_neg

#check GlobalResolutions.Kernel.Bar.taylorProduct_source
#print axioms GlobalResolutions.Kernel.Bar.taylorProduct_source

#check GlobalResolutions.Kernel.Bar.taylorProduct_target
#print axioms GlobalResolutions.Kernel.Bar.taylorProduct_target

#check GlobalResolutions.Kernel.Bar.outputSum_eq
#print axioms GlobalResolutions.Kernel.Bar.outputSum_eq

#check GlobalResolutions.Kernel.Bar.outputSum_object
#print axioms GlobalResolutions.Kernel.Bar.outputSum_object

#check GlobalResolutions.Kernel.Bar.outputSum_positive
#print axioms GlobalResolutions.Kernel.Bar.outputSum_positive

#check GlobalResolutions.Kernel.Bar.interiorProducts_one
#print axioms GlobalResolutions.Kernel.Bar.interiorProducts_one

#check GlobalResolutions.Kernel.Bar.targetCochain_normalized
#print axioms GlobalResolutions.Kernel.Bar.targetCochain_normalized

#check GlobalResolutions.Kernel.Bar.targetCochain_apply
#print axioms GlobalResolutions.Kernel.Bar.targetCochain_apply

#check GlobalResolutions.Kernel.Bar.targetCochain_object
#print axioms GlobalResolutions.Kernel.Bar.targetCochain_object

#check GlobalResolutions.Kernel.Bar.targetCochain_positive
#print axioms GlobalResolutions.Kernel.Bar.targetCochain_positive

#check GlobalResolutions.Kernel.Bar.homCochain_normalized
#print axioms GlobalResolutions.Kernel.Bar.homCochain_normalized

#check GlobalResolutions.Kernel.Bar.homCochain_apply
#print axioms GlobalResolutions.Kernel.Bar.homCochain_apply

#check GlobalResolutions.Kernel.Bar.compositionCochain_normalized
#print axioms GlobalResolutions.Kernel.Bar.compositionCochain_normalized

#check GlobalResolutions.Kernel.Bar.compositionCochain_apply
#print axioms GlobalResolutions.Kernel.Bar.compositionCochain_apply

#check GlobalResolutions.Kernel.Bar.series_mem_matrixCoeff
#print axioms GlobalResolutions.Kernel.Bar.series_mem_matrixCoeff

#check GlobalResolutions.Kernel.Bar.series_zero_of_matrixWidth
#print axioms GlobalResolutions.Kernel.Bar.series_zero_of_matrixWidth

#check GlobalResolutions.Kernel.Bar.series_mem_matrixBlock
#print axioms GlobalResolutions.Kernel.Bar.series_mem_matrixBlock

#check GlobalResolutions.Kernel.Bar.full_twisted_matrixBlock
#print axioms GlobalResolutions.Kernel.Bar.full_twisted_matrixBlock

#check GlobalResolutions.Kernel.Bar.add_projectorEdge_curvature
#print axioms GlobalResolutions.Kernel.Bar.add_projectorEdge_curvature

#check GlobalResolutions.Kernel.Bar.framedAt_iff_inputSupport
#print axioms GlobalResolutions.Kernel.Bar.framedAt_iff_inputSupport

#check GlobalResolutions.Kernel.Bar.FramedAt.pull
#print axioms GlobalResolutions.Kernel.Bar.FramedAt.pull

#check GlobalResolutions.Kernel.Bar.FramedAt.substring
#print axioms GlobalResolutions.Kernel.Bar.FramedAt.substring

#check GlobalResolutions.Kernel.Bar.FramedAt.faceSeries_grade
#print axioms GlobalResolutions.Kernel.Bar.FramedAt.faceSeries_grade

#check GlobalResolutions.Kernel.Bar.FramedAt.faceSeries_block
#print axioms GlobalResolutions.Kernel.Bar.FramedAt.faceSeries_block

#check GlobalResolutions.Kernel.Bar.FramedAt.objectCochain_grade
#print axioms GlobalResolutions.Kernel.Bar.FramedAt.objectCochain_grade

#check GlobalResolutions.Kernel.Bar.FramedAt.objectCochain_block
#print axioms GlobalResolutions.Kernel.Bar.FramedAt.objectCochain_block

#check GlobalResolutions.Kernel.Bar.objectCochain_vertex
#print axioms GlobalResolutions.Kernel.Bar.objectCochain_vertex

#check GlobalResolutions.Kernel.Bar.objectCochain_objectValue
#print axioms GlobalResolutions.Kernel.Bar.objectCochain_objectValue

#check GlobalResolutions.Kernel.Bar.FramedAt.dMap
#print axioms GlobalResolutions.Kernel.Bar.FramedAt.dMap

#check GlobalResolutions.Kernel.Bar.FramedAt.mapPair
#print axioms GlobalResolutions.Kernel.Bar.FramedAt.mapPair

#check GlobalResolutions.Kernel.Bar.FramedAt.homCochain_grade
#print axioms GlobalResolutions.Kernel.Bar.FramedAt.homCochain_grade

#check GlobalResolutions.Kernel.Bar.FramedAt.homCochain_block
#print axioms GlobalResolutions.Kernel.Bar.FramedAt.homCochain_block

#check GlobalResolutions.Kernel.Bar.FramedAt.compositionCochain_grade
#print axioms GlobalResolutions.Kernel.Bar.FramedAt.compositionCochain_grade

#check GlobalResolutions.Kernel.Bar.FramedAt.compositionCochain_block
#print axioms GlobalResolutions.Kernel.Bar.FramedAt.compositionCochain_block

#check GlobalResolutions.Kernel.Bar.FramedAt.taylorProduct_eq_mul
#print axioms GlobalResolutions.Kernel.Bar.FramedAt.taylorProduct_eq_mul

#check GlobalResolutions.Kernel.Bar.FramedAt.targetCochain_curvature
#print axioms GlobalResolutions.Kernel.Bar.FramedAt.targetCochain_curvature

#check GlobalResolutions.Kernel.Bar.FramedAt.twistedTarget_eq
#print axioms GlobalResolutions.Kernel.Bar.FramedAt.twistedTarget_eq

#check GlobalResolutions.Kernel.Bar.FramedAt.targetCochain_differential
#print axioms GlobalResolutions.Kernel.Bar.FramedAt.targetCochain_differential

#check GlobalResolutions.Kernel.Bar.faceWordIdentities_vertex
#print axioms GlobalResolutions.Kernel.Bar.faceWordIdentities_vertex

#check GlobalResolutions.Kernel.Bar.FaceWordIdentities.pull
#print axioms GlobalResolutions.Kernel.Bar.FaceWordIdentities.pull

#check GlobalResolutions.Kernel.Bar.outputSum_of_flat
#print axioms GlobalResolutions.Kernel.Bar.outputSum_of_flat

#check GlobalResolutions.Kernel.Bar.cochain_equation
#print axioms GlobalResolutions.Kernel.Bar.cochain_equation

#check GlobalResolutions.Kernel.Bar.FramedAt.object_mc
#print axioms GlobalResolutions.Kernel.Bar.FramedAt.object_mc

#check GlobalResolutions.Kernel.Bar.FramedAt.twisting
#print axioms GlobalResolutions.Kernel.Bar.FramedAt.twisting

#check GlobalResolutions.Kernel.Bar.FramedAt.taylor_equation
#print axioms GlobalResolutions.Kernel.Bar.FramedAt.taylor_equation

#check GlobalResolutions.Kernel.Bar.FramedAt.taylor_equation_D
#print axioms GlobalResolutions.Kernel.Bar.FramedAt.taylor_equation_D

#check GlobalResolutions.Kernel.OrderedSlice.insertNth_mem_ordered_iff
#print axioms GlobalResolutions.Kernel.OrderedSlice.insertNth_mem_ordered_iff

#check GlobalResolutions.Kernel.OrderedSlice.integral_slices
#print axioms GlobalResolutions.Kernel.OrderedSlice.integral_slices

#check GlobalResolutions.Kernel.OrderedSlice.integral_deriv
#print axioms GlobalResolutions.Kernel.OrderedSlice.integral_deriv

#check GlobalResolutions.Kernel.Bar.Edge.integral_nil
#print axioms GlobalResolutions.Kernel.Bar.Edge.integral_nil

#check GlobalResolutions.Kernel.Bar.Edge.continuousOn_eval
#print axioms GlobalResolutions.Kernel.Bar.Edge.continuousOn_eval

#check GlobalResolutions.Kernel.Bar.Edge.integral_boundary
#print axioms GlobalResolutions.Kernel.Bar.Edge.integral_boundary

#check GlobalResolutions.Kernel.Bar.Edge.integral_ofFn
#print axioms GlobalResolutions.Kernel.Bar.Edge.integral_ofFn

#check GlobalResolutions.Kernel.Bar.Edge.expanded_edge
#print axioms GlobalResolutions.Kernel.Bar.Edge.expanded_edge

#check GlobalResolutions.Kernel.Bar.Edge.continuousOn_factor
#print axioms GlobalResolutions.Kernel.Bar.Edge.continuousOn_factor

#check GlobalResolutions.Kernel.Bar.Edge.hasDerivWithinAt_value
#print axioms GlobalResolutions.Kernel.Bar.Edge.hasDerivWithinAt_value

#check GlobalResolutions.Kernel.Bar.Edge.continuousOn_letters
#print axioms GlobalResolutions.Kernel.Bar.Edge.continuousOn_letters

#check GlobalResolutions.Kernel.Bar.Edge.integral_smul_slot
#print axioms GlobalResolutions.Kernel.Bar.Edge.integral_smul_slot

#check GlobalResolutions.Kernel.Bar.Edge.inputWord_edge
#print axioms GlobalResolutions.Kernel.Bar.Edge.inputWord_edge

#check GlobalResolutions.Kernel.Bar.Edge.originalExpanded_endpoint
#print axioms GlobalResolutions.Kernel.Bar.Edge.originalExpanded_endpoint

#check GlobalResolutions.Kernel.Bar.Edge.originalCut_first
#print axioms GlobalResolutions.Kernel.Bar.Edge.originalCut_first

#check GlobalResolutions.Kernel.Bar.Edge.originalCut_last
#print axioms GlobalResolutions.Kernel.Bar.Edge.originalCut_last

#check GlobalResolutions.Kernel.Bar.Edge.outputWord_edge
#print axioms GlobalResolutions.Kernel.Bar.Edge.outputWord_edge

#check GlobalResolutions.Kernel.Bar.Contributing.edge
#print axioms GlobalResolutions.Kernel.Bar.Contributing.edge

#check GlobalResolutions.Kernel.Bar.edge_word
#print axioms GlobalResolutions.Kernel.Bar.edge_word

#check GlobalResolutions.Kernel.Bar.edge_sums
#print axioms GlobalResolutions.Kernel.Bar.edge_sums

#check GlobalResolutions.Kernel.Bar.faceWordIdentities_iff_higher
#print axioms GlobalResolutions.Kernel.Bar.faceWordIdentities_iff_higher

#check GlobalResolutions.Kernel.Bar.faceWordIdentities_of_le_one
#print axioms GlobalResolutions.Kernel.Bar.faceWordIdentities_of_le_one

#check GlobalResolutions.Kernel.Bar.cochain_equation_face
#print axioms GlobalResolutions.Kernel.Bar.cochain_equation_face

#check GlobalResolutions.Kernel.Bar.FramedAt.object_mc_of_le_one
#print axioms GlobalResolutions.Kernel.Bar.FramedAt.object_mc_of_le_one

#check GlobalResolutions.Kernel.Bar.FramedAt.edge_chain
#print axioms GlobalResolutions.Kernel.Bar.FramedAt.edge_chain

#check GlobalResolutions.Kernel.Bar.FramedAt.taylor_equation_D_of_le_one
#print axioms GlobalResolutions.Kernel.Bar.FramedAt.taylor_equation_D_of_le_one

#check GlobalResolutions.Kernel.Bar.FramedAt.taylor_equation_face
#print axioms GlobalResolutions.Kernel.Bar.FramedAt.taylor_equation_face

#check GlobalResolutions.Cohesive.intervalCoefficient_continuous
#print axioms GlobalResolutions.Cohesive.intervalCoefficient_continuous

#check GlobalResolutions.Cohesive.TransportOn.interval
#print axioms GlobalResolutions.Cohesive.TransportOn.interval

#check GlobalResolutions.Cohesive.TransportOn.reverse
#print axioms GlobalResolutions.Cohesive.TransportOn.reverse

#check GlobalResolutions.Cohesive.TransportOn.unique
#print axioms GlobalResolutions.Cohesive.TransportOn.unique

#check GlobalResolutions.Cohesive.TransportOn.interval_bound
#print axioms GlobalResolutions.Cohesive.TransportOn.interval_bound

#check GlobalResolutions.Kernel.Bar.Edge.norm_integral_le
#print axioms GlobalResolutions.Kernel.Bar.Edge.norm_integral_le

#check GlobalResolutions.Kernel.Bar.Edge.summable_norm_replicate
#print axioms GlobalResolutions.Kernel.Bar.Edge.summable_norm_replicate

#check GlobalResolutions.Kernel.Bar.Edge.hasSum_transport
#print axioms GlobalResolutions.Kernel.Bar.Edge.hasSum_transport

#check GlobalResolutions.Kernel.Twist.objectTerm_edge
#print axioms GlobalResolutions.Kernel.Twist.objectTerm_edge

#check GlobalResolutions.Kernel.Twist.summable_norm_objectTerm_edge
#print axioms GlobalResolutions.Kernel.Twist.summable_norm_objectTerm_edge

#check GlobalResolutions.Kernel.Twist.hasSum_objectTerm_edge
#print axioms GlobalResolutions.Kernel.Twist.hasSum_objectTerm_edge

#check GlobalResolutions.Kernel.Twist.objectValue_edge_inverse
#print axioms GlobalResolutions.Kernel.Twist.objectValue_edge_inverse

#check GlobalResolutions.Kernel.Twist.objectValue_edge_transport
#print axioms GlobalResolutions.Kernel.Twist.objectValue_edge_transport

#check GlobalResolutions.Kernel.Twist.objectValue_edge_isUnit
#print axioms GlobalResolutions.Kernel.Twist.objectValue_edge_isUnit

#check GlobalResolutions.Kernel.Twist.objectValue_edge_eq
#print axioms GlobalResolutions.Kernel.Twist.objectValue_edge_eq

#check GlobalResolutions.Kernel.Twist.objectValue_edge_solution
#print axioms GlobalResolutions.Kernel.Twist.objectValue_edge_solution

#check GlobalResolutions.Kernel.Twist.subinterval_apply
#print axioms GlobalResolutions.Kernel.Twist.subinterval_apply

#check GlobalResolutions.Kernel.Twist.subinterval_full
#print axioms GlobalResolutions.Kernel.Twist.subinterval_full

#check GlobalResolutions.Kernel.Twist.edgeCoefficient_subinterval
#print axioms GlobalResolutions.Kernel.Twist.edgeCoefficient_subinterval

#check GlobalResolutions.Kernel.Twist.objectValue_subinterval
#print axioms GlobalResolutions.Kernel.Twist.objectValue_subinterval

#check GlobalResolutions.Kernel.Twist.objectValue_subinterval_mul
#print axioms GlobalResolutions.Kernel.Twist.objectValue_subinterval_mul

#check GlobalResolutions.Kernel.Twist.objectValue_subinterval_self
#print axioms GlobalResolutions.Kernel.Twist.objectValue_subinterval_self

#check GlobalResolutions.Kernel.Twist.objectValue_edge_equation
#print axioms GlobalResolutions.Kernel.Twist.objectValue_edge_equation

#check GlobalResolutions.Kernel.Twist.objectValue_reversed_transport
#print axioms GlobalResolutions.Kernel.Twist.objectValue_reversed_transport

#check GlobalResolutions.Kernel.Twist.objectValue_subinterval_bound
#print axioms GlobalResolutions.Kernel.Twist.objectValue_subinterval_bound

#check GlobalResolutions.Kernel.Bar.Face.connection_apply
#print axioms GlobalResolutions.Kernel.Bar.Face.connection_apply

#check GlobalResolutions.Kernel.Bar.SmoothForms.connection
#print axioms GlobalResolutions.Kernel.Bar.SmoothForms.connection

#check GlobalResolutions.Kernel.Bar.SmoothForms.connection_estimate
#print axioms GlobalResolutions.Kernel.Bar.SmoothForms.connection_estimate

#check GlobalResolutions.Kernel.Bar.objectCochain_edge_completion
#print axioms GlobalResolutions.Kernel.Bar.objectCochain_edge_completion

#check GlobalResolutions.Kernel.Bar.objectCochain_edge_inverse
#print axioms GlobalResolutions.Kernel.Bar.objectCochain_edge_inverse

#check GlobalResolutions.Kernel.Bar.block_inverse
#print axioms GlobalResolutions.Kernel.Bar.block_inverse

#check GlobalResolutions.Kernel.Bar.block_inverse_intertwines
#print axioms GlobalResolutions.Kernel.Bar.block_inverse_intertwines

#check GlobalResolutions.Kernel.Bar.projector_mulVec
#print axioms GlobalResolutions.Kernel.Bar.projector_mulVec

#check GlobalResolutions.Kernel.Bar.blockComplex_d
#print axioms GlobalResolutions.Kernel.Bar.blockComplex_d

#check GlobalResolutions.Kernel.Bar.blockComplex_d_apply
#print axioms GlobalResolutions.Kernel.Bar.blockComplex_d_apply

#check GlobalResolutions.Kernel.Bar.blockComplexMap_apply
#print axioms GlobalResolutions.Kernel.Bar.blockComplexMap_apply

#check GlobalResolutions.Kernel.Bar.blockComplexMap_comp
#print axioms GlobalResolutions.Kernel.Bar.blockComplexMap_comp

#check GlobalResolutions.Kernel.Bar.blockComplexMap_quasiIso
#print axioms GlobalResolutions.Kernel.Bar.blockComplexMap_quasiIso

#check GlobalResolutions.Kernel.Bar.FramedAt.objectCochain_shift
#print axioms GlobalResolutions.Kernel.Bar.FramedAt.objectCochain_shift

#check GlobalResolutions.Kernel.Bar.FramedAt.vertex_differential
#print axioms GlobalResolutions.Kernel.Bar.FramedAt.vertex_differential

#check GlobalResolutions.Kernel.Bar.FramedAt.edge_degree
#print axioms GlobalResolutions.Kernel.Bar.FramedAt.edge_degree

#check GlobalResolutions.Kernel.Bar.FramedAt.edge_inverse
#print axioms GlobalResolutions.Kernel.Bar.FramedAt.edge_inverse

#check GlobalResolutions.Kernel.Bar.FramedAt.edgeMap_apply
#print axioms GlobalResolutions.Kernel.Bar.FramedAt.edgeMap_apply

#check GlobalResolutions.Kernel.Bar.FramedAt.edge_isomorphism
#print axioms GlobalResolutions.Kernel.Bar.FramedAt.edge_isomorphism

#check GlobalResolutions.Kernel.Bar.FramedAt.edge_quasiIso
#print axioms GlobalResolutions.Kernel.Bar.FramedAt.edge_quasiIso

#check GlobalResolutions.Kernel.Twist.extend_object_subinterval
#print axioms GlobalResolutions.Kernel.Twist.extend_object_subinterval

#check GlobalResolutions.Kernel.Twist.normal_object_subinterval
#print axioms GlobalResolutions.Kernel.Twist.normal_object_subinterval

#check GlobalResolutions.Kernel.Bar.Extends.contMDiffWithinAt_prod
#print axioms GlobalResolutions.Kernel.Bar.Extends.contMDiffWithinAt_prod

#check GlobalResolutions.Kernel.Bar.ChartSmooth.connection
#print axioms GlobalResolutions.Kernel.Bar.ChartSmooth.connection

#check GlobalResolutions.Kernel.Bar.SmoothForms.extends_transport
#print axioms GlobalResolutions.Kernel.Bar.SmoothForms.extends_transport

#check GlobalResolutions.Kernel.Bar.ChartSmooth.relative_transport
#print axioms GlobalResolutions.Kernel.Bar.ChartSmooth.relative_transport

#check GlobalResolutions.Kernel.Bar.ChartSmooth.exists_smooth_transport
#print axioms GlobalResolutions.Kernel.Bar.ChartSmooth.exists_smooth_transport

#check GlobalResolutions.Kernel.Bar.objectCochain_family
#print axioms GlobalResolutions.Kernel.Bar.objectCochain_family

#check GlobalResolutions.Kernel.Bar.FramedAt.chart_edge_isomorphism
#print axioms GlobalResolutions.Kernel.Bar.FramedAt.chart_edge_isomorphism

#check GlobalResolutions.Kernel.Bar.ZeroFormAt
#print axioms GlobalResolutions.Kernel.Bar.ZeroFormAt

#check GlobalResolutions.Kernel.Bar.ZeroFormAt.pull
#print axioms GlobalResolutions.Kernel.Bar.ZeroFormAt.pull

#check GlobalResolutions.Kernel.Bar.topValue_zeroForm_ae
#print axioms GlobalResolutions.Kernel.Bar.topValue_zeroForm_ae

#check GlobalResolutions.Kernel.Bar.rawTerm_zeroForm
#print axioms GlobalResolutions.Kernel.Bar.rawTerm_zeroForm

#check GlobalResolutions.Kernel.Bar.expanded_zeroForm
#print axioms GlobalResolutions.Kernel.Bar.expanded_zeroForm

#check GlobalResolutions.Kernel.Bar.word_zeroForm
#print axioms GlobalResolutions.Kernel.Bar.word_zeroForm

#check GlobalResolutions.Kernel.Bar.hasSum_zeroForm
#print axioms GlobalResolutions.Kernel.Bar.hasSum_zeroForm

#check GlobalResolutions.Kernel.Bar.series_zeroForm
#print axioms GlobalResolutions.Kernel.Bar.series_zeroForm

#check GlobalResolutions.Kernel.Bar.taylor_zeroForm
#print axioms GlobalResolutions.Kernel.Bar.taylor_zeroForm

#check GlobalResolutions.Kernel.Bar.taylor_zeroForm_face
#print axioms GlobalResolutions.Kernel.Bar.taylor_zeroForm_face

#check GlobalResolutions.Kernel.Bar.faceSeries_zeroForm_positive
#print axioms GlobalResolutions.Kernel.Bar.faceSeries_zeroForm_positive

#check GlobalResolutions.Kernel.Bar.faceSeries_zeroForm_higher
#print axioms GlobalResolutions.Kernel.Bar.faceSeries_zeroForm_higher

#check GlobalResolutions.Kernel.Bar.faceSeries_zeroForm_unary
#print axioms GlobalResolutions.Kernel.Bar.faceSeries_zeroForm_unary

#check GlobalResolutions.Kernel.Bar.constantForm
#print axioms GlobalResolutions.Kernel.Bar.constantForm

#check GlobalResolutions.Kernel.Bar.constantForm_zero
#print axioms GlobalResolutions.Kernel.Bar.constantForm_zero

#check GlobalResolutions.Kernel.Bar.constantForm_of_ne
#print axioms GlobalResolutions.Kernel.Bar.constantForm_of_ne

#check GlobalResolutions.Kernel.Bar.constantForm_zeroFormAt
#print axioms GlobalResolutions.Kernel.Bar.constantForm_zeroFormAt

#check GlobalResolutions.Kernel.Bar.Face.pull_constantForm
#print axioms GlobalResolutions.Kernel.Bar.Face.pull_constantForm

#check GlobalResolutions.Kernel.Bar.smoothForms_constantForm
#print axioms GlobalResolutions.Kernel.Bar.smoothForms_constantForm

#check GlobalResolutions.Kernel.Bar.differential_constantForm
#print axioms GlobalResolutions.Kernel.Bar.differential_constantForm

#check GlobalResolutions.Kernel.Bar.product_constantForm
#print axioms GlobalResolutions.Kernel.Bar.product_constantForm

#check GlobalResolutions.Kernel.Bar.constantForm_product
#print axioms GlobalResolutions.Kernel.Bar.constantForm_product

#check GlobalResolutions.Kernel.Bar.projectorVertex
#print axioms GlobalResolutions.Kernel.Bar.projectorVertex

#check GlobalResolutions.Kernel.Bar.projectorVertex_singleton
#print axioms GlobalResolutions.Kernel.Bar.projectorVertex_singleton

#check GlobalResolutions.Kernel.Bar.projectorVertex_normalized
#print axioms GlobalResolutions.Kernel.Bar.projectorVertex_normalized

#check GlobalResolutions.Kernel.Bar.projectorVertex_grade
#print axioms GlobalResolutions.Kernel.Bar.projectorVertex_grade

#check GlobalResolutions.Kernel.Bar.projectorVertex_mul
#print axioms GlobalResolutions.Kernel.Bar.projectorVertex_mul

#check GlobalResolutions.Kernel.Bar.mul_projectorVertex
#print axioms GlobalResolutions.Kernel.Bar.mul_projectorVertex

#check GlobalResolutions.Kernel.Bar.projectorVertex_idem
#print axioms GlobalResolutions.Kernel.Bar.projectorVertex_idem

#check GlobalResolutions.Kernel.Bar.projectorVertex_closed
#print axioms GlobalResolutions.Kernel.Bar.projectorVertex_closed

#check GlobalResolutions.Kernel.Bar.unaryConstant
#print axioms GlobalResolutions.Kernel.Bar.unaryConstant

#check GlobalResolutions.Kernel.Bar.smoothForms_unaryConstant
#print axioms GlobalResolutions.Kernel.Bar.smoothForms_unaryConstant

#check GlobalResolutions.Kernel.Bar.flatAt_unaryConstant
#print axioms GlobalResolutions.Kernel.Bar.flatAt_unaryConstant

#check GlobalResolutions.Kernel.Bar.FramedAt.unary_identity
#print axioms GlobalResolutions.Kernel.Bar.FramedAt.unary_identity

#check GlobalResolutions.Kernel.Bar.FramedAt.update_identity
#print axioms GlobalResolutions.Kernel.Bar.FramedAt.update_identity

#check GlobalResolutions.Kernel.Bar.FramedAt.homDifferential_identity
#print axioms GlobalResolutions.Kernel.Bar.FramedAt.homDifferential_identity

#check GlobalResolutions.Kernel.Bar.faceSeries_identity_of_slice
#print axioms GlobalResolutions.Kernel.Bar.faceSeries_identity_of_slice

#check GlobalResolutions.Kernel.Bar.faceSeries_identity
#print axioms GlobalResolutions.Kernel.Bar.faceSeries_identity

#check GlobalResolutions.Kernel.Bar.faceSeries_identity_singleton
#print axioms GlobalResolutions.Kernel.Bar.faceSeries_identity_singleton

#check GlobalResolutions.Kernel.Bar.faceSeries_update_identity
#print axioms GlobalResolutions.Kernel.Bar.faceSeries_update_identity

#check GlobalResolutions.Kernel.Bar.series_update_identity
#print axioms GlobalResolutions.Kernel.Bar.series_update_identity

#check GlobalResolutions.Kernel.Bar.FramedAt.taylor_unit_laws
#print axioms GlobalResolutions.Kernel.Bar.FramedAt.taylor_unit_laws

#check GlobalResolutions.Kernel.Bar.objectCochain_degenerate
#print axioms GlobalResolutions.Kernel.Bar.objectCochain_degenerate

#check GlobalResolutions.Kernel.Bar.objectCochain_strictUnit
#print axioms GlobalResolutions.Kernel.Bar.objectCochain_strictUnit

#check GlobalResolutions.Kernel.Bar.FramedAt.taylor_identity_closed
#print axioms GlobalResolutions.Kernel.Bar.FramedAt.taylor_identity_closed

#check GlobalResolutions.Kernel.Bar.integrable_topValue_zeroForm
#print axioms GlobalResolutions.Kernel.Bar.integrable_topValue_zeroForm

#check GlobalResolutions.Kernel.Bar.hasSum_expanded_zeroForm
#print axioms GlobalResolutions.Kernel.Bar.hasSum_expanded_zeroForm

#check GlobalResolutions.Kernel.Bar.Face.originalExpanded_zeroForm
#print axioms GlobalResolutions.Kernel.Bar.Face.originalExpanded_zeroForm

#check GlobalResolutions.Kernel.Bar.blockComplexMap_projector
#print axioms GlobalResolutions.Kernel.Bar.blockComplexMap_projector

#check GlobalResolutions.Kernel.Bar.FramedAt.identity_chainMap
#print axioms GlobalResolutions.Kernel.Bar.FramedAt.identity_chainMap

#check GlobalResolutions.Kernel.Bar.vertex_step
#print axioms GlobalResolutions.Kernel.Bar.vertex_step

#check GlobalResolutions.Kernel.Bar.ofWeights
#print axioms GlobalResolutions.Kernel.Bar.ofWeights

#check GlobalResolutions.Kernel.Bar.ofWeights_apply
#print axioms GlobalResolutions.Kernel.Bar.ofWeights_apply

#check GlobalResolutions.Kernel.Bar.weights
#print axioms GlobalResolutions.Kernel.Bar.weights

#check GlobalResolutions.Kernel.Bar.sum_weights
#print axioms GlobalResolutions.Kernel.Bar.sum_weights

#check GlobalResolutions.Kernel.Bar.weights_nonneg
#print axioms GlobalResolutions.Kernel.Bar.weights_nonneg

#check GlobalResolutions.Kernel.Bar.ofWeights_weights
#print axioms GlobalResolutions.Kernel.Bar.ofWeights_weights

#check GlobalResolutions.Kernel.Bar.ofWeights_mem_ordered
#print axioms GlobalResolutions.Kernel.Bar.ofWeights_mem_ordered

#check GlobalResolutions.Kernel.Bar.weights_ofWeights
#print axioms GlobalResolutions.Kernel.Bar.weights_ofWeights

#check GlobalResolutions.Kernel.Bar.orderedEquiv
#print axioms GlobalResolutions.Kernel.Bar.orderedEquiv

#check GlobalResolutions.Kernel.Bar.SimplexMap
#print axioms GlobalResolutions.Kernel.Bar.SimplexMap

#check GlobalResolutions.Kernel.Bar.SimplexMap.linear
#print axioms GlobalResolutions.Kernel.Bar.SimplexMap.linear

#check GlobalResolutions.Kernel.Bar.SimplexMap.linear_basis
#print axioms GlobalResolutions.Kernel.Bar.SimplexMap.linear_basis

#check GlobalResolutions.Kernel.Bar.SimplexMap.map
#print axioms GlobalResolutions.Kernel.Bar.SimplexMap.map

#check GlobalResolutions.Kernel.Bar.SimplexMap.hasFDerivAt
#print axioms GlobalResolutions.Kernel.Bar.SimplexMap.hasFDerivAt

#check GlobalResolutions.Kernel.Bar.SimplexMap.contDiff
#print axioms GlobalResolutions.Kernel.Bar.SimplexMap.contDiff

#check GlobalResolutions.Kernel.Bar.SimplexMap.map_vertex
#print axioms GlobalResolutions.Kernel.Bar.SimplexMap.map_vertex

#check GlobalResolutions.Kernel.Bar.SimplexMap.linear_vertex_sub
#print axioms GlobalResolutions.Kernel.Bar.SimplexMap.linear_vertex_sub

#check GlobalResolutions.Kernel.Bar.SimplexMap.ofWeights_baryLinear
#print axioms GlobalResolutions.Kernel.Bar.SimplexMap.ofWeights_baryLinear

#check GlobalResolutions.Kernel.Bar.SimplexMap.linear_tangent
#print axioms GlobalResolutions.Kernel.Bar.SimplexMap.linear_tangent

#check GlobalResolutions.Kernel.Bar.SimplexMap.orderedEquiv_bary
#print axioms GlobalResolutions.Kernel.Bar.SimplexMap.orderedEquiv_bary

#check GlobalResolutions.Kernel.Bar.SimplexMap.mapsTo_ordered
#print axioms GlobalResolutions.Kernel.Bar.SimplexMap.mapsTo_ordered

#check GlobalResolutions.Kernel.Bar.SimplexMap.comp
#print axioms GlobalResolutions.Kernel.Bar.SimplexMap.comp

#check GlobalResolutions.Kernel.Bar.SimplexMap.comp_apply
#print axioms GlobalResolutions.Kernel.Bar.SimplexMap.comp_apply

#check GlobalResolutions.Kernel.Bar.SimplexMap.linear_comp
#print axioms GlobalResolutions.Kernel.Bar.SimplexMap.linear_comp

#check GlobalResolutions.Kernel.Bar.SimplexMap.map_comp
#print axioms GlobalResolutions.Kernel.Bar.SimplexMap.map_comp

#check GlobalResolutions.Kernel.Bar.SimplexMap.linear_face
#print axioms GlobalResolutions.Kernel.Bar.SimplexMap.linear_face

#check GlobalResolutions.Kernel.Bar.SimplexMap.map_face
#print axioms GlobalResolutions.Kernel.Bar.SimplexMap.map_face

#check GlobalResolutions.Kernel.Bar.SimplexMap.linear_top
#print axioms GlobalResolutions.Kernel.Bar.SimplexMap.linear_top

#check GlobalResolutions.Kernel.Bar.SimplexMap.map_top
#print axioms GlobalResolutions.Kernel.Bar.SimplexMap.map_top

#check GlobalResolutions.Kernel.Bar.SimplexMap.linear_single
#print axioms GlobalResolutions.Kernel.Bar.SimplexMap.linear_single

#check GlobalResolutions.Kernel.Bar.SimplexMap.linear_zero_of_repeat
#print axioms GlobalResolutions.Kernel.Bar.SimplexMap.linear_zero_of_repeat

#check GlobalResolutions.Kernel.Bar.SimplexMap.exists_collapsed
#print axioms GlobalResolutions.Kernel.Bar.SimplexMap.exists_collapsed

#check GlobalResolutions.Kernel.Bar.SimplexMap.map_add_of_repeat
#print axioms GlobalResolutions.Kernel.Bar.SimplexMap.map_add_of_repeat

#check GlobalResolutions.Kernel.Bar.SimplexMap.linear_between
#print axioms GlobalResolutions.Kernel.Bar.SimplexMap.linear_between

#check GlobalResolutions.Kernel.Bar.SimplexMap.map_between
#print axioms GlobalResolutions.Kernel.Bar.SimplexMap.map_between

#check GlobalResolutions.Kernel.Bar.SimplexMap.collapse
#print axioms GlobalResolutions.Kernel.Bar.SimplexMap.collapse

#check GlobalResolutions.Kernel.Bar.SimplexMap.collapse_apply
#print axioms GlobalResolutions.Kernel.Bar.SimplexMap.collapse_apply

#check GlobalResolutions.Kernel.Bar.SimplexMap.map_collapse
#print axioms GlobalResolutions.Kernel.Bar.SimplexMap.map_collapse

#check GlobalResolutions.Kernel.Bar.SimplexMap.linear_collapse
#print axioms GlobalResolutions.Kernel.Bar.SimplexMap.linear_collapse

#check GlobalResolutions.Kernel.Bar.SimplexMap.collapse_kills
#print axioms GlobalResolutions.Kernel.Bar.SimplexMap.collapse_kills

#check GlobalResolutions.Kernel.Bar.form_above
#print axioms GlobalResolutions.Kernel.Bar.form_above

#check GlobalResolutions.Kernel.Bar.formComponent
#print axioms GlobalResolutions.Kernel.Bar.formComponent

#check GlobalResolutions.Kernel.Bar.formComponent_val
#print axioms GlobalResolutions.Kernel.Bar.formComponent_val

#check GlobalResolutions.Kernel.Bar.formComponent_eq
#print axioms GlobalResolutions.Kernel.Bar.formComponent_eq

#check GlobalResolutions.Kernel.Bar.SimplexMap.pullForm
#print axioms GlobalResolutions.Kernel.Bar.SimplexMap.pullForm

#check GlobalResolutions.Kernel.Bar.SimplexMap.pullForm_comp
#print axioms GlobalResolutions.Kernel.Bar.SimplexMap.pullForm_comp

#check GlobalResolutions.Kernel.Bar.SimplexMap.pullForm_face
#print axioms GlobalResolutions.Kernel.Bar.SimplexMap.pullForm_face

#check GlobalResolutions.Kernel.Bar.SimplexMap.pull
#print axioms GlobalResolutions.Kernel.Bar.SimplexMap.pull

#check GlobalResolutions.Kernel.Bar.SimplexMap.pull_apply
#print axioms GlobalResolutions.Kernel.Bar.SimplexMap.pull_apply

#check GlobalResolutions.Kernel.Bar.SimplexMap.formComponent_pull
#print axioms GlobalResolutions.Kernel.Bar.SimplexMap.formComponent_pull

#check GlobalResolutions.Kernel.Bar.SimplexMap.pull_comp
#print axioms GlobalResolutions.Kernel.Bar.SimplexMap.pull_comp

#check GlobalResolutions.Kernel.Bar.SimplexMap.pull_face
#print axioms GlobalResolutions.Kernel.Bar.SimplexMap.pull_face

#check GlobalResolutions.Kernel.Bar.SimplexMap.pull_top
#print axioms GlobalResolutions.Kernel.Bar.SimplexMap.pull_top

#check GlobalResolutions.Kernel.Bar.SimplexMap.pull_zero
#print axioms GlobalResolutions.Kernel.Bar.SimplexMap.pull_zero

#check GlobalResolutions.Kernel.Bar.SimplexMap.pull_vertex
#print axioms GlobalResolutions.Kernel.Bar.SimplexMap.pull_vertex

#check GlobalResolutions.Kernel.Bar.SimplexMap.exists_pull_section
#print axioms GlobalResolutions.Kernel.Bar.SimplexMap.exists_pull_section

#check GlobalResolutions.Kernel.Bar.SimplexMap.pull_injective
#print axioms GlobalResolutions.Kernel.Bar.SimplexMap.pull_injective

#check GlobalResolutions.Kernel.Bar.SmoothForms.formComponent
#print axioms GlobalResolutions.Kernel.Bar.SmoothForms.formComponent

#check GlobalResolutions.Kernel.Bar.SmoothForm.pullSimplex
#print axioms GlobalResolutions.Kernel.Bar.SmoothForm.pullSimplex

#check GlobalResolutions.Kernel.Bar.SmoothForms.pullSimplex
#print axioms GlobalResolutions.Kernel.Bar.SmoothForms.pullSimplex

#check GlobalResolutions.Kernel.Bar.SimplexMap.linear_eq_zero_iff
#print axioms GlobalResolutions.Kernel.Bar.SimplexMap.linear_eq_zero_iff

#check GlobalResolutions.Kernel.Bar.SimplexMap.map_eq_iff
#print axioms GlobalResolutions.Kernel.Bar.SimplexMap.map_eq_iff

#check GlobalResolutions.Kernel.Bar.SimplexMap.pullForm_zero_of_kernel
#print axioms GlobalResolutions.Kernel.Bar.SimplexMap.pullForm_zero_of_kernel

#check GlobalResolutions.Kernel.Bar.SimplexMap.pull_zero_of_kernel
#print axioms GlobalResolutions.Kernel.Bar.SimplexMap.pull_zero_of_kernel

#check GlobalResolutions.Kernel.Bar.SimplexMap.pull_degeneracy
#print axioms GlobalResolutions.Kernel.Bar.SimplexMap.pull_degeneracy

#check GlobalResolutions.Kernel.Bar.SimplexMap.pull_omit
#print axioms GlobalResolutions.Kernel.Bar.SimplexMap.pull_omit

#check GlobalResolutions.Kernel.Bar.SimplexMap.pull_add
#print axioms GlobalResolutions.Kernel.Bar.SimplexMap.pull_add

#check GlobalResolutions.Kernel.Bar.SimplexMap.pull_sub
#print axioms GlobalResolutions.Kernel.Bar.SimplexMap.pull_sub

#check GlobalResolutions.Kernel.Bar.SimplexMap.pull_smul
#print axioms GlobalResolutions.Kernel.Bar.SimplexMap.pull_smul

#check GlobalResolutions.Kernel.Bar.formComponent_product_eval
#print axioms GlobalResolutions.Kernel.Bar.formComponent_product_eval

#check GlobalResolutions.Kernel.Bar.SimplexMap.pull_product
#print axioms GlobalResolutions.Kernel.Bar.SimplexMap.pull_product

#check GlobalResolutions.Kernel.Bar.formComponent_differential_succ
#print axioms GlobalResolutions.Kernel.Bar.formComponent_differential_succ

#check GlobalResolutions.Kernel.Bar.SimplexMap.pull_exteriorDerivative
#print axioms GlobalResolutions.Kernel.Bar.SimplexMap.pull_exteriorDerivative

#check GlobalResolutions.Kernel.Bar.SimplexMap.pull_differential
#print axioms GlobalResolutions.Kernel.Bar.SimplexMap.pull_differential

#check GlobalResolutions.Kernel.Bar.SimplexMap.pull_curvature
#print axioms GlobalResolutions.Kernel.Bar.SimplexMap.pull_curvature

#check GlobalResolutions.Kernel.Bar.SimplexMap.pull_homDifferential
#print axioms GlobalResolutions.Kernel.Bar.SimplexMap.pull_homDifferential

#check GlobalResolutions.Kernel.Bar.FlatAt.pullSimplex
#print axioms GlobalResolutions.Kernel.Bar.FlatAt.pullSimplex

#check GlobalResolutions.Kernel.Bar.ZeroFormAt.pullSimplex
#print axioms GlobalResolutions.Kernel.Bar.ZeroFormAt.pullSimplex

#check GlobalResolutions.Kernel.Bar.SimplexMap.pull_constantForm
#print axioms GlobalResolutions.Kernel.Bar.SimplexMap.pull_constantForm

#check GlobalResolutions.Kernel.Bar.SimplexMap.pull_unaryConstant
#print axioms GlobalResolutions.Kernel.Bar.SimplexMap.pull_unaryConstant

#check GlobalResolutions.Kernel.Bar.HasShift.pullSimplex
#print axioms GlobalResolutions.Kernel.Bar.HasShift.pullSimplex

#check GlobalResolutions.Kernel.Bar.FramedAt.pullSimplex
#print axioms GlobalResolutions.Kernel.Bar.FramedAt.pullSimplex

#check GlobalResolutions.Kernel.Bar.SimplexMap.changeParameter_pull
#print axioms GlobalResolutions.Kernel.Bar.SimplexMap.changeParameter_pull

#check GlobalResolutions.Kernel.Bar.SimplexMap.family_pull
#print axioms GlobalResolutions.Kernel.Bar.SimplexMap.family_pull

#check GlobalResolutions.Kernel.Bar.flatAt_family_iff
#print axioms GlobalResolutions.Kernel.Bar.flatAt_family_iff

#check GlobalResolutions.Kernel.Bar.ChartSmooth.pullSimplex
#print axioms GlobalResolutions.Kernel.Bar.ChartSmooth.pullSimplex

#check GlobalResolutions.Kernel.Bar.FlatAt.pullSimplex_chart
#print axioms GlobalResolutions.Kernel.Bar.FlatAt.pullSimplex_chart

#check GlobalResolutions.Kernel.Igusa.heights_bounds
#print axioms GlobalResolutions.Kernel.Igusa.heights_bounds

#check GlobalResolutions.Kernel.Igusa.ramp_gap
#print axioms GlobalResolutions.Kernel.Igusa.ramp_gap

#check GlobalResolutions.Kernel.Igusa.tailMax_eq_of_dominated
#print axioms GlobalResolutions.Kernel.Igusa.tailMax_eq_of_dominated

#check GlobalResolutions.Kernel.Igusa.coordinate_add_height
#print axioms GlobalResolutions.Kernel.Igusa.coordinate_add_height

#check GlobalResolutions.Kernel.Igusa.coordinate_add_height_of_ne
#print axioms GlobalResolutions.Kernel.Igusa.coordinate_add_height_of_ne

#check GlobalResolutions.Kernel.Igusa.coordinate_lower_height
#print axioms GlobalResolutions.Kernel.Igusa.coordinate_lower_height

#check GlobalResolutions.Kernel.Igusa.theta_lower_height
#print axioms GlobalResolutions.Kernel.Igusa.theta_lower_height

#check GlobalResolutions.Kernel.Igusa.theta_lower_first
#print axioms GlobalResolutions.Kernel.Igusa.theta_lower_first

#check GlobalResolutions.Kernel.Igusa.free_of_lt_predecessor
#print axioms GlobalResolutions.Kernel.Igusa.free_of_lt_predecessor

#check GlobalResolutions.Kernel.Igusa.theta_lower_deleted
#print axioms GlobalResolutions.Kernel.Igusa.theta_lower_deleted

#check GlobalResolutions.Kernel.Igusa.theta_lower_predecessor
#print axioms GlobalResolutions.Kernel.Igusa.theta_lower_predecessor

#check GlobalResolutions.Kernel.Igusa.coordinate_saturated
#print axioms GlobalResolutions.Kernel.Igusa.coordinate_saturated

#check GlobalResolutions.Kernel.Igusa.coordinate_exhausted
#print axioms GlobalResolutions.Kernel.Igusa.coordinate_exhausted

#check GlobalResolutions.Kernel.Igusa.theta_time_eq_of_hidden
#print axioms GlobalResolutions.Kernel.Igusa.theta_time_eq_of_hidden

#check GlobalResolutions.Kernel.Igusa.theta_lower_time
#print axioms GlobalResolutions.Kernel.Igusa.theta_lower_time

#check GlobalResolutions.Kernel.slotPath_add_height
#print axioms GlobalResolutions.Kernel.slotPath_add_height

#check GlobalResolutions.Kernel.slotPath_add_time
#print axioms GlobalResolutions.Kernel.slotPath_add_time

#check GlobalResolutions.Kernel.slotPath_add_time_of_ne
#print axioms GlobalResolutions.Kernel.slotPath_add_time_of_ne

#check GlobalResolutions.Kernel.exists_slot_descent
#print axioms GlobalResolutions.Kernel.exists_slot_descent

#check GlobalResolutions.Kernel.exists_joint_descent
#print axioms GlobalResolutions.Kernel.exists_joint_descent

#check GlobalResolutions.Kernel.Igusa.fderiv_eq_zero_of_eventually_const_left
#print axioms GlobalResolutions.Kernel.Igusa.fderiv_eq_zero_of_eventually_const_left

#check GlobalResolutions.Kernel.TimeShuffle.direction_ne_zero
#print axioms GlobalResolutions.Kernel.TimeShuffle.direction_ne_zero

#check GlobalResolutions.Kernel.exists_slot_direction_supported
#print axioms GlobalResolutions.Kernel.exists_slot_direction_supported

#check GlobalResolutions.Kernel.ae_slot_direction_supported
#print axioms GlobalResolutions.Kernel.ae_slot_direction_supported

#check GlobalResolutions.Kernel.Bar.SimplexMap.exists_slot_descent_map
#print axioms GlobalResolutions.Kernel.Bar.SimplexMap.exists_slot_descent_map

#check GlobalResolutions.Kernel.Bar.SimplexMap.ae_all_slot_kernel
#print axioms GlobalResolutions.Kernel.Bar.SimplexMap.ae_all_slot_kernel

#check GlobalResolutions.Kernel.Bar.SimplexMap.ae_slot_kernel
#print axioms GlobalResolutions.Kernel.Bar.SimplexMap.ae_slot_kernel

#check GlobalResolutions.Kernel.Bar.SimplexMap.ae_slot_composite_kernel
#print axioms GlobalResolutions.Kernel.Bar.SimplexMap.ae_slot_composite_kernel

#check GlobalResolutions.Kernel.Bar.SimplexMap.blockProduct_pull_ae_zero
#print axioms GlobalResolutions.Kernel.Bar.SimplexMap.blockProduct_pull_ae_zero

#check GlobalResolutions.Kernel.Bar.SimplexMap.topValue_pullForm_ae_zero
#print axioms GlobalResolutions.Kernel.Bar.SimplexMap.topValue_pullForm_ae_zero

#check GlobalResolutions.Kernel.Bar.SimplexMap.integrable_topValue_pullForm
#print axioms GlobalResolutions.Kernel.Bar.SimplexMap.integrable_topValue_pullForm

#check GlobalResolutions.Kernel.Bar.SimplexMap.integral_topValue_pullForm
#print axioms GlobalResolutions.Kernel.Bar.SimplexMap.integral_topValue_pullForm

#check GlobalResolutions.Kernel.Bar.SimplexMap.topValue_pull_ae_zero
#print axioms GlobalResolutions.Kernel.Bar.SimplexMap.topValue_pull_ae_zero

#check GlobalResolutions.Kernel.Bar.SimplexMap.integrable_topValue_pull
#print axioms GlobalResolutions.Kernel.Bar.SimplexMap.integrable_topValue_pull

#check GlobalResolutions.Kernel.Bar.SimplexMap.rawTerm_pull_zero
#print axioms GlobalResolutions.Kernel.Bar.SimplexMap.rawTerm_pull_zero

#check GlobalResolutions.Kernel.Bar.SimplexMap.fullWord_pull_zero
#print axioms GlobalResolutions.Kernel.Bar.SimplexMap.fullWord_pull_zero

#check GlobalResolutions.Kernel.Bar.SimplexMap.expanded_pull_zero
#print axioms GlobalResolutions.Kernel.Bar.SimplexMap.expanded_pull_zero

#check GlobalResolutions.Kernel.Bar.SimplexMap.hasSum_expanded_pull_zero
#print axioms GlobalResolutions.Kernel.Bar.SimplexMap.hasSum_expanded_pull_zero

#check GlobalResolutions.Kernel.Bar.SimplexMap.word_pull_zero
#print axioms GlobalResolutions.Kernel.Bar.SimplexMap.word_pull_zero

#check GlobalResolutions.Kernel.Bar.SimplexMap.hasSum_word_pull_zero
#print axioms GlobalResolutions.Kernel.Bar.SimplexMap.hasSum_word_pull_zero

#check GlobalResolutions.Kernel.Bar.SimplexMap.series_pull_zero
#print axioms GlobalResolutions.Kernel.Bar.SimplexMap.series_pull_zero

#check GlobalResolutions.Kernel.Bar.SimplexMap.taylor_pull_zero
#print axioms GlobalResolutions.Kernel.Bar.SimplexMap.taylor_pull_zero

#check GlobalResolutions.Kernel.Bar.SimplexMap.hasSum_objectTerm_pull
#print axioms GlobalResolutions.Kernel.Bar.SimplexMap.hasSum_objectTerm_pull

#check GlobalResolutions.Kernel.Bar.SimplexMap.objectValue_pull
#print axioms GlobalResolutions.Kernel.Bar.SimplexMap.objectValue_pull

#check GlobalResolutions.Kernel.Bar.SimplexMap.normalized_zero
#print axioms GlobalResolutions.Kernel.Bar.SimplexMap.normalized_zero

#check GlobalResolutions.Kernel.Bar.SimplexMap.faceSeries_val
#print axioms GlobalResolutions.Kernel.Bar.SimplexMap.faceSeries_val

#check GlobalResolutions.Kernel.Bar.SimplexMap.faceSeries_eq_taylor
#print axioms GlobalResolutions.Kernel.Bar.SimplexMap.faceSeries_eq_taylor

#check GlobalResolutions.Kernel.Bar.SimplexMap.faceSeries_eq
#print axioms GlobalResolutions.Kernel.Bar.SimplexMap.faceSeries_eq

#check GlobalResolutions.Kernel.Bar.SimplexMap.series_normalized
#print axioms GlobalResolutions.Kernel.Bar.SimplexMap.series_normalized

#check GlobalResolutions.Kernel.Bar.SimplexMap.hasSum_faceSeries
#print axioms GlobalResolutions.Kernel.Bar.SimplexMap.hasSum_faceSeries

#check GlobalResolutions.Kernel.Bar.SimplexMap.hasSum_expanded_faceSeries
#print axioms GlobalResolutions.Kernel.Bar.SimplexMap.hasSum_expanded_faceSeries

#check GlobalResolutions.Kernel.Bar.SimplexMap.faceSeries_comp
#print axioms GlobalResolutions.Kernel.Bar.SimplexMap.faceSeries_comp

#check GlobalResolutions.Kernel.Bar.SimplexMap.pullback_faceSeries
#print axioms GlobalResolutions.Kernel.Bar.SimplexMap.pullback_faceSeries

#check GlobalResolutions.Kernel.Bar.SimplexMap.objectCochain_val
#print axioms GlobalResolutions.Kernel.Bar.SimplexMap.objectCochain_val

#check GlobalResolutions.Kernel.Bar.SimplexMap.objectCochain_val_degenerate
#print axioms GlobalResolutions.Kernel.Bar.SimplexMap.objectCochain_val_degenerate

#check GlobalResolutions.Kernel.Bar.SimplexMap.objectCochain_comp
#print axioms GlobalResolutions.Kernel.Bar.SimplexMap.objectCochain_comp

#check GlobalResolutions.Kernel.Bar.SimplexMap.objectCochain_eq_objectValue
#print axioms GlobalResolutions.Kernel.Bar.SimplexMap.objectCochain_eq_objectValue

#check GlobalResolutions.Kernel.Bar.rawTerm_congr_on
#print axioms GlobalResolutions.Kernel.Bar.rawTerm_congr_on

#check GlobalResolutions.Kernel.Bar.expanded_congr_on
#print axioms GlobalResolutions.Kernel.Bar.expanded_congr_on

#check GlobalResolutions.Kernel.Bar.SimplexMap.pull_replace_on
#print axioms GlobalResolutions.Kernel.Bar.SimplexMap.pull_replace_on

#check GlobalResolutions.Kernel.Bar.SimplexMap.series_pull_replace
#print axioms GlobalResolutions.Kernel.Bar.SimplexMap.series_pull_replace

#check GlobalResolutions.Kernel.Bar.SimplexMap.expanded_replace_zero
#print axioms GlobalResolutions.Kernel.Bar.SimplexMap.expanded_replace_zero

#check GlobalResolutions.Kernel.Bar.SimplexMap.compositionCochain_val
#print axioms GlobalResolutions.Kernel.Bar.SimplexMap.compositionCochain_val

#check GlobalResolutions.Kernel.Bar.SimplexMap.compositionTerms_pull_zero
#print axioms GlobalResolutions.Kernel.Bar.SimplexMap.compositionTerms_pull_zero

#check GlobalResolutions.Kernel.Bar.SimplexMap.series_pull_zero_of_repeat
#print axioms GlobalResolutions.Kernel.Bar.SimplexMap.series_pull_zero_of_repeat

#check GlobalResolutions.Kernel.Bar.SimplexMap.homCochain_val
#print axioms GlobalResolutions.Kernel.Bar.SimplexMap.homCochain_val

#check GlobalResolutions.Kernel.Bar.SimplexMap.homTerms_pull_zero
#print axioms GlobalResolutions.Kernel.Bar.SimplexMap.homTerms_pull_zero

#check GlobalResolutions.Kernel.Bar.SimplexMap.curvatureTerms_pull_zero
#print axioms GlobalResolutions.Kernel.Bar.SimplexMap.curvatureTerms_pull_zero

#check GlobalResolutions.Kernel.Bar.SimplexMap.total_pull_zero
#print axioms GlobalResolutions.Kernel.Bar.SimplexMap.total_pull_zero

#check GlobalResolutions.Kernel.Bar.SimplexMap.inputSum_pull_zero
#print axioms GlobalResolutions.Kernel.Bar.SimplexMap.inputSum_pull_zero

#check GlobalResolutions.Kernel.Bar.SimplexMap.map_top_simplex
#print axioms GlobalResolutions.Kernel.Bar.SimplexMap.map_top_simplex

#check GlobalResolutions.Kernel.Bar.SimplexMap.faceSeries_map
#print axioms GlobalResolutions.Kernel.Bar.SimplexMap.faceSeries_map

#check GlobalResolutions.Kernel.Bar.SimplexMap.full_faceSeries_val
#print axioms GlobalResolutions.Kernel.Bar.SimplexMap.full_faceSeries_val

#check GlobalResolutions.Kernel.Bar.SimplexMap.taylorProduct_val
#print axioms GlobalResolutions.Kernel.Bar.SimplexMap.taylorProduct_val

#check GlobalResolutions.Kernel.Bar.SimplexMap.targetCochain_val
#print axioms GlobalResolutions.Kernel.Bar.SimplexMap.targetCochain_val

#check GlobalResolutions.Kernel.Bar.SimplexMap.outputSum_pull_zero
#print axioms GlobalResolutions.Kernel.Bar.SimplexMap.outputSum_pull_zero

#check GlobalResolutions.Kernel.Bar.isolate
#print axioms GlobalResolutions.Kernel.Bar.isolate

#check GlobalResolutions.Kernel.Bar.SmoothForms.isolate
#print axioms GlobalResolutions.Kernel.Bar.SmoothForms.isolate

#check GlobalResolutions.Kernel.Bar.SimplexMap.pull_isolate
#print axioms GlobalResolutions.Kernel.Bar.SimplexMap.pull_isolate

#check GlobalResolutions.Kernel.Bar.differentialPiece_eq_isolate
#print axioms GlobalResolutions.Kernel.Bar.differentialPiece_eq_isolate

#check GlobalResolutions.Kernel.Bar.productPiece_eq_isolate
#print axioms GlobalResolutions.Kernel.Bar.productPiece_eq_isolate

#check GlobalResolutions.Kernel.Bar.SimplexMap.component_pull_zero
#print axioms GlobalResolutions.Kernel.Bar.SimplexMap.component_pull_zero

#check GlobalResolutions.Kernel.Bar.SimplexMap.original_pull_zero
#print axioms GlobalResolutions.Kernel.Bar.SimplexMap.original_pull_zero

#check GlobalResolutions.Kernel.Bar.SimplexMap.originalGroup_pull_zero
#print axioms GlobalResolutions.Kernel.Bar.SimplexMap.originalGroup_pull_zero

#check GlobalResolutions.Kernel.Bar.SimplexMap.inputWord_pull_zero
#print axioms GlobalResolutions.Kernel.Bar.SimplexMap.inputWord_pull_zero

#check GlobalResolutions.Kernel.Bar.SimplexMap.hasSum_inputWord_pull_zero
#print axioms GlobalResolutions.Kernel.Bar.SimplexMap.hasSum_inputWord_pull_zero

#check GlobalResolutions.Kernel.Bar.SimplexMap.split_zero
#print axioms GlobalResolutions.Kernel.Bar.SimplexMap.split_zero

#check GlobalResolutions.Kernel.Bar.SimplexMap.degreeCochain
#print axioms GlobalResolutions.Kernel.Bar.SimplexMap.degreeCochain

#check GlobalResolutions.Kernel.Bar.SimplexMap.degreeCochain_normalized
#print axioms GlobalResolutions.Kernel.Bar.SimplexMap.degreeCochain_normalized

#check GlobalResolutions.Kernel.Bar.SimplexMap.degreeCochain_comp_face
#print axioms GlobalResolutions.Kernel.Bar.SimplexMap.degreeCochain_comp_face

#check GlobalResolutions.Kernel.Bar.SimplexMap.full_degreeCochain_val
#print axioms GlobalResolutions.Kernel.Bar.SimplexMap.full_degreeCochain_val

#check GlobalResolutions.Kernel.Bar.SimplexMap.fullFaceOriginal_pull_zero
#print axioms GlobalResolutions.Kernel.Bar.SimplexMap.fullFaceOriginal_pull_zero

#check GlobalResolutions.Kernel.Bar.SimplexMap.originalCutTerm_pull_zero
#print axioms GlobalResolutions.Kernel.Bar.SimplexMap.originalCutTerm_pull_zero

#check GlobalResolutions.Kernel.Bar.SimplexMap.originalCutAtSplit_pull_zero
#print axioms GlobalResolutions.Kernel.Bar.SimplexMap.originalCutAtSplit_pull_zero

#check GlobalResolutions.Kernel.Bar.SimplexMap.cutOriginalGroup_pull_zero
#print axioms GlobalResolutions.Kernel.Bar.SimplexMap.cutOriginalGroup_pull_zero

#check GlobalResolutions.Kernel.Bar.SimplexMap.outputWord_pull_zero
#print axioms GlobalResolutions.Kernel.Bar.SimplexMap.outputWord_pull_zero

#check GlobalResolutions.Kernel.Bar.SimplexMap.hasSum_outputWord_pull_zero
#print axioms GlobalResolutions.Kernel.Bar.SimplexMap.hasSum_outputWord_pull_zero

#check GlobalResolutions.Kernel.Bar.SimplexMap.word_identity_of_repeat
#print axioms GlobalResolutions.Kernel.Bar.SimplexMap.word_identity_of_repeat

#check GlobalResolutions.Kernel.Bar.FaceWordIdentities.onSimplex
#print axioms GlobalResolutions.Kernel.Bar.FaceWordIdentities.onSimplex

#check GlobalResolutions.Kernel.Bar.FaceWordIdentities.pullSimplex
#print axioms GlobalResolutions.Kernel.Bar.FaceWordIdentities.pullSimplex

#check GlobalResolutions.Kernel.Bar.FaceWordIdentities.equation
#print axioms GlobalResolutions.Kernel.Bar.FaceWordIdentities.equation

#check GlobalResolutions.Kernel.OrderedSlice.measure_forget_time_le
#print axioms GlobalResolutions.Kernel.OrderedSlice.measure_forget_time_le

#check GlobalResolutions.Kernel.OrderedSlice.quasiMeasurePreserving_forget_time
#print axioms GlobalResolutions.Kernel.OrderedSlice.quasiMeasurePreserving_forget_time

#check GlobalResolutions.Kernel.OrderedSlice.integrable_forget_time
#print axioms GlobalResolutions.Kernel.OrderedSlice.integrable_forget_time

#check GlobalResolutions.Kernel.OrderedSlice.integrable_of_bound_forget_time
#print axioms GlobalResolutions.Kernel.OrderedSlice.integrable_of_bound_forget_time

#check GlobalResolutions.Kernel.OrderedSlice.integrable_slices_cube
#print axioms GlobalResolutions.Kernel.OrderedSlice.integrable_slices_cube

#check GlobalResolutions.Kernel.OrderedSlice.integral_slices_cube
#print axioms GlobalResolutions.Kernel.OrderedSlice.integral_slices_cube

#check GlobalResolutions.Kernel.Igusa.hasDerivWithinAt_right
#print axioms GlobalResolutions.Kernel.Igusa.hasDerivWithinAt_right

#check GlobalResolutions.Kernel.Bar.IgusaTime.value
#print axioms GlobalResolutions.Kernel.Bar.IgusaTime.value

#check GlobalResolutions.Kernel.Bar.IgusaTime.value_start
#print axioms GlobalResolutions.Kernel.Bar.IgusaTime.value_start

#check GlobalResolutions.Kernel.Bar.IgusaTime.value_end
#print axioms GlobalResolutions.Kernel.Bar.IgusaTime.value_end

#check GlobalResolutions.Kernel.Bar.IgusaTime.lipschitzWith_path
#print axioms GlobalResolutions.Kernel.Bar.IgusaTime.lipschitzWith_path

#check GlobalResolutions.Kernel.Bar.IgusaTime.lipschitzOnWith_value_uniform
#print axioms GlobalResolutions.Kernel.Bar.IgusaTime.lipschitzOnWith_value_uniform

#check GlobalResolutions.Kernel.Bar.IgusaTime.lipschitzOnWith_value
#print axioms GlobalResolutions.Kernel.Bar.IgusaTime.lipschitzOnWith_value

#check GlobalResolutions.Kernel.Bar.IgusaTime.hasDerivAt_value_of_path
#print axioms GlobalResolutions.Kernel.Bar.IgusaTime.hasDerivAt_value_of_path

#check GlobalResolutions.Kernel.Bar.IgusaTime.hasDerivAt_value
#print axioms GlobalResolutions.Kernel.Bar.IgusaTime.hasDerivAt_value

#check GlobalResolutions.Kernel.Bar.IgusaTime.ae_deriv_path
#print axioms GlobalResolutions.Kernel.Bar.IgusaTime.ae_deriv_path

#check GlobalResolutions.Kernel.Bar.IgusaTime.differentiableWithinAt_value_right
#print axioms GlobalResolutions.Kernel.Bar.IgusaTime.differentiableWithinAt_value_right

#check GlobalResolutions.Kernel.Bar.IgusaTime.integral_value_of_deriv
#print axioms GlobalResolutions.Kernel.Bar.IgusaTime.integral_value_of_deriv

#check GlobalResolutions.Kernel.Bar.IgusaTime.integral_path
#print axioms GlobalResolutions.Kernel.Bar.IgusaTime.integral_path

#check GlobalResolutions.Kernel.Bar.IgusaTime.ae_differentiable_fibers
#print axioms GlobalResolutions.Kernel.Bar.IgusaTime.ae_differentiable_fibers

#check GlobalResolutions.Kernel.Bar.IgusaTime.rate
#print axioms GlobalResolutions.Kernel.Bar.IgusaTime.rate

#check GlobalResolutions.Kernel.Bar.IgusaTime.integral_rate
#print axioms GlobalResolutions.Kernel.Bar.IgusaTime.integral_rate

#check GlobalResolutions.Kernel.Bar.IgusaTime.ae_integral_rate
#print axioms GlobalResolutions.Kernel.Bar.IgusaTime.ae_integral_rate

#check GlobalResolutions.Kernel.Bar.SmoothForm.contDiffOn_jet
#print axioms GlobalResolutions.Kernel.Bar.SmoothForm.contDiffOn_jet

#check GlobalResolutions.Kernel.Bar.bounds_of_compact_samples
#print axioms GlobalResolutions.Kernel.Bar.bounds_of_compact_samples

#check GlobalResolutions.Kernel.Bar.IgusaTime.weightedRate
#print axioms GlobalResolutions.Kernel.Bar.IgusaTime.weightedRate

#check GlobalResolutions.Kernel.Bar.IgusaTime.trace
#print axioms GlobalResolutions.Kernel.Bar.IgusaTime.trace

#check GlobalResolutions.Kernel.Bar.IgusaTime.integrable_weightedRate
#print axioms GlobalResolutions.Kernel.Bar.IgusaTime.integrable_weightedRate

#check GlobalResolutions.Kernel.Bar.IgusaTime.integrable_trace
#print axioms GlobalResolutions.Kernel.Bar.IgusaTime.integrable_trace

#check GlobalResolutions.Kernel.Bar.IgusaTime.integral_weightedRate
#print axioms GlobalResolutions.Kernel.Bar.IgusaTime.integral_weightedRate

#check GlobalResolutions.Kernel.TimeShuffle.Raw.TakesOwnTime
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.TakesOwnTime

#check GlobalResolutions.Kernel.TimeShuffle.Raw.not_takesOwnTime_iff
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.not_takesOwnTime_iff

#check GlobalResolutions.Kernel.TimeShuffle.Raw.TakesOwnTime.eq_inl
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.TakesOwnTime.eq_inl

#check GlobalResolutions.Kernel.TimeShuffle.Raw.blockProduct_foreign_ae
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.blockProduct_foreign_ae

#check GlobalResolutions.Kernel.TimeShuffle.Raw.sampledBlock
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.sampledBlock

#check GlobalResolutions.Kernel.TimeShuffle.Raw.block_eq_sampled_ae
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.block_eq_sampled_ae

#check GlobalResolutions.Kernel.TimeShuffle.Raw.sampledBlock_marked
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.sampledBlock_marked

#check GlobalResolutions.Kernel.TimeShuffle.Raw.remainingBlocks
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.remainingBlocks

#check GlobalResolutions.Kernel.TimeShuffle.Raw.beforeMark
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.beforeMark

#check GlobalResolutions.Kernel.TimeShuffle.Raw.afterMark
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.afterMark

#check GlobalResolutions.Kernel.TimeShuffle.Raw.blockProduct_split_ae
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.blockProduct_split_ae

#check GlobalResolutions.Kernel.TimeShuffle.Raw.blockProduct_marked_ae
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.blockProduct_marked_ae

#check GlobalResolutions.Kernel.TimeShuffle.Raw.marked_bounds
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.marked_bounds

#check GlobalResolutions.Kernel.TimeShuffle.Raw.markedTrace
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.markedTrace

#check GlobalResolutions.Kernel.TimeShuffle.Raw.integrable_sides
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.integrable_sides

#check GlobalResolutions.Kernel.TimeShuffle.Raw.integrable_markedTrace
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.integrable_markedTrace

#check GlobalResolutions.Kernel.TimeShuffle.Raw.integrable_blockProduct_marked
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.integrable_blockProduct_marked

#check GlobalResolutions.Kernel.TimeShuffle.Raw.integral_blockProduct_marked
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.integral_blockProduct_marked

#check GlobalResolutions.Kernel.TimeShuffle.Raw.signedTrace
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.signedTrace

#check GlobalResolutions.Kernel.TimeShuffle.Raw.integrable_signedTrace
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.integrable_signedTrace

#check GlobalResolutions.Kernel.TimeShuffle.Raw.integrable_topValue_marked
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.integrable_topValue_marked

#check GlobalResolutions.Kernel.TimeShuffle.Raw.integral_topValue_marked
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.integral_topValue_marked

#check GlobalResolutions.Kernel.Twist.rawTerm_differentialPiece
#print axioms GlobalResolutions.Kernel.Twist.rawTerm_differentialPiece

#check GlobalResolutions.Kernel.Twist.timeBoundary
#print axioms GlobalResolutions.Kernel.Twist.timeBoundary

#check GlobalResolutions.Kernel.Twist.rawTerm_eq_timeBoundary
#print axioms GlobalResolutions.Kernel.Twist.rawTerm_eq_timeBoundary

#check GlobalResolutions.Kernel.Bar.Operation.unaryBoundary
#print axioms GlobalResolutions.Kernel.Bar.Operation.unaryBoundary

#check GlobalResolutions.Kernel.Bar.Operation.original_unary_boundary
#print axioms GlobalResolutions.Kernel.Bar.Operation.original_unary_boundary

#check GlobalResolutions.Kernel.Bar.Operation.original_zero_of_outside
#print axioms GlobalResolutions.Kernel.Bar.Operation.original_zero_of_outside

#check GlobalResolutions.Kernel.Bar.Operation.originalGroup_unary_boundary
#print axioms GlobalResolutions.Kernel.Bar.Operation.originalGroup_unary_boundary

#check GlobalResolutions.Kernel.Bar.FunctionWord.Letter
#print axioms GlobalResolutions.Kernel.Bar.FunctionWord.Letter

#check GlobalResolutions.Kernel.Bar.FunctionWord.letters
#print axioms GlobalResolutions.Kernel.Bar.FunctionWord.letters

#check GlobalResolutions.Kernel.TimeShuffle.Raw.liftAxis
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.liftAxis

#check GlobalResolutions.Kernel.TimeShuffle.Raw.liftAxis_lt_iff
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.liftAxis_lt_iff

#check GlobalResolutions.Kernel.TimeShuffle.Raw.markedAxisEquiv
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.markedAxisEquiv

#check GlobalResolutions.Kernel.TimeShuffle.Raw.markedArgumentEquiv
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.markedArgumentEquiv

#check GlobalResolutions.Kernel.TimeShuffle.Raw.sum_markedArgument
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.sum_markedArgument

#check GlobalResolutions.Kernel.TimeShuffle.Raw.markedEquiv
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.markedEquiv

#check GlobalResolutions.Kernel.TimeShuffle.Raw.markedEquiv_apply
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.markedEquiv_apply

#check GlobalResolutions.Kernel.TimeShuffle.Raw.marked_increasing
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.marked_increasing

#check GlobalResolutions.Kernel.Bar.FunctionWord.on_ofFn
#print axioms GlobalResolutions.Kernel.Bar.FunctionWord.on_ofFn

#check GlobalResolutions.Kernel.Bar.FunctionWord.rawFin
#print axioms GlobalResolutions.Kernel.Bar.FunctionWord.rawFin

#check GlobalResolutions.Kernel.Bar.FunctionWord.raw
#print axioms GlobalResolutions.Kernel.Bar.FunctionWord.raw

#check GlobalResolutions.Kernel.Bar.FunctionWord.raw_ofFn
#print axioms GlobalResolutions.Kernel.Bar.FunctionWord.raw_ofFn

#check GlobalResolutions.Kernel.Bar.FunctionWord.weight_factor
#print axioms GlobalResolutions.Kernel.Bar.FunctionWord.weight_factor

#check GlobalResolutions.Kernel.Bar.FunctionWord.top_factor
#print axioms GlobalResolutions.Kernel.Bar.FunctionWord.top_factor

#check GlobalResolutions.Kernel.Bar.FunctionWord.top_zero_integrable
#print axioms GlobalResolutions.Kernel.Bar.FunctionWord.top_zero_integrable

#check GlobalResolutions.Kernel.Bar.FunctionWord.neighbor
#print axioms GlobalResolutions.Kernel.Bar.FunctionWord.neighbor

#check GlobalResolutions.Kernel.Bar.FunctionWord.neighbor_upper
#print axioms GlobalResolutions.Kernel.Bar.FunctionWord.neighbor_upper

#check GlobalResolutions.Kernel.Bar.FunctionWord.neighbor_lower
#print axioms GlobalResolutions.Kernel.Bar.FunctionWord.neighbor_lower

#check GlobalResolutions.Kernel.Bar.FunctionWord.interpose
#print axioms GlobalResolutions.Kernel.Bar.FunctionWord.interpose

#check GlobalResolutions.Kernel.Bar.FunctionWord.shortTrace
#print axioms GlobalResolutions.Kernel.Bar.FunctionWord.shortTrace

#check GlobalResolutions.Kernel.Bar.FunctionWord.traceFin
#print axioms GlobalResolutions.Kernel.Bar.FunctionWord.traceFin

#check GlobalResolutions.Kernel.Bar.FunctionWord.wall
#print axioms GlobalResolutions.Kernel.Bar.FunctionWord.wall

#check GlobalResolutions.Kernel.Bar.FunctionWord.wall_ofFn
#print axioms GlobalResolutions.Kernel.Bar.FunctionWord.wall_ofFn

#check GlobalResolutions.Kernel.Bar.FunctionWord.regular
#print axioms GlobalResolutions.Kernel.Bar.FunctionWord.regular

#check GlobalResolutions.Kernel.Bar.FunctionWord.wall_first
#print axioms GlobalResolutions.Kernel.Bar.FunctionWord.wall_first

#check GlobalResolutions.Kernel.Bar.FunctionWord.wall_last
#print axioms GlobalResolutions.Kernel.Bar.FunctionWord.wall_last

#check GlobalResolutions.Kernel.Bar.FunctionWord.ord
#print axioms GlobalResolutions.Kernel.Bar.FunctionWord.ord

#check GlobalResolutions.Kernel.Bar.FunctionWord.cost
#print axioms GlobalResolutions.Kernel.Bar.FunctionWord.cost

#check GlobalResolutions.Kernel.Bar.FunctionWord.ord_ofFn
#print axioms GlobalResolutions.Kernel.Bar.FunctionWord.ord_ofFn

#check GlobalResolutions.Kernel.Bar.FunctionWord.ord_take_ofFn
#print axioms GlobalResolutions.Kernel.Bar.FunctionWord.ord_take_ofFn

#check GlobalResolutions.Kernel.Bar.FunctionWord.cost_ofFn
#print axioms GlobalResolutions.Kernel.Bar.FunctionWord.cost_ofFn

#check GlobalResolutions.Kernel.Bar.FunctionWord.raisedCost
#print axioms GlobalResolutions.Kernel.Bar.FunctionWord.raisedCost

#check GlobalResolutions.Kernel.Bar.FunctionWord.raisedCost_merge_left
#print axioms GlobalResolutions.Kernel.Bar.FunctionWord.raisedCost_merge_left

#check GlobalResolutions.Kernel.Bar.FunctionWord.raisedCost_merge_right
#print axioms GlobalResolutions.Kernel.Bar.FunctionWord.raisedCost_merge_right

#check GlobalResolutions.Kernel.Bar.FunctionWord.raisedCost_nil_right
#print axioms GlobalResolutions.Kernel.Bar.FunctionWord.raisedCost_nil_right

#check GlobalResolutions.Kernel.Bar.FunctionWord.raisedCost_nil_left
#print axioms GlobalResolutions.Kernel.Bar.FunctionWord.raisedCost_nil_left

#check GlobalResolutions.Kernel.Bar.FunctionWord.derived
#print axioms GlobalResolutions.Kernel.Bar.FunctionWord.derived

#check GlobalResolutions.Kernel.Bar.FunctionWord.mergeLeft
#print axioms GlobalResolutions.Kernel.Bar.FunctionWord.mergeLeft

#check GlobalResolutions.Kernel.Bar.FunctionWord.mergeRight
#print axioms GlobalResolutions.Kernel.Bar.FunctionWord.mergeRight

#check GlobalResolutions.Kernel.Bar.FunctionWord.preceding
#print axioms GlobalResolutions.Kernel.Bar.FunctionWord.preceding

#check GlobalResolutions.Kernel.Bar.FunctionWord.following
#print axioms GlobalResolutions.Kernel.Bar.FunctionWord.following

#check GlobalResolutions.Kernel.TimeShuffle.Raw.marked_weight
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.marked_weight

#check GlobalResolutions.Kernel.Bar.FunctionWord.degrees
#print axioms GlobalResolutions.Kernel.Bar.FunctionWord.degrees

#check GlobalResolutions.Kernel.Bar.FunctionWord.suspended
#print axioms GlobalResolutions.Kernel.Bar.FunctionWord.suspended

#check GlobalResolutions.Kernel.Bar.FunctionWord.degrees_ofFn
#print axioms GlobalResolutions.Kernel.Bar.FunctionWord.degrees_ofFn

#check GlobalResolutions.Kernel.Bar.FunctionWord.expanded_suspended
#print axioms GlobalResolutions.Kernel.Bar.FunctionWord.expanded_suspended

#check GlobalResolutions.Kernel.Bar.FunctionWord.split_ofFn
#print axioms GlobalResolutions.Kernel.Bar.FunctionWord.split_ofFn

#check GlobalResolutions.Kernel.Bar.FunctionWord.insert_after
#print axioms GlobalResolutions.Kernel.Bar.FunctionWord.insert_after

#check GlobalResolutions.Kernel.Bar.FunctionWord.insert_before
#print axioms GlobalResolutions.Kernel.Bar.FunctionWord.insert_before

#check GlobalResolutions.Kernel.Bar.FunctionWord.rawFin_at
#print axioms GlobalResolutions.Kernel.Bar.FunctionWord.rawFin_at

#check GlobalResolutions.Kernel.Bar.FunctionWord.rawFin_left
#print axioms GlobalResolutions.Kernel.Bar.FunctionWord.rawFin_left

#check GlobalResolutions.Kernel.Bar.FunctionWord.rawFin_right
#print axioms GlobalResolutions.Kernel.Bar.FunctionWord.rawFin_right

#check GlobalResolutions.Kernel.Bar.FunctionWord.sampleTime_liftAxis
#print axioms GlobalResolutions.Kernel.Bar.FunctionWord.sampleTime_liftAxis

#check GlobalResolutions.Kernel.Bar.FunctionWord.sampledBlock_delete
#print axioms GlobalResolutions.Kernel.Bar.FunctionWord.sampledBlock_delete

#check GlobalResolutions.Kernel.Bar.FunctionWord.remainingBlocks_delete_ae
#print axioms GlobalResolutions.Kernel.Bar.FunctionWord.remainingBlocks_delete_ae

#check GlobalResolutions.Kernel.Bar.FunctionWord.signedTrace_short_ae
#print axioms GlobalResolutions.Kernel.Bar.FunctionWord.signedTrace_short_ae

#check GlobalResolutions.Kernel.Bar.FunctionWord.rawFin_marked
#print axioms GlobalResolutions.Kernel.Bar.FunctionWord.rawFin_marked

#check GlobalResolutions.Kernel.Bar.FunctionWord.fullFaceOriginal_zero
#print axioms GlobalResolutions.Kernel.Bar.FunctionWord.fullFaceOriginal_zero

#check GlobalResolutions.Kernel.Bar.FunctionWord.outputWord_function
#print axioms GlobalResolutions.Kernel.Bar.FunctionWord.outputWord_function

#check GlobalResolutions.Kernel.Bar.FunctionWord.index_slot
#print axioms GlobalResolutions.Kernel.Bar.FunctionWord.index_slot

#check GlobalResolutions.Kernel.Bar.FunctionWord.inputWord_function
#print axioms GlobalResolutions.Kernel.Bar.FunctionWord.inputWord_function

#check GlobalResolutions.Kernel.Bar.FunctionWord.raw_mergeLeft
#print axioms GlobalResolutions.Kernel.Bar.FunctionWord.raw_mergeLeft

#check GlobalResolutions.Kernel.Bar.FunctionWord.raw_mergeRight
#print axioms GlobalResolutions.Kernel.Bar.FunctionWord.raw_mergeRight

#check GlobalResolutions.Kernel.Bar.FunctionWord.suspended_derived
#print axioms GlobalResolutions.Kernel.Bar.FunctionWord.suspended_derived

#check GlobalResolutions.Kernel.Bar.FunctionWord.upper_preceding
#print axioms GlobalResolutions.Kernel.Bar.FunctionWord.upper_preceding

#check GlobalResolutions.Kernel.Bar.FunctionWord.lower_following
#print axioms GlobalResolutions.Kernel.Bar.FunctionWord.lower_following

#check GlobalResolutions.Kernel.Bar.FunctionWord.marked_products
#print axioms GlobalResolutions.Kernel.Bar.FunctionWord.marked_products

#check GlobalResolutions.Kernel.Bar.FunctionWord.supported_function_word
#print axioms GlobalResolutions.Kernel.Bar.FunctionWord.supported_function_word

#check GlobalResolutions.Kernel.Bar.function_word
#print axioms GlobalResolutions.Kernel.Bar.function_word

#check GlobalResolutions.Kernel.Bar.function_word_boundary
#print axioms GlobalResolutions.Kernel.Bar.function_word_boundary

#check GlobalResolutions.Kernel.Bar.sums_eq_of_positive
#print axioms GlobalResolutions.Kernel.Bar.sums_eq_of_positive

#check GlobalResolutions.Kernel.Bar.faceWordIdentities_iff_positive
#print axioms GlobalResolutions.Kernel.Bar.faceWordIdentities_iff_positive

#check GlobalResolutions.Kernel.Bar.Contributing.excess
#print axioms GlobalResolutions.Kernel.Bar.Contributing.excess

#check GlobalResolutions.Kernel.Bar.Contributing.triangle
#print axioms GlobalResolutions.Kernel.Bar.Contributing.triangle

#check GlobalResolutions.Kernel.Igusa.cutoff
#print axioms GlobalResolutions.Kernel.Igusa.cutoff

#check GlobalResolutions.Kernel.Igusa.contDiff_cutoff
#print axioms GlobalResolutions.Kernel.Igusa.contDiff_cutoff

#check GlobalResolutions.Kernel.Igusa.cutoff_of_nonpos
#print axioms GlobalResolutions.Kernel.Igusa.cutoff_of_nonpos

#check GlobalResolutions.Kernel.Igusa.cutoff_nonneg
#print axioms GlobalResolutions.Kernel.Igusa.cutoff_nonneg

#check GlobalResolutions.Kernel.Igusa.cutoff_le
#print axioms GlobalResolutions.Kernel.Igusa.cutoff_le

#check GlobalResolutions.Kernel.Igusa.cutoff_of_one_le
#print axioms GlobalResolutions.Kernel.Igusa.cutoff_of_one_le

#check GlobalResolutions.Kernel.Igusa.lipschitz_cutoff
#print axioms GlobalResolutions.Kernel.Igusa.lipschitz_cutoff

#check GlobalResolutions.Kernel.Igusa.foldTail
#print axioms GlobalResolutions.Kernel.Igusa.foldTail

#check GlobalResolutions.Kernel.Igusa.foldTail_last
#print axioms GlobalResolutions.Kernel.Igusa.foldTail_last

#check GlobalResolutions.Kernel.Igusa.foldTail_castSucc
#print axioms GlobalResolutions.Kernel.Igusa.foldTail_castSucc

#check GlobalResolutions.Kernel.Igusa.foldTail_max
#print axioms GlobalResolutions.Kernel.Igusa.foldTail_max

#check GlobalResolutions.Kernel.Igusa.foldTail_mem_ordered
#print axioms GlobalResolutions.Kernel.Igusa.foldTail_mem_ordered

#check GlobalResolutions.Kernel.Igusa.foldTail_induction
#print axioms GlobalResolutions.Kernel.Igusa.foldTail_induction

#check GlobalResolutions.Kernel.AffinePieces.ae_eq_germ
#print axioms GlobalResolutions.Kernel.AffinePieces.ae_eq_germ

#check GlobalResolutions.Kernel.AffinePieces.ae_cutoff
#print axioms GlobalResolutions.Kernel.AffinePieces.ae_cutoff

#check GlobalResolutions.Kernel.Igusa.smoothMax
#print axioms GlobalResolutions.Kernel.Igusa.smoothMax

#check GlobalResolutions.Kernel.Igusa.smoothMin
#print axioms GlobalResolutions.Kernel.Igusa.smoothMin

#check GlobalResolutions.Kernel.Igusa.le_smoothMax
#print axioms GlobalResolutions.Kernel.Igusa.le_smoothMax

#check GlobalResolutions.Kernel.Igusa.smoothMax_le
#print axioms GlobalResolutions.Kernel.Igusa.smoothMax_le

#check GlobalResolutions.Kernel.Igusa.le_smoothMin
#print axioms GlobalResolutions.Kernel.Igusa.le_smoothMin

#check GlobalResolutions.Kernel.Igusa.smoothMin_le
#print axioms GlobalResolutions.Kernel.Igusa.smoothMin_le

#check GlobalResolutions.Kernel.Igusa.smoothCoordinate
#print axioms GlobalResolutions.Kernel.Igusa.smoothCoordinate

#check GlobalResolutions.Kernel.Igusa.smoothCoordinate_mem
#print axioms GlobalResolutions.Kernel.Igusa.smoothCoordinate_mem

#check GlobalResolutions.Kernel.smoothTheta
#print axioms GlobalResolutions.Kernel.smoothTheta

#check GlobalResolutions.Kernel.smoothTheta_mem_ordered
#print axioms GlobalResolutions.Kernel.smoothTheta_mem_ordered

#check GlobalResolutions.Kernel.contDiff_smoothTheta
#print axioms GlobalResolutions.Kernel.contDiff_smoothTheta

#check GlobalResolutions.Kernel.lipschitz_smoothTheta
#print axioms GlobalResolutions.Kernel.lipschitz_smoothTheta

#check GlobalResolutions.Kernel.bounded_fderiv_smoothTheta
#print axioms GlobalResolutions.Kernel.bounded_fderiv_smoothTheta

#check GlobalResolutions.Kernel.smoothTheta_germ
#print axioms GlobalResolutions.Kernel.smoothTheta_germ

#check GlobalResolutions.Kernel.smoothTheta_affine_fderiv
#print axioms GlobalResolutions.Kernel.smoothTheta_affine_fderiv

#check GlobalResolutions.Kernel.smoothTheta_affine_bound
#print axioms GlobalResolutions.Kernel.smoothTheta_affine_bound

#check GlobalResolutions.Kernel.TangentJet
#print axioms GlobalResolutions.Kernel.TangentJet

#check GlobalResolutions.Kernel.affineSamples
#print axioms GlobalResolutions.Kernel.affineSamples

#check GlobalResolutions.Kernel.continuous_affineSamples
#print axioms GlobalResolutions.Kernel.continuous_affineSamples

#check GlobalResolutions.Kernel.smoothTheta_tangent
#print axioms GlobalResolutions.Kernel.smoothTheta_tangent

#check GlobalResolutions.Kernel.smoothTheta_samples
#print axioms GlobalResolutions.Kernel.smoothTheta_samples

#check GlobalResolutions.Kernel.integrableOn_of_stable_samples
#print axioms GlobalResolutions.Kernel.integrableOn_of_stable_samples

#check GlobalResolutions.Kernel.tendsto_integral_of_stable_samples
#print axioms GlobalResolutions.Kernel.tendsto_integral_of_stable_samples

#check GlobalResolutions.Kernel.integrableOn_affineSamples
#print axioms GlobalResolutions.Kernel.integrableOn_affineSamples

#check GlobalResolutions.Kernel.tendsto_integral_affineSamples
#print axioms GlobalResolutions.Kernel.tendsto_integral_affineSamples

#check GlobalResolutions.Kernel.TimeShuffle.Raw.jetTop
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.jetTop

#check GlobalResolutions.Kernel.TimeShuffle.Raw.contDiffOn_jetTop
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.contDiffOn_jetTop

#check GlobalResolutions.Kernel.TimeShuffle.Raw.integrableOn_jetTop
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.integrableOn_jetTop

#check GlobalResolutions.Kernel.TimeShuffle.Raw.tendsto_integral_jetTop
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.tendsto_integral_jetTop

#check GlobalResolutions.Kernel.TimeShuffle.Raw.pathTop
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.pathTop

#check GlobalResolutions.Kernel.TimeShuffle.Raw.pathTop_theta
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.pathTop_theta

#check GlobalResolutions.Kernel.TimeShuffle.Raw.integrable_pathTop
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.integrable_pathTop

#check GlobalResolutions.Kernel.TimeShuffle.Raw.tendsto_integral_pathTop
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.tendsto_integral_pathTop

#check GlobalResolutions.Kernel.Stokes.axes
#print axioms GlobalResolutions.Kernel.Stokes.axes

#check GlobalResolutions.Kernel.Stokes.axes_time
#print axioms GlobalResolutions.Kernel.Stokes.axes_time

#check GlobalResolutions.Kernel.Stokes.axes_height
#print axioms GlobalResolutions.Kernel.Stokes.axes_height

#check GlobalResolutions.Kernel.Stokes.timeOrder
#print axioms GlobalResolutions.Kernel.Stokes.timeOrder

#check GlobalResolutions.Kernel.Stokes.timeOrder_left
#print axioms GlobalResolutions.Kernel.Stokes.timeOrder_left

#check GlobalResolutions.Kernel.Stokes.timeOrder_right
#print axioms GlobalResolutions.Kernel.Stokes.timeOrder_right

#check GlobalResolutions.Kernel.Stokes.timeAxes
#print axioms GlobalResolutions.Kernel.Stokes.timeAxes

#check GlobalResolutions.Kernel.Stokes.timeAxes_apply
#print axioms GlobalResolutions.Kernel.Stokes.timeAxes_apply

#check GlobalResolutions.Kernel.Stokes.omitTime
#print axioms GlobalResolutions.Kernel.Stokes.omitTime

#check GlobalResolutions.Kernel.Stokes.omitTime_left
#print axioms GlobalResolutions.Kernel.Stokes.omitTime_left

#check GlobalResolutions.Kernel.Stokes.omitTime_right
#print axioms GlobalResolutions.Kernel.Stokes.omitTime_right

#check GlobalResolutions.Kernel.Stokes.omitHeight
#print axioms GlobalResolutions.Kernel.Stokes.omitHeight

#check GlobalResolutions.Kernel.Stokes.omitHeight_left
#print axioms GlobalResolutions.Kernel.Stokes.omitHeight_left

#check GlobalResolutions.Kernel.Stokes.omitHeight_right
#print axioms GlobalResolutions.Kernel.Stokes.omitHeight_right

#check GlobalResolutions.Kernel.Stokes.insert_upper
#print axioms GlobalResolutions.Kernel.Stokes.insert_upper

#check GlobalResolutions.Kernel.Stokes.insert_lower
#print axioms GlobalResolutions.Kernel.Stokes.insert_lower

#check GlobalResolutions.Kernel.Stokes.linear_upper
#print axioms GlobalResolutions.Kernel.Stokes.linear_upper

#check GlobalResolutions.Kernel.Stokes.linear_lower
#print axioms GlobalResolutions.Kernel.Stokes.linear_lower

#check GlobalResolutions.Kernel.Stokes.linear_first
#print axioms GlobalResolutions.Kernel.Stokes.linear_first

#check GlobalResolutions.Kernel.Stokes.linear_last
#print axioms GlobalResolutions.Kernel.Stokes.linear_last

#check GlobalResolutions.Kernel.Stokes.linear_dup
#print axioms GlobalResolutions.Kernel.Stokes.linear_dup

#check GlobalResolutions.Kernel.Stokes.linear_dup_ne
#print axioms GlobalResolutions.Kernel.Stokes.linear_dup_ne

#check GlobalResolutions.Kernel.Stokes.linear_dup_ne_succ
#print axioms GlobalResolutions.Kernel.Stokes.linear_dup_ne_succ

#check GlobalResolutions.Kernel.Stokes.timeFace
#print axioms GlobalResolutions.Kernel.Stokes.timeFace

#check GlobalResolutions.Kernel.Stokes.timeTangent
#print axioms GlobalResolutions.Kernel.Stokes.timeTangent

#check GlobalResolutions.Kernel.Stokes.timeFace_affine
#print axioms GlobalResolutions.Kernel.Stokes.timeFace_affine

#check GlobalResolutions.Kernel.Stokes.mapsTo_timeFace
#print axioms GlobalResolutions.Kernel.Stokes.mapsTo_timeFace

#check GlobalResolutions.Kernel.Stokes.heightFace
#print axioms GlobalResolutions.Kernel.Stokes.heightFace

#check GlobalResolutions.Kernel.Stokes.heightTangent
#print axioms GlobalResolutions.Kernel.Stokes.heightTangent

#check GlobalResolutions.Kernel.Stokes.heightTangent_apply
#print axioms GlobalResolutions.Kernel.Stokes.heightTangent_apply

#check GlobalResolutions.Kernel.Stokes.heightFace_affine
#print axioms GlobalResolutions.Kernel.Stokes.heightFace_affine

#check GlobalResolutions.Kernel.Stokes.mapsTo_heightFace
#print axioms GlobalResolutions.Kernel.Stokes.mapsTo_heightFace

#check GlobalResolutions.Kernel.Stokes.heightTangent_axes
#print axioms GlobalResolutions.Kernel.Stokes.heightTangent_axes

#check GlobalResolutions.Kernel.Stokes.timeTrace
#print axioms GlobalResolutions.Kernel.Stokes.timeTrace

#check GlobalResolutions.Kernel.Stokes.heightTrace
#print axioms GlobalResolutions.Kernel.Stokes.heightTrace

#check GlobalResolutions.Kernel.Stokes.boundary
#print axioms GlobalResolutions.Kernel.Stokes.boundary

#check GlobalResolutions.Kernel.Stokes.integral_time_deriv
#print axioms GlobalResolutions.Kernel.Stokes.integral_time_deriv

#check GlobalResolutions.Kernel.Stokes.integral_height_deriv
#print axioms GlobalResolutions.Kernel.Stokes.integral_height_deriv

#check GlobalResolutions.Kernel.Stokes.isCompact_domain
#print axioms GlobalResolutions.Kernel.Stokes.isCompact_domain

#check GlobalResolutions.Kernel.Stokes.uniqueDiffOn_box
#print axioms GlobalResolutions.Kernel.Stokes.uniqueDiffOn_box

#check GlobalResolutions.Kernel.Stokes.continuousOn_partial
#print axioms GlobalResolutions.Kernel.Stokes.continuousOn_partial

#check GlobalResolutions.Kernel.Stokes.integral_time_partial
#print axioms GlobalResolutions.Kernel.Stokes.integral_time_partial

#check GlobalResolutions.Kernel.Stokes.integral_height_partial
#print axioms GlobalResolutions.Kernel.Stokes.integral_height_partial

#check GlobalResolutions.Kernel.Stokes.tangent_first
#print axioms GlobalResolutions.Kernel.Stokes.tangent_first

#check GlobalResolutions.Kernel.Stokes.tangent_last
#print axioms GlobalResolutions.Kernel.Stokes.tangent_last

#check GlobalResolutions.Kernel.Stokes.Adds
#print axioms GlobalResolutions.Kernel.Stokes.Adds

#check GlobalResolutions.Kernel.Stokes.collision
#print axioms GlobalResolutions.Kernel.Stokes.collision

#check GlobalResolutions.Kernel.Stokes.signed_traces
#print axioms GlobalResolutions.Kernel.Stokes.signed_traces

#check GlobalResolutions.Kernel.Stokes.integral_time_sum
#print axioms GlobalResolutions.Kernel.Stokes.integral_time_sum

#check GlobalResolutions.Kernel.Stokes.coordinateDerivative
#print axioms GlobalResolutions.Kernel.Stokes.coordinateDerivative

#check GlobalResolutions.Kernel.Stokes.integrable_coordinateDerivative
#print axioms GlobalResolutions.Kernel.Stokes.integrable_coordinateDerivative

#check GlobalResolutions.Kernel.Stokes.integral_coordinateDerivative
#print axioms GlobalResolutions.Kernel.Stokes.integral_coordinateDerivative

#check GlobalResolutions.Kernel.Stokes.integral_extDerivWithin
#print axioms GlobalResolutions.Kernel.Stokes.integral_extDerivWithin

#check GlobalResolutions.Kernel.TimeShuffle.Raw.jetTop_update_add
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.jetTop_update_add

#check GlobalResolutions.Kernel.TimeShuffle.Raw.jetTop_update_add_fin
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.jetTop_update_add_fin

#check GlobalResolutions.Kernel.TimeShuffle.Raw.restrictedTop
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.restrictedTop

#check GlobalResolutions.Kernel.TimeShuffle.Raw.restrictedTop_smooth
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.restrictedTop_smooth

#check GlobalResolutions.Kernel.TimeShuffle.Raw.integrableOn_restrictedTop
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.integrableOn_restrictedTop

#check GlobalResolutions.Kernel.TimeShuffle.Raw.tendsto_integral_restrictedTop
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.tendsto_integral_restrictedTop

#check GlobalResolutions.Kernel.TimeShuffle.Raw.smoothWord
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.smoothWord

#check GlobalResolutions.Kernel.TimeShuffle.Raw.adds_smoothWord
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.adds_smoothWord

#check GlobalResolutions.Kernel.TimeShuffle.Raw.contDiffOn_smoothWord
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.contDiffOn_smoothWord

#check GlobalResolutions.Kernel.TimeShuffle.Raw.integrable_smoothWord_derivative
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.integrable_smoothWord_derivative

#check GlobalResolutions.Kernel.TimeShuffle.Raw.timeTop
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.timeTop

#check GlobalResolutions.Kernel.TimeShuffle.Raw.heightTop
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.heightTop

#check GlobalResolutions.Kernel.TimeShuffle.Raw.wordBoundary
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.wordBoundary

#check GlobalResolutions.Kernel.TimeShuffle.Raw.timeTrace_smoothWord
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.timeTrace_smoothWord

#check GlobalResolutions.Kernel.TimeShuffle.Raw.heightTrace_smoothWord
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.heightTrace_smoothWord

#check GlobalResolutions.Kernel.TimeShuffle.Raw.integral_smoothWord
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.integral_smoothWord

#check GlobalResolutions.Kernel.TimeShuffle.Raw.integrable_timeTop
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.integrable_timeTop

#check GlobalResolutions.Kernel.TimeShuffle.Raw.integrable_heightTop
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.integrable_heightTop

#check GlobalResolutions.Kernel.TimeShuffle.Raw.tendsto_integral_timeTop
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.tendsto_integral_timeTop

#check GlobalResolutions.Kernel.TimeShuffle.Raw.tendsto_integral_heightTop
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.tendsto_integral_heightTop

#check GlobalResolutions.Kernel.TimeShuffle.Raw.tendsto_wordBoundary
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.tendsto_wordBoundary

#check GlobalResolutions.Kernel.TimeShuffle.Raw.tendsto_integral_smoothWord
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.tendsto_integral_smoothWord

#check GlobalResolutions.Kernel.TimeShuffle.Raw.timeTop_first_zero
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.timeTop_first_zero

#check GlobalResolutions.Kernel.TimeShuffle.Raw.timeTop_last_zero
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.timeTop_last_zero

#check GlobalResolutions.Kernel.TimeShuffle.Raw.integral_timeTop_first_zero
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.integral_timeTop_first_zero

#check GlobalResolutions.Kernel.TimeShuffle.Raw.integral_timeTop_last_zero
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.integral_timeTop_last_zero

#check GlobalResolutions.Kernel.TimeShuffle.Raw.raised
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.raised

#check GlobalResolutions.Kernel.TimeShuffle.Raw.raised_self
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.raised_self

#check GlobalResolutions.Kernel.TimeShuffle.Raw.raised_ne
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.raised_ne

#check GlobalResolutions.Kernel.TimeShuffle.Raw.SortedAssignment
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.SortedAssignment

#check GlobalResolutions.Kernel.TimeShuffle.Raw.label
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.label

#check GlobalResolutions.Kernel.TimeShuffle.Raw.raisedPos
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.raisedPos

#check GlobalResolutions.Kernel.TimeShuffle.Raw.retainPos
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.retainPos

#check GlobalResolutions.Kernel.TimeShuffle.Raw.retainPos_self
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.retainPos_self

#check GlobalResolutions.Kernel.TimeShuffle.Raw.retainPos_ne
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.retainPos_ne

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Inserts
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Inserts

#check GlobalResolutions.Kernel.TimeShuffle.Raw.strictMono_raisedPos
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.strictMono_raisedPos

#check GlobalResolutions.Kernel.TimeShuffle.Raw.strictMono_retainPos
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.strictMono_retainPos

#check GlobalResolutions.Kernel.TimeShuffle.Raw.raisedArgumentEquiv
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.raisedArgumentEquiv

#check GlobalResolutions.Kernel.TimeShuffle.Raw.raisedArgumentEquiv_none
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.raisedArgumentEquiv_none

#check GlobalResolutions.Kernel.TimeShuffle.Raw.raisedArgumentEquiv_some
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.raisedArgumentEquiv_some

#check GlobalResolutions.Kernel.TimeShuffle.Raw.exists_insertEquiv
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.exists_insertEquiv

#check GlobalResolutions.Kernel.TimeShuffle.Raw.insertEquiv
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.insertEquiv

#check GlobalResolutions.Kernel.TimeShuffle.Raw.insertEquiv_spec
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.insertEquiv_spec

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Inserts.inversion_balance
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Inserts.inversion_balance

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Inserts.weight
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Inserts.weight

#check GlobalResolutions.Kernel.TimeShuffle.Raw.sum_inserted
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.sum_inserted

#check GlobalResolutions.Kernel.TimeShuffle.Raw.differentiated
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.differentiated

#check GlobalResolutions.Kernel.TimeShuffle.Raw.differentiated_self
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.differentiated_self

#check GlobalResolutions.Kernel.TimeShuffle.Raw.differentiated_ne
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.differentiated_ne

#check GlobalResolutions.Kernel.TimeShuffle.Raw.smoothForm_differentiated
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.smoothForm_differentiated

#check GlobalResolutions.Kernel.productAt
#print axioms GlobalResolutions.Kernel.productAt

#check GlobalResolutions.Kernel.productAt_apply
#print axioms GlobalResolutions.Kernel.productAt_apply

#check GlobalResolutions.Kernel.productAt_self
#print axioms GlobalResolutions.Kernel.productAt_self

#check GlobalResolutions.Kernel.productAt_congr
#print axioms GlobalResolutions.Kernel.productAt_congr

#check GlobalResolutions.Kernel.fderivWithin_sum_orderedProduct
#print axioms GlobalResolutions.Kernel.fderivWithin_sum_orderedProduct

#check GlobalResolutions.Kernel.TimeShuffle.Raw.smoothLetter
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.smoothLetter

#check GlobalResolutions.Kernel.TimeShuffle.Raw.contDiffOn_smoothLetter
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.contDiffOn_smoothLetter

#check GlobalResolutions.Kernel.TimeShuffle.Raw.derivative_smoothLetter
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.derivative_smoothLetter

#check GlobalResolutions.Kernel.TimeShuffle.Raw.sum_sortedAssignment
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.sum_sortedAssignment

#check GlobalResolutions.Kernel.TimeShuffle.Raw.smoothFactors
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.smoothFactors

#check GlobalResolutions.Kernel.TimeShuffle.Raw.smoothWord_sorted
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.smoothWord_sorted

#check GlobalResolutions.Kernel.TimeShuffle.Raw.pathTop_sorted
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.pathTop_sorted

#check GlobalResolutions.Kernel.TimeShuffle.Raw.varyFactor
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.varyFactor

#check GlobalResolutions.Kernel.TimeShuffle.Raw.fderivWithin_smoothWord
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.fderivWithin_smoothWord

#check GlobalResolutions.Kernel.TimeShuffle.Raw.coordinateDerivative_factors
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.coordinateDerivative_factors

#check GlobalResolutions.Kernel.TimeShuffle.Raw.raisedDirections
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.raisedDirections

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Inserts.removeNth
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Inserts.removeNth

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Inserts.otherFactor
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Inserts.otherFactor

#check GlobalResolutions.Kernel.TimeShuffle.Raw.markedDerivative
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.markedDerivative

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Inserts.varyFactor_eq
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Inserts.varyFactor_eq

#check GlobalResolutions.Kernel.TimeShuffle.Raw.smoothFactors_differentiated
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.smoothFactors_differentiated

#check GlobalResolutions.Kernel.TimeShuffle.Raw.sum_markedDerivative
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.sum_markedDerivative

#check GlobalResolutions.Kernel.TimeShuffle.Raw.coordinateDerivative_smoothWord
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.coordinateDerivative_smoothWord

#check GlobalResolutions.Kernel.TimeShuffle.Raw.integral_coordinateDerivative_smoothWord
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.integral_coordinateDerivative_smoothWord

#check GlobalResolutions.Kernel.TimeShuffle.Raw.integrable_topValue
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.integrable_topValue

#check GlobalResolutions.Kernel.TimeShuffle.Raw.tendsto_integral_differentiated
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.tendsto_integral_differentiated

#check GlobalResolutions.Kernel.TimeShuffle.Raw.sum_differentiated_eq_wordBoundary
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.sum_differentiated_eq_wordBoundary

#check GlobalResolutions.Kernel.TimeShuffle.Raw.differentiated_function_eq_wordBoundary
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.differentiated_function_eq_wordBoundary

#check GlobalResolutions.Kernel.TimeShuffle.Raw.sum_differentiated_eq_faces
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.sum_differentiated_eq_faces

#check GlobalResolutions.Kernel.TimeShuffle.Raw.suspendedPrefix
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.suspendedPrefix

#check GlobalResolutions.Kernel.TimeShuffle.Raw.wordExponent
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.wordExponent

#check GlobalResolutions.Kernel.TimeShuffle.Raw.wordExponent_succ
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.wordExponent_succ

#check GlobalResolutions.Kernel.TimeShuffle.Raw.suspendedPrefix_eq
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.suspendedPrefix_eq

#check GlobalResolutions.Kernel.TimeShuffle.Raw.suspendedPrefix_raised
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.suspendedPrefix_raised

#check GlobalResolutions.Kernel.TimeShuffle.Raw.wordExponent_raised
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.wordExponent_raised

#check GlobalResolutions.Kernel.TimeShuffle.Raw.wordSign_raised
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.wordSign_raised

#check GlobalResolutions.Kernel.TimeShuffle.Raw.sum_suspended_differentiated
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.sum_suspended_differentiated

#check GlobalResolutions.Kernel.Bar.BlockShuffle
#print axioms GlobalResolutions.Kernel.Bar.BlockShuffle

#check GlobalResolutions.Kernel.Bar.BlockShuffle.first
#print axioms GlobalResolutions.Kernel.Bar.BlockShuffle.first

#check GlobalResolutions.Kernel.Bar.BlockShuffle.second
#print axioms GlobalResolutions.Kernel.Bar.BlockShuffle.second

#check GlobalResolutions.Kernel.Bar.BlockShuffle.inversions
#print axioms GlobalResolutions.Kernel.Bar.BlockShuffle.inversions

#check GlobalResolutions.Kernel.Bar.BlockShuffle.reorder
#print axioms GlobalResolutions.Kernel.Bar.BlockShuffle.reorder

#check GlobalResolutions.Kernel.Bar.BlockShuffle.reorder_castAdd
#print axioms GlobalResolutions.Kernel.Bar.BlockShuffle.reorder_castAdd

#check GlobalResolutions.Kernel.Bar.BlockShuffle.reorder_natAdd
#print axioms GlobalResolutions.Kernel.Bar.BlockShuffle.reorder_natAdd

#check GlobalResolutions.Kernel.Bar.BlockShuffle.sign_reorder
#print axioms GlobalResolutions.Kernel.Bar.BlockShuffle.sign_reorder

#check GlobalResolutions.Kernel.Bar.BlockShuffle.existsUnique_sort
#print axioms GlobalResolutions.Kernel.Bar.BlockShuffle.existsUnique_sort

#check GlobalResolutions.Kernel.Bar.BlockShuffle.reorder_bijective
#print axioms GlobalResolutions.Kernel.Bar.BlockShuffle.reorder_bijective

#check GlobalResolutions.Kernel.Bar.BlockShuffle.reorderEquiv
#print axioms GlobalResolutions.Kernel.Bar.BlockShuffle.reorderEquiv

#check GlobalResolutions.Kernel.Bar.BlockShuffle.reorderEquiv_apply
#print axioms GlobalResolutions.Kernel.Bar.BlockShuffle.reorderEquiv_apply

#check GlobalResolutions.Kernel.Bar.BlockShuffle.sign_eq
#print axioms GlobalResolutions.Kernel.Bar.BlockShuffle.sign_eq

#check GlobalResolutions.Kernel.Bar.BlockShuffle.sign_smul
#print axioms GlobalResolutions.Kernel.Bar.BlockShuffle.sign_smul

#check GlobalResolutions.Kernel.Bar.BlockShuffle.reorder_eval
#print axioms GlobalResolutions.Kernel.Bar.BlockShuffle.reorder_eval

#check GlobalResolutions.Kernel.Bar.BlockShuffle.existsUnique_merge
#print axioms GlobalResolutions.Kernel.Bar.BlockShuffle.existsUnique_merge

#check GlobalResolutions.Kernel.Bar.BlockShuffle.inversions_merge
#print axioms GlobalResolutions.Kernel.Bar.BlockShuffle.inversions_merge

#check GlobalResolutions.Kernel.Bar.wedge_shuffle
#print axioms GlobalResolutions.Kernel.Bar.wedge_shuffle

#check GlobalResolutions.Kernel.Bar.wedge_shuffle_pullback
#print axioms GlobalResolutions.Kernel.Bar.wedge_shuffle_pullback

#check GlobalResolutions.Kernel.TimeShuffle.Raw.rowCrossings
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.rowCrossings

#check GlobalResolutions.Kernel.TimeShuffle.Raw.inversions_eq_sum_rowCrossings
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.inversions_eq_sum_rowCrossings

#check GlobalResolutions.Kernel.TimeShuffle.Raw.existsUnique_rowShuffle
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.existsUnique_rowShuffle

#check GlobalResolutions.Kernel.TimeShuffle.Raw.mergedDegree
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.mergedDegree

#check GlobalResolutions.Kernel.TimeShuffle.Raw.mergedDegree_self
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.mergedDegree_self

#check GlobalResolutions.Kernel.TimeShuffle.Raw.mergedDegree_ne
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.mergedDegree_ne

#check GlobalResolutions.Kernel.TimeShuffle.Raw.mergedDegree_eq_add
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.mergedDegree_eq_add

#check GlobalResolutions.Kernel.TimeShuffle.Raw.mergedPos
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.mergedPos

#check GlobalResolutions.Kernel.TimeShuffle.Raw.strictMono_mergedPos
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.strictMono_mergedPos

#check GlobalResolutions.Kernel.TimeShuffle.Raw.sum_mergedDegree
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.sum_mergedDegree

#check GlobalResolutions.Kernel.TimeShuffle.Raw.splitMergedArg
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.splitMergedArg

#check GlobalResolutions.Kernel.TimeShuffle.Raw.splitMergedArg_bijective
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.splitMergedArg_bijective

#check GlobalResolutions.Kernel.TimeShuffle.Raw.mergeArgEquiv
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.mergeArgEquiv

#check GlobalResolutions.Kernel.TimeShuffle.Raw.mergeArgEquiv_left
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.mergeArgEquiv_left

#check GlobalResolutions.Kernel.TimeShuffle.Raw.mergeArgEquiv_right
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.mergeArgEquiv_right

#check GlobalResolutions.Kernel.TimeShuffle.Raw.mergeArgEquiv_retain
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.mergeArgEquiv_retain

#check GlobalResolutions.Kernel.TimeShuffle.Raw.mergedWord
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.mergedWord

#check GlobalResolutions.Kernel.TimeShuffle.Raw.mergedWord_self
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.mergedWord_self

#check GlobalResolutions.Kernel.TimeShuffle.Raw.mergedWord_ne
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.mergedWord_ne

#check GlobalResolutions.Kernel.TimeShuffle.Raw.smoothForm_mergedWord
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.smoothForm_mergedWord

#check GlobalResolutions.Kernel.TimeShuffle.Raw.sum_mergedDegree_Iio
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.sum_mergedDegree_Iio

#check GlobalResolutions.Kernel.TimeShuffle.Raw.suspendedPrefix_merged
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.suspendedPrefix_merged

#check GlobalResolutions.Kernel.TimeShuffle.Raw.wordExponent_merged
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.wordExponent_merged

#check GlobalResolutions.Kernel.TimeShuffle.Raw.wordSign_merged
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.wordSign_merged

#check GlobalResolutions.Kernel.TimeShuffle.Raw.faceAxis
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.faceAxis

#check GlobalResolutions.Kernel.TimeShuffle.Raw.faceAxis_val
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.faceAxis_val

#check GlobalResolutions.Kernel.TimeShuffle.Raw.faceAxis_lt_iff
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.faceAxis_lt_iff

#check GlobalResolutions.Kernel.TimeShuffle.Raw.faceAxis_direction
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.faceAxis_direction

#check GlobalResolutions.Kernel.TimeShuffle.Raw.foldSlot
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.foldSlot

#check GlobalResolutions.Kernel.TimeShuffle.Raw.foldSlot_right
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.foldSlot_right

#check GlobalResolutions.Kernel.TimeShuffle.Raw.foldSlot_retain
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.foldSlot_retain

#check GlobalResolutions.Kernel.TimeShuffle.Raw.foldSlot_left
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.foldSlot_left

#check GlobalResolutions.Kernel.TimeShuffle.Raw.dup_coordinate
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.dup_coordinate

#check GlobalResolutions.Kernel.TimeShuffle.Raw.dup_jet
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.dup_jet

#check GlobalResolutions.Kernel.TimeShuffle.Raw.lt_iff_foldSlot
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.lt_iff_foldSlot

#check GlobalResolutions.Kernel.TimeShuffle.Raw.mergeArgEquiv_slot
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.mergeArgEquiv_slot

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Refines
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Refines

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Refines.left
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Refines.left

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Refines.right
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Refines.right

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Refines.retain
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Refines.retain

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Refines.sorted_iff
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Refines.sorted_iff

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Refines.crossings
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Refines.crossings

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Refines.increasing
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Refines.increasing

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Refines.merged_increasing
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Refines.merged_increasing

#check GlobalResolutions.Kernel.TimeShuffle.Raw.refineSorted
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.refineSorted

#check GlobalResolutions.Kernel.TimeShuffle.Raw.refineSorted_spec
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.refineSorted_spec

#check GlobalResolutions.Kernel.TimeShuffle.Raw.refineSorted_bijective
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.refineSorted_bijective

#check GlobalResolutions.Kernel.TimeShuffle.Raw.refinementEquiv
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.refinementEquiv

#check GlobalResolutions.Kernel.TimeShuffle.Raw.refinementEquiv_apply
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.refinementEquiv_apply

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Refines.inversion_count
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Refines.inversion_count

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Refines.weight
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Refines.weight

#check GlobalResolutions.Kernel.productAt_merge
#print axioms GlobalResolutions.Kernel.productAt_merge

#check GlobalResolutions.Kernel.TimeShuffle.Raw.jetFactors
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.jetFactors

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Refines.product_eq
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Refines.product_eq

#check GlobalResolutions.Kernel.TimeShuffle.Raw.sum_refined_product
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.sum_refined_product

#check GlobalResolutions.Kernel.TimeShuffle.Raw.jetTop_sorted
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.jetTop_sorted

#check GlobalResolutions.Kernel.TimeShuffle.Raw.jetTop_merge
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.jetTop_merge

#check GlobalResolutions.Kernel.TimeShuffle.Raw.timeTop_merge
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.timeTop_merge

#check GlobalResolutions.Kernel.TimeShuffle.Raw.timeTop_theta_merge
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.timeTop_theta_merge

#check GlobalResolutions.Kernel.TimeShuffle.Raw.integrable_collision_merge
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.integrable_collision_merge

#check GlobalResolutions.Kernel.TimeShuffle.Raw.tendsto_collision_merge
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.tendsto_collision_merge

#check GlobalResolutions.Kernel.TimeShuffle.Raw.integral_timeTop_merge
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.integral_timeTop_merge

#check GlobalResolutions.Kernel.TimeShuffle.Raw.heightBoundary
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.heightBoundary

#check GlobalResolutions.Kernel.TimeShuffle.Raw.outerBoundary
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.outerBoundary

#check GlobalResolutions.Kernel.TimeShuffle.Raw.wordBoundary_split
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.wordBoundary_split

#check GlobalResolutions.Kernel.TimeShuffle.Raw.outerBoundary_theta
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.outerBoundary_theta

#check GlobalResolutions.Kernel.TimeShuffle.Raw.sourceBarSum
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.sourceBarSum

#check GlobalResolutions.Kernel.TimeShuffle.Raw.signed_collision
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.signed_collision

#check GlobalResolutions.Kernel.TimeShuffle.Raw.sourceBarSum_eq_outerBoundary
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.sourceBarSum_eq_outerBoundary

#check GlobalResolutions.Kernel.TimeShuffle.Raw.sourceBarSum_eq_heightBoundary
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.sourceBarSum_eq_heightBoundary

#check GlobalResolutions.Kernel.Pause.start
#print axioms GlobalResolutions.Kernel.Pause.start

#check GlobalResolutions.Kernel.Pause.stop
#print axioms GlobalResolutions.Kernel.Pause.stop

#check GlobalResolutions.Kernel.Pause.cut
#print axioms GlobalResolutions.Kernel.Pause.cut

#check GlobalResolutions.Kernel.Pause.speed
#print axioms GlobalResolutions.Kernel.Pause.speed

#check GlobalResolutions.Kernel.Pause.erase
#print axioms GlobalResolutions.Kernel.Pause.erase

#check GlobalResolutions.Kernel.Pause.moving
#print axioms GlobalResolutions.Kernel.Pause.moving

#check GlobalResolutions.Kernel.Pause.start_pos
#print axioms GlobalResolutions.Kernel.Pause.start_pos

#check GlobalResolutions.Kernel.Pause.start_lt_stop
#print axioms GlobalResolutions.Kernel.Pause.start_lt_stop

#check GlobalResolutions.Kernel.Pause.stop_le_one
#print axioms GlobalResolutions.Kernel.Pause.stop_le_one

#check GlobalResolutions.Kernel.Pause.speed_pos
#print axioms GlobalResolutions.Kernel.Pause.speed_pos

#check GlobalResolutions.Kernel.Pause.speed_start
#print axioms GlobalResolutions.Kernel.Pause.speed_start

#check GlobalResolutions.Kernel.Pause.speed_stop
#print axioms GlobalResolutions.Kernel.Pause.speed_stop

#check GlobalResolutions.Kernel.Pause.speed_end
#print axioms GlobalResolutions.Kernel.Pause.speed_end

#check GlobalResolutions.Kernel.Pause.cut_mem
#print axioms GlobalResolutions.Kernel.Pause.cut_mem

#check GlobalResolutions.Kernel.Pause.erase_left
#print axioms GlobalResolutions.Kernel.Pause.erase_left

#check GlobalResolutions.Kernel.Pause.erase_right
#print axioms GlobalResolutions.Kernel.Pause.erase_right

#check GlobalResolutions.Kernel.Pause.erase_pause
#print axioms GlobalResolutions.Kernel.Pause.erase_pause

#check GlobalResolutions.Kernel.Pause.erase_lt_cut
#print axioms GlobalResolutions.Kernel.Pause.erase_lt_cut

#check GlobalResolutions.Kernel.Pause.cut_lt_erase
#print axioms GlobalResolutions.Kernel.Pause.cut_lt_erase

#check GlobalResolutions.Kernel.Pause.erase_mem
#print axioms GlobalResolutions.Kernel.Pause.erase_mem

#check GlobalResolutions.Kernel.Pause.strictMonoOn_erase
#print axioms GlobalResolutions.Kernel.Pause.strictMonoOn_erase

#check GlobalResolutions.Kernel.Pause.exists_erase
#print axioms GlobalResolutions.Kernel.Pause.exists_erase

#check GlobalResolutions.Kernel.Pause.collapse
#print axioms GlobalResolutions.Kernel.Pause.collapse

#check GlobalResolutions.Kernel.Pause.active
#print axioms GlobalResolutions.Kernel.Pause.active

#check GlobalResolutions.Kernel.Pause.scale
#print axioms GlobalResolutions.Kernel.Pause.scale

#check GlobalResolutions.Kernel.Pause.heights_retain
#print axioms GlobalResolutions.Kernel.Pause.heights_retain

#check GlobalResolutions.Kernel.Pause.coordinate_zero
#print axioms GlobalResolutions.Kernel.Pause.coordinate_zero

#check GlobalResolutions.Kernel.Pause.coordinate_retain
#print axioms GlobalResolutions.Kernel.Pause.coordinate_retain

#check GlobalResolutions.Kernel.Pause.theta_zero_height
#print axioms GlobalResolutions.Kernel.Pause.theta_zero_height

#check GlobalResolutions.Kernel.Pause.measurableSet_active
#print axioms GlobalResolutions.Kernel.Pause.measurableSet_active

#check GlobalResolutions.Kernel.Pause.ae_times_ne
#print axioms GlobalResolutions.Kernel.Pause.ae_times_ne

#check GlobalResolutions.Kernel.Pause.ae_off_seams
#print axioms GlobalResolutions.Kernel.Pause.ae_off_seams

#check GlobalResolutions.Kernel.Pause.ae_heights
#print axioms GlobalResolutions.Kernel.Pause.ae_heights

#check GlobalResolutions.Kernel.Pause.mapsTo_collapse
#print axioms GlobalResolutions.Kernel.Pause.mapsTo_collapse

#check GlobalResolutions.Kernel.Pause.injOn_collapse
#print axioms GlobalResolutions.Kernel.Pause.injOn_collapse

#check GlobalResolutions.Kernel.Pause.mem_image_collapse_iff
#print axioms GlobalResolutions.Kernel.Pause.mem_image_collapse_iff

#check GlobalResolutions.Kernel.Pause.image_collapse_ae
#print axioms GlobalResolutions.Kernel.Pause.image_collapse_ae

#check GlobalResolutions.Kernel.Pause.scale_apply
#print axioms GlobalResolutions.Kernel.Pause.scale_apply

#check GlobalResolutions.Kernel.Pause.hasFDerivAt_collapse
#print axioms GlobalResolutions.Kernel.Pause.hasFDerivAt_collapse

#check GlobalResolutions.Kernel.Pause.det_scale
#print axioms GlobalResolutions.Kernel.Pause.det_scale

#check GlobalResolutions.Kernel.Pause.quasiMeasurePreserving_collapse
#print axioms GlobalResolutions.Kernel.Pause.quasiMeasurePreserving_collapse

#check GlobalResolutions.Kernel.Pause.integral_collapse
#print axioms GlobalResolutions.Kernel.Pause.integral_collapse

#check GlobalResolutions.Kernel.TimeShuffle.Raw.jetTop_scale
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.jetTop_scale

#check GlobalResolutions.Kernel.TimeShuffle.Raw.jetTop_scale_times
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.jetTop_scale_times

#check GlobalResolutions.Kernel.TimeShuffle.Raw.jetTop_face
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.jetTop_face

#check GlobalResolutions.Kernel.TimeShuffle.Raw.heightSample
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.heightSample

#check GlobalResolutions.Kernel.TimeShuffle.Raw.heightTop_jet
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.heightTop_jet

#check GlobalResolutions.Kernel.TimeShuffle.Raw.heightTop_zero_of_stationary
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.heightTop_zero_of_stationary

#check GlobalResolutions.Kernel.TimeShuffle.Raw.heightTop_zero_of_zero_form
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.heightTop_zero_of_zero_form

#check GlobalResolutions.Kernel.TimeShuffle.Raw.slotJet
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.slotJet

#check GlobalResolutions.Kernel.TimeShuffle.Raw.topValue_jet
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.topValue_jet

#check GlobalResolutions.Kernel.TimeShuffle.Raw.scale_direction
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.scale_direction

#check GlobalResolutions.Kernel.TimeShuffle.Raw.jetTop_scaled_face
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.jetTop_scaled_face

#check GlobalResolutions.Kernel.TimeShuffle.Raw.heightSample_lower
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.heightSample_lower

#check GlobalResolutions.Kernel.TimeShuffle.Raw.fderiv_heightSample_lower
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.fderiv_heightSample_lower

#check GlobalResolutions.Kernel.TimeShuffle.Raw.heightTop_active
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.heightTop_active

#check GlobalResolutions.Kernel.TimeShuffle.Raw.heightTop_on_pause
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.heightTop_on_pause

#check GlobalResolutions.Kernel.TimeShuffle.Raw.heightTop_inactive
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.heightTop_inactive

#check GlobalResolutions.Kernel.TimeShuffle.Raw.integral_lower_height
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.integral_lower_height

#check GlobalResolutions.Kernel.TimeShuffle.Raw.integrable_lower_height
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.integrable_lower_height

#check GlobalResolutions.Kernel.TimeShuffle.Raw.tendsto_lower_height
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.tendsto_lower_height

#check GlobalResolutions.Kernel.TimeShuffle.Raw.wordSign_upperHeight
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.wordSign_upperHeight

#check GlobalResolutions.Kernel.TimeShuffle.Raw.wordSign_lowerHeight
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.wordSign_lowerHeight

#check GlobalResolutions.Kernel.TimeShuffle.Raw.wordIntegral
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.wordIntegral

#check GlobalResolutions.Kernel.TimeShuffle.Raw.innerFaces
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.innerFaces

#check GlobalResolutions.Kernel.TimeShuffle.Raw.upperTraces
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.upperTraces

#check GlobalResolutions.Kernel.TimeShuffle.Raw.signed_lower_height
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.signed_lower_height

#check GlobalResolutions.Kernel.TimeShuffle.Raw.heightBoundary_eq_inner_add_upper
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.heightBoundary_eq_inner_add_upper

#check GlobalResolutions.Kernel.TimeShuffle.Raw.heightBoundary_zero_of_function
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.heightBoundary_zero_of_function

#check GlobalResolutions.Kernel.TimeShuffle.Raw.sourceBarSum_eq_endpoints_inner_upper
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.sourceBarSum_eq_endpoints_inner_upper

#check GlobalResolutions.Kernel.TimeShuffle.Raw.sourceBarSum_eq_inner_add_upper
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.sourceBarSum_eq_inner_add_upper

#check GlobalResolutions.Kernel.TimeShuffle.Raw.sourceBarSum_zero_of_function
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.sourceBarSum_zero_of_function

#check GlobalResolutions.Kernel.Upper.heightIndex
#print axioms GlobalResolutions.Kernel.Upper.heightIndex

#check GlobalResolutions.Kernel.Upper.seam
#print axioms GlobalResolutions.Kernel.Upper.seam

#check GlobalResolutions.Kernel.Upper.frontTime
#print axioms GlobalResolutions.Kernel.Upper.frontTime

#check GlobalResolutions.Kernel.Upper.backTime
#print axioms GlobalResolutions.Kernel.Upper.backTime

#check GlobalResolutions.Kernel.Upper.seam_mem
#print axioms GlobalResolutions.Kernel.Upper.seam_mem

#check GlobalResolutions.Kernel.Upper.front_length
#print axioms GlobalResolutions.Kernel.Upper.front_length

#check GlobalResolutions.Kernel.Upper.castTarget
#print axioms GlobalResolutions.Kernel.Upper.castTarget

#check GlobalResolutions.Kernel.Upper.castTarget_vertices_val
#print axioms GlobalResolutions.Kernel.Upper.castTarget_vertices_val

#check GlobalResolutions.Kernel.Upper.frontFace
#print axioms GlobalResolutions.Kernel.Upper.frontFace

#check GlobalResolutions.Kernel.Upper.backFace
#print axioms GlobalResolutions.Kernel.Upper.backFace

#check GlobalResolutions.Kernel.Upper.frontFace_vertices_val
#print axioms GlobalResolutions.Kernel.Upper.frontFace_vertices_val

#check GlobalResolutions.Kernel.Upper.backFace_vertices_val
#print axioms GlobalResolutions.Kernel.Upper.backFace_vertices_val

#check GlobalResolutions.Kernel.Upper.shared_vertex
#print axioms GlobalResolutions.Kernel.Upper.shared_vertex

#check GlobalResolutions.Kernel.Upper.frontPos
#print axioms GlobalResolutions.Kernel.Upper.frontPos

#check GlobalResolutions.Kernel.Upper.backPos
#print axioms GlobalResolutions.Kernel.Upper.backPos

#check GlobalResolutions.Kernel.Upper.pos_cases
#print axioms GlobalResolutions.Kernel.Upper.pos_cases

#check GlobalResolutions.Kernel.Upper.front_lt_back
#print axioms GlobalResolutions.Kernel.Upper.front_lt_back

#check GlobalResolutions.Kernel.Upper.backPos_le_iff
#print axioms GlobalResolutions.Kernel.Upper.backPos_le_iff

#check GlobalResolutions.Kernel.Upper.map_front_front
#print axioms GlobalResolutions.Kernel.Upper.map_front_front

#check GlobalResolutions.Kernel.Upper.map_front_back
#print axioms GlobalResolutions.Kernel.Upper.map_front_back

#check GlobalResolutions.Kernel.Upper.map_back_front
#print axioms GlobalResolutions.Kernel.Upper.map_back_front

#check GlobalResolutions.Kernel.Upper.map_back_back
#print axioms GlobalResolutions.Kernel.Upper.map_back_back

#check GlobalResolutions.Kernel.Upper.joinedHeights
#print axioms GlobalResolutions.Kernel.Upper.joinedHeights

#check GlobalResolutions.Kernel.Upper.heights_front
#print axioms GlobalResolutions.Kernel.Upper.heights_front

#check GlobalResolutions.Kernel.Upper.heights_back
#print axioms GlobalResolutions.Kernel.Upper.heights_back

#check GlobalResolutions.Kernel.Upper.coordinate_front_front
#print axioms GlobalResolutions.Kernel.Upper.coordinate_front_front

#check GlobalResolutions.Kernel.Upper.coordinate_back_back
#print axioms GlobalResolutions.Kernel.Upper.coordinate_back_back

#check GlobalResolutions.Kernel.Upper.coordinate_front_back
#print axioms GlobalResolutions.Kernel.Upper.coordinate_front_back

#check GlobalResolutions.Kernel.Upper.coordinate_back_front
#print axioms GlobalResolutions.Kernel.Upper.coordinate_back_front

#check GlobalResolutions.Kernel.Upper.theta_front
#print axioms GlobalResolutions.Kernel.Upper.theta_front

#check GlobalResolutions.Kernel.Upper.theta_back
#print axioms GlobalResolutions.Kernel.Upper.theta_back

#check GlobalResolutions.Kernel.Upper.theta_seam
#print axioms GlobalResolutions.Kernel.Upper.theta_seam

#check GlobalResolutions.Kernel.Upper.part
#print axioms GlobalResolutions.Kernel.Upper.part

#check GlobalResolutions.Kernel.Upper.part_subset_domain
#print axioms GlobalResolutions.Kernel.Upper.part_subset_domain

#check GlobalResolutions.Kernel.Upper.isClosed_part
#print axioms GlobalResolutions.Kernel.Upper.isClosed_part

#check GlobalResolutions.Kernel.Upper.measurableSet_part
#print axioms GlobalResolutions.Kernel.Upper.measurableSet_part

#check GlobalResolutions.Kernel.Upper.iUnion_part
#print axioms GlobalResolutions.Kernel.Upper.iUnion_part

#check GlobalResolutions.Kernel.Upper.pairwise_aedisjoint_part
#print axioms GlobalResolutions.Kernel.Upper.pairwise_aedisjoint_part

#check GlobalResolutions.Kernel.Upper.integral_parts
#print axioms GlobalResolutions.Kernel.Upper.integral_parts

#check GlobalResolutions.Kernel.Upper.strictMono_frontTime
#print axioms GlobalResolutions.Kernel.Upper.strictMono_frontTime

#check GlobalResolutions.Kernel.Upper.strictMono_backTime
#print axioms GlobalResolutions.Kernel.Upper.strictMono_backTime

#check GlobalResolutions.Kernel.Upper.mem_part_append
#print axioms GlobalResolutions.Kernel.Upper.mem_part_append

#check GlobalResolutions.Kernel.Upper.appendCoords
#print axioms GlobalResolutions.Kernel.Upper.appendCoords

#check GlobalResolutions.Kernel.Upper.join
#print axioms GlobalResolutions.Kernel.Upper.join

#check GlobalResolutions.Kernel.Upper.join_apply
#print axioms GlobalResolutions.Kernel.Upper.join_apply

#check GlobalResolutions.Kernel.Upper.measurePreserving_join
#print axioms GlobalResolutions.Kernel.Upper.measurePreserving_join

#check GlobalResolutions.Kernel.Upper.setIntegral_join
#print axioms GlobalResolutions.Kernel.Upper.setIntegral_join

#check GlobalResolutions.Kernel.Upper.prod_measure
#print axioms GlobalResolutions.Kernel.Upper.prod_measure

#check GlobalResolutions.Kernel.Upper.ae_open_box
#print axioms GlobalResolutions.Kernel.Upper.ae_open_box

#check GlobalResolutions.Kernel.Upper.ae_interior
#print axioms GlobalResolutions.Kernel.Upper.ae_interior

#check GlobalResolutions.Kernel.Upper.rescale
#print axioms GlobalResolutions.Kernel.Upper.rescale

#check GlobalResolutions.Kernel.Upper.timeScale
#print axioms GlobalResolutions.Kernel.Upper.timeScale

#check GlobalResolutions.Kernel.Upper.dilation
#print axioms GlobalResolutions.Kernel.Upper.dilation

#check GlobalResolutions.Kernel.Upper.weight
#print axioms GlobalResolutions.Kernel.Upper.weight

#check GlobalResolutions.Kernel.Upper.weight_pos
#print axioms GlobalResolutions.Kernel.Upper.weight_pos

#check GlobalResolutions.Kernel.Upper.bijective_rescale
#print axioms GlobalResolutions.Kernel.Upper.bijective_rescale

#check GlobalResolutions.Kernel.Upper.hasFDerivAt_rescale
#print axioms GlobalResolutions.Kernel.Upper.hasFDerivAt_rescale

#check GlobalResolutions.Kernel.Upper.det_timeScale
#print axioms GlobalResolutions.Kernel.Upper.det_timeScale

#check GlobalResolutions.Kernel.Upper.det_dilation
#print axioms GlobalResolutions.Kernel.Upper.det_dilation

#check GlobalResolutions.Kernel.Upper.chart
#print axioms GlobalResolutions.Kernel.Upper.chart

#check GlobalResolutions.Kernel.Upper.chart_apply
#print axioms GlobalResolutions.Kernel.Upper.chart_apply

#check GlobalResolutions.Kernel.Upper.bijective_chart
#print axioms GlobalResolutions.Kernel.Upper.bijective_chart

#check GlobalResolutions.Kernel.Upper.measurable_rescale
#print axioms GlobalResolutions.Kernel.Upper.measurable_rescale

#check GlobalResolutions.Kernel.Upper.measurableEmbedding_chart
#print axioms GlobalResolutions.Kernel.Upper.measurableEmbedding_chart

#check GlobalResolutions.Kernel.Upper.map_rescale
#print axioms GlobalResolutions.Kernel.Upper.map_rescale

#check GlobalResolutions.Kernel.Upper.map_chart_image
#print axioms GlobalResolutions.Kernel.Upper.map_chart_image

#check GlobalResolutions.Kernel.Upper.preimage_part
#print axioms GlobalResolutions.Kernel.Upper.preimage_part

#check GlobalResolutions.Kernel.Upper.image_chart
#print axioms GlobalResolutions.Kernel.Upper.image_chart

#check GlobalResolutions.Kernel.Upper.map_chart
#print axioms GlobalResolutions.Kernel.Upper.map_chart

#check GlobalResolutions.Kernel.Upper.quasiMeasurePreserving_chart
#print axioms GlobalResolutions.Kernel.Upper.quasiMeasurePreserving_chart

#check GlobalResolutions.Kernel.Upper.integrableOn_part_iff
#print axioms GlobalResolutions.Kernel.Upper.integrableOn_part_iff

#check GlobalResolutions.Kernel.Upper.integral_part
#print axioms GlobalResolutions.Kernel.Upper.integral_part

#check GlobalResolutions.Kernel.Upper.split_length
#print axioms GlobalResolutions.Kernel.Upper.split_length

#check GlobalResolutions.Kernel.Upper.chartOfEq
#print axioms GlobalResolutions.Kernel.Upper.chartOfEq

#check GlobalResolutions.Kernel.Upper.integrableOn_part_of_eq
#print axioms GlobalResolutions.Kernel.Upper.integrableOn_part_of_eq

#check GlobalResolutions.Kernel.Upper.integral_part_of_eq
#print axioms GlobalResolutions.Kernel.Upper.integral_part_of_eq

#check GlobalResolutions.Kernel.Upper.cutIntegral
#print axioms GlobalResolutions.Kernel.Upper.cutIntegral

#check GlobalResolutions.Kernel.Upper.cutIntegral_eq
#print axioms GlobalResolutions.Kernel.Upper.cutIntegral_eq

#check GlobalResolutions.Kernel.Upper.integral_eq_sum_cuts
#print axioms GlobalResolutions.Kernel.Upper.integral_eq_sum_cuts

#check GlobalResolutions.Kernel.TimeShuffle.Raw.upperCut
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.upperCut

#check GlobalResolutions.Kernel.TimeShuffle.Raw.upperCut_eq_integral
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.upperCut_eq_integral

#check GlobalResolutions.Kernel.TimeShuffle.Raw.integrable_upperCut
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.integrable_upperCut

#check GlobalResolutions.Kernel.TimeShuffle.Raw.integral_upper_height
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.integral_upper_height

#check GlobalResolutions.Kernel.TimeShuffle.Raw.integral_smooth_upper_height
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.integral_smooth_upper_height

#check GlobalResolutions.Kernel.TimeShuffle.Raw.tendsto_upperCut
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.tendsto_upperCut

#check GlobalResolutions.Kernel.TimeShuffle.Raw.tendsto_upper_height
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.tendsto_upper_height

#check GlobalResolutions.Kernel.TimeShuffle.Raw.upperCuts
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.upperCuts

#check GlobalResolutions.Kernel.TimeShuffle.Raw.upperTraces_eq_upperCuts
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.upperTraces_eq_upperCuts

#check GlobalResolutions.Kernel.TimeShuffle.Raw.sourceBarSum_eq_inner_add_cuts
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.sourceBarSum_eq_inner_add_cuts

#check GlobalResolutions.Kernel.Upper.joinLinear
#print axioms GlobalResolutions.Kernel.Upper.joinLinear

#check GlobalResolutions.Kernel.Upper.joinLinear_apply
#print axioms GlobalResolutions.Kernel.Upper.joinLinear_apply

#check GlobalResolutions.Kernel.Upper.chartTangent
#print axioms GlobalResolutions.Kernel.Upper.chartTangent

#check GlobalResolutions.Kernel.Upper.chartTangent_apply
#print axioms GlobalResolutions.Kernel.Upper.chartTangent_apply

#check GlobalResolutions.Kernel.Upper.hasFDerivAt_chart
#print axioms GlobalResolutions.Kernel.Upper.hasFDerivAt_chart

#check GlobalResolutions.Kernel.Upper.chartTangent_front_time
#print axioms GlobalResolutions.Kernel.Upper.chartTangent_front_time

#check GlobalResolutions.Kernel.Upper.chartTangent_back_time
#print axioms GlobalResolutions.Kernel.Upper.chartTangent_back_time

#check GlobalResolutions.Kernel.Upper.chartTangent_front_height
#print axioms GlobalResolutions.Kernel.Upper.chartTangent_front_height

#check GlobalResolutions.Kernel.Upper.chartTangent_back_height
#print axioms GlobalResolutions.Kernel.Upper.chartTangent_back_height

#check GlobalResolutions.Kernel.Upper.axes
#print axioms GlobalResolutions.Kernel.Upper.axes

#check GlobalResolutions.Kernel.Upper.rates
#print axioms GlobalResolutions.Kernel.Upper.rates

#check GlobalResolutions.Kernel.Upper.axes_front_time
#print axioms GlobalResolutions.Kernel.Upper.axes_front_time

#check GlobalResolutions.Kernel.Upper.axes_back_time
#print axioms GlobalResolutions.Kernel.Upper.axes_back_time

#check GlobalResolutions.Kernel.Upper.axes_front_height
#print axioms GlobalResolutions.Kernel.Upper.axes_front_height

#check GlobalResolutions.Kernel.Upper.axes_back_height
#print axioms GlobalResolutions.Kernel.Upper.axes_back_height

#check GlobalResolutions.Kernel.Upper.rates_front_time
#print axioms GlobalResolutions.Kernel.Upper.rates_front_time

#check GlobalResolutions.Kernel.Upper.rates_back_time
#print axioms GlobalResolutions.Kernel.Upper.rates_back_time

#check GlobalResolutions.Kernel.Upper.rates_height
#print axioms GlobalResolutions.Kernel.Upper.rates_height

#check GlobalResolutions.Kernel.Upper.prod_rates
#print axioms GlobalResolutions.Kernel.Upper.prod_rates

#check GlobalResolutions.Kernel.TimeShuffle.Raw.ae_heightSample
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.ae_heightSample

#check GlobalResolutions.Kernel.TimeShuffle.Raw.heightSample_front
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.heightSample_front

#check GlobalResolutions.Kernel.TimeShuffle.Raw.heightSample_back
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.heightSample_back

#check GlobalResolutions.Kernel.TimeShuffle.Raw.ae_upper_germs
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.ae_upper_germs

#check GlobalResolutions.Kernel.TimeShuffle.Raw.upperJet
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.upperJet

#check GlobalResolutions.Kernel.TimeShuffle.Raw.blockJets
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.blockJets

#check GlobalResolutions.Kernel.TimeShuffle.Raw.ae_chart_jets
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.ae_chart_jets

#check GlobalResolutions.Kernel.Upper.chartTangent_axes
#print axioms GlobalResolutions.Kernel.Upper.chartTangent_axes

#check GlobalResolutions.Kernel.TimeShuffle.Raw.jetTop_chart
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.jetTop_chart

#check GlobalResolutions.Kernel.TimeShuffle.Raw.blockTop
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.blockTop

#check GlobalResolutions.Kernel.TimeShuffle.Raw.blockTopOfEq
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.blockTopOfEq

#check GlobalResolutions.Kernel.TimeShuffle.Raw.ae_blockTop
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.ae_blockTop

#check GlobalResolutions.Kernel.TimeShuffle.Raw.ae_blockTop_of_eq
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.ae_blockTop_of_eq

#check GlobalResolutions.Kernel.TimeShuffle.Raw.ae_upperCut
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.ae_upperCut

#check GlobalResolutions.Kernel.TimeShuffle.Raw.upperCut_eq_blocks
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.upperCut_eq_blocks

#check GlobalResolutions.Kernel.TimeShuffle.Raw.integrable_upper_blocks
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.integrable_upper_blocks

#check GlobalResolutions.Kernel.TimeShuffle.Raw.integral_upper_blocks
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.integral_upper_blocks

#check GlobalResolutions.Kernel.TimeShuffle.Raw.tendsto_upper_blocks
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.tendsto_upper_blocks

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.Args
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.Args

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.frontDegree
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.frontDegree

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.backDegree
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.backDegree

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.frontArg
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.frontArg

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.backArg
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.backArg

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.argJoin
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.argJoin

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.argJoin_front
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.argJoin_front

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.argJoin_back
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.argJoin_back

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.frontAxis
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.frontAxis

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.backAxis
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.backAxis

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.axisJoin
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.axisJoin

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.axisJoin_front
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.axisJoin_front

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.axisJoin_back
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.axisJoin_back

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.combine
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.combine

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.combine_front
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.combine_front

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.combine_back
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.combine_back

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.combine_injective
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.combine_injective

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.Supported
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.Supported

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.exists_combine
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.exists_combine

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.supported_iff
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.supported_iff

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.sum_combine
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.sum_combine

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.frontAxis_lt_iff
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.frontAxis_lt_iff

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.backAxis_lt_iff
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.backAxis_lt_iff

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.backAxis_lt_frontAxis_iff
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.backAxis_lt_frontAxis_iff

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.combine_increasing_iff
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.combine_increasing_iff

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.combine_crossings
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.combine_crossings

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.combine_inversions
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.combine_inversions

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.combine_weight
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.combine_weight

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.frontForms
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.frontForms

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.backForms
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.backForms

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.axes_front
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.axes_front

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.axes_back
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.axes_back

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.combine_factors
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.combine_factors

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.combine_product
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.combine_product

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.supported_of_product_ne_zero
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.supported_of_product_ne_zero

#check GlobalResolutions.Kernel.TimeShuffle.Raw.blockTop_factor
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.blockTop_factor

#check GlobalResolutions.Kernel.TimeShuffle.Raw.assignment_degree
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.assignment_degree

#check GlobalResolutions.Kernel.TimeShuffle.Raw.topValue_zero_of_degree
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.topValue_zero_of_degree

#check GlobalResolutions.Kernel.TimeShuffle.Raw.integral_topValue_zero_of_degree
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.integral_topValue_zero_of_degree

#check GlobalResolutions.Kernel.TimeShuffle.Raw.degree_of_integral_topValue_ne_zero
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.degree_of_integral_topValue_ne_zero

#check GlobalResolutions.Kernel.TimeShuffle.Raw.topValue_empty
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.topValue_empty

#check GlobalResolutions.Kernel.TimeShuffle.Raw.integral_topValue_empty
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.integral_topValue_empty

#check GlobalResolutions.Kernel.TimeShuffle.Raw.wordIntegral_empty
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.wordIntegral_empty

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.surplus
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.surplus

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.surplus_eq
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.surplus_eq

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.surplus_eq_iff
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.surplus_eq_iff

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.surplus_split
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.surplus_split

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.surplus_front
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.surplus_front

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.suspendedPrefix_eq_front
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.suspendedPrefix_eq_front

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.surplus_front_of_eq
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.surplus_front_of_eq

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.surplus_front_iff_back
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.surplus_front_iff_back

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.degree_front_iff_back
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.degree_front_iff_back

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.product
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.product

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.productOfEq
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.productOfEq

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.productOfEq_rfl
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.productOfEq_rfl

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.degrees_of_product_ne_zero
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.degrees_of_product_ne_zero

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.smooth_front
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.smooth_front

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.smooth_back
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.smooth_back

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.integrable_front
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.integrable_front

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.integrable_back
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.integrable_back

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.integral_pair
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.integral_pair

#check GlobalResolutions.Kernel.TimeShuffle.Raw.integrable_blockTop
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.integrable_blockTop

#check GlobalResolutions.Kernel.TimeShuffle.Raw.integral_blockTop
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.integral_blockTop

#check GlobalResolutions.Kernel.TimeShuffle.Raw.integral_blockTop_of_eq
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.integral_blockTop_of_eq

#check GlobalResolutions.Kernel.TimeShuffle.Raw.upperProduct
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.upperProduct

#check GlobalResolutions.Kernel.TimeShuffle.Raw.upperCut_eq_product
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.upperCut_eq_product

#check GlobalResolutions.Kernel.TimeShuffle.Raw.integral_upper_products
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.integral_upper_products

#check GlobalResolutions.Kernel.TimeShuffle.Raw.tendsto_upper_product
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.tendsto_upper_product

#check GlobalResolutions.Kernel.TimeShuffle.Raw.tendsto_upper_products
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.tendsto_upper_products

#check GlobalResolutions.Kernel.TimeShuffle.Raw.upperCuts_eq_products
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.upperCuts_eq_products

#check GlobalResolutions.Kernel.TimeShuffle.Raw.sourceBarSum_eq_inner_add_products
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.sourceBarSum_eq_inner_add_products

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.prefixSurplus
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.prefixSurplus

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.prefixSurplus_zero
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.prefixSurplus_zero

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.prefixSurplus_end
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.prefixSurplus_end

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.prefixSurplus_val
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.prefixSurplus_val

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.support_of_product_ne_zero
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.support_of_product_ne_zero

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.support_of_productOfEq_ne_zero
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.support_of_productOfEq_ne_zero

#check GlobalResolutions.Kernel.TimeShuffle.Raw.blockTop_zero_of_degree
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.blockTop_zero_of_degree

#check GlobalResolutions.Kernel.TimeShuffle.Raw.upperProduct_support
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.upperProduct_support

#check GlobalResolutions.Kernel.TimeShuffle.Raw.upperProduct_unique_height
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.upperProduct_unique_height

#check GlobalResolutions.Kernel.TimeShuffle.Raw.upperProduct_vertex
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.upperProduct_vertex

#check GlobalResolutions.Kernel.TimeShuffle.Raw.upperProduct_first
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.upperProduct_first

#check GlobalResolutions.Kernel.TimeShuffle.Raw.upperProduct_last
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.upperProduct_last

#check GlobalResolutions.Kernel.TimeShuffle.Raw.upperCut_support
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.upperCut_support

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.empty_front_zero
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.empty_front_zero

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.empty_back_zero
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.empty_back_zero

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.empty_front
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.empty_front

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.empty_back
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.empty_back

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.suspendedPrefix_front
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.suspendedPrefix_front

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.suspendedPrefix_back
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.suspendedPrefix_back

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.wordExponent_split
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.wordExponent_split

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.wordSign_split
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.wordSign_split

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.signed_product
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.signed_product

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.signed_height_product
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.signed_height_product

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.frontEmbedding
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.frontEmbedding

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.backEmbedding
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.backEmbedding

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.frontEmbedding_val
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.frontEmbedding_val

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.backEmbedding_val
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.backEmbedding_val

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.common_vertex
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.common_vertex

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.frontFormsOfEq
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.frontFormsOfEq

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.backFormsOfEq
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.backFormsOfEq

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.surplus_back_cut
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.surplus_back_cut

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.prefixSurplus_nonneg
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.prefixSurplus_nonneg

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.prefixSurplus_le
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.prefixSurplus_le

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.prefixHeight
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.prefixHeight

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.prefixHeight_val
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.prefixHeight_val

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.prefixHeight_zero
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.prefixHeight_zero

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.prefixHeight_last
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.prefixHeight_last

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.prefixHeight_vertex
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.prefixHeight_vertex

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.prefixHeight_suffix
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.prefixHeight_suffix

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.prefixHeight_front
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.prefixHeight_front

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.prefixHeight_back
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.prefixHeight_back

#check GlobalResolutions.Kernel.TimeShuffle.Raw.wordIntegral_degree
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.wordIntegral_degree

#check GlobalResolutions.Kernel.TimeShuffle.Raw.faceProduct
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.faceProduct

#check GlobalResolutions.Kernel.TimeShuffle.Raw.faceProduct_support
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.faceProduct_support

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.signed_productOfEq
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.signed_productOfEq

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.signed_height_productOfEq
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.signed_height_productOfEq

#check GlobalResolutions.Kernel.TimeShuffle.Raw.wordSign_upperProduct
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.wordSign_upperProduct

#check GlobalResolutions.Kernel.TimeShuffle.Raw.signed_upperProduct
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.signed_upperProduct

#check GlobalResolutions.Kernel.TimeShuffle.Raw.signed_upperCut
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.signed_upperCut

#check GlobalResolutions.Kernel.TimeShuffle.Raw.tendsto_signed_upperCut
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.tendsto_signed_upperCut

#check GlobalResolutions.Kernel.TimeShuffle.Raw.heightSum
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.heightSum

#check GlobalResolutions.Kernel.TimeShuffle.Raw.upperCuts_eq_heightSum
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.upperCuts_eq_heightSum

#check GlobalResolutions.Kernel.TimeShuffle.Raw.heightSum_single
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.heightSum_single

#check GlobalResolutions.Kernel.TimeShuffle.Raw.heightSum_at
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.heightSum_at

#check GlobalResolutions.Kernel.TimeShuffle.Raw.heightSum_zero
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.heightSum_zero

#check GlobalResolutions.Kernel.TimeShuffle.Raw.heightSum_prefixHeight
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.heightSum_prefixHeight

#check GlobalResolutions.Kernel.Upper.backFace_omit_first
#print axioms GlobalResolutions.Kernel.Upper.backFace_omit_first

#check GlobalResolutions.Kernel.Upper.frontFace_omit_last
#print axioms GlobalResolutions.Kernel.Upper.frontFace_omit_last

#check GlobalResolutions.Kernel.TimeShuffle.Raw.signed_initial_product
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.signed_initial_product

#check GlobalResolutions.Kernel.TimeShuffle.Raw.signed_final_product
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.signed_final_product

#check GlobalResolutions.Kernel.TimeShuffle.Raw.omittedIntegral
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.omittedIntegral

#check GlobalResolutions.Kernel.TimeShuffle.Raw.fullDifferential
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.fullDifferential

#check GlobalResolutions.Kernel.TimeShuffle.Raw.fullDifferential_eq
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.fullDifferential_eq

#check GlobalResolutions.Kernel.TimeShuffle.Raw.heightSum_initial
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.heightSum_initial

#check GlobalResolutions.Kernel.TimeShuffle.Raw.heightSum_final
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.heightSum_final

#check GlobalResolutions.Kernel.TimeShuffle.Raw.inner_add_upperCuts
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.inner_add_upperCuts

#check GlobalResolutions.Kernel.TimeShuffle.Raw.positiveCup
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.positiveCup

#check GlobalResolutions.Kernel.TimeShuffle.Raw.positiveCup_at
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.positiveCup_at

#check GlobalResolutions.Kernel.TimeShuffle.Raw.positiveCup_outside
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.positiveCup_outside

#check GlobalResolutions.Kernel.TimeShuffle.Raw.positiveCup_prefixHeight
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.positiveCup_prefixHeight

#check GlobalResolutions.Kernel.TimeShuffle.Raw.heightSum_proper
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.heightSum_proper

#check GlobalResolutions.Kernel.TimeShuffle.Raw.positiveCupSum
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.positiveCupSum

#check GlobalResolutions.Kernel.TimeShuffle.Raw.sourceBarSum_words
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.sourceBarSum_words

#check GlobalResolutions.Kernel.TimeShuffle.Raw.inner_add_upperCuts_eq_full
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.inner_add_upperCuts_eq_full

#check GlobalResolutions.Kernel.TimeShuffle.Raw.signed_heightBoundary
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.signed_heightBoundary

#check GlobalResolutions.Kernel.TimeShuffle.Raw.sourceBarSum_eq_endpoints_full_cups
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.sourceBarSum_eq_endpoints_full_cups

#check GlobalResolutions.Kernel.TimeShuffle.Raw.sourceBarSum_eq_full_add_cups
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.sourceBarSum_eq_full_add_cups

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.surplus_raised
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.surplus_raised

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.surplus_merged
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Cut.surplus_merged

#check GlobalResolutions.Kernel.TimeShuffle.Raw.positiveCup_degree
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.positiveCup_degree

#check GlobalResolutions.Kernel.TimeShuffle.Raw.fullDifferential_zero_of_degree
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.fullDifferential_zero_of_degree

#check GlobalResolutions.Kernel.TimeShuffle.Raw.positiveCupSum_zero_of_degree
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.positiveCupSum_zero_of_degree

#check GlobalResolutions.Kernel.TimeShuffle.Raw.sourceBarSum_zero_of_degree
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.sourceBarSum_zero_of_degree

#check GlobalResolutions.Kernel.TimeShuffle.Raw.wordIntegral_zero_of_function
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.wordIntegral_zero_of_function

#check GlobalResolutions.Kernel.TimeShuffle.Raw.faceProduct_zero_of_function
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.faceProduct_zero_of_function

#check GlobalResolutions.Kernel.TimeShuffle.Raw.fullDifferential_zero_of_function
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.fullDifferential_zero_of_function

#check GlobalResolutions.Kernel.TimeShuffle.Raw.positiveCup_zero_of_function
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.positiveCup_zero_of_function

#check GlobalResolutions.Kernel.TimeShuffle.Raw.positiveCupSum_zero_of_function
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.positiveCupSum_zero_of_function

#check GlobalResolutions.Kernel.TimeShuffle.Raw.positiveCupSum_eq
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.positiveCupSum_eq

#check GlobalResolutions.Kernel.TimeShuffle.Raw.positive_bar_equation
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.positive_bar_equation

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Endpoint.arguments
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Endpoint.arguments

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Endpoint.arguments_apply
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Endpoint.arguments_apply

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Endpoint.delete
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Endpoint.delete

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Endpoint.delete_apply
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Endpoint.delete_apply

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Endpoint.delete_increasing_iff
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Endpoint.delete_increasing_iff

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Endpoint.delete_inversions
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Endpoint.delete_inversions

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Endpoint.delete_weight
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Endpoint.delete_weight

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Endpoint.first_exponent
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Endpoint.first_exponent

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Endpoint.last_exponent
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Endpoint.last_exponent

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Endpoint.first_sign
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Endpoint.first_sign

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Endpoint.last_sign
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Endpoint.last_sign

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Endpoint.vertexValue
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Endpoint.vertexValue

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Endpoint.vertexValue_zeroForm
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Endpoint.vertexValue_zeroForm

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Endpoint.vertexValue_positive
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Endpoint.vertexValue_positive

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Endpoint.firstProduct
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Endpoint.firstProduct

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Endpoint.lastProduct
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Endpoint.lastProduct

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Endpoint.firstProduct_zero
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Endpoint.firstProduct_zero

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Endpoint.lastProduct_zero
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Endpoint.lastProduct_zero

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Endpoint.jets
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Endpoint.jets

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Endpoint.jets_first
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Endpoint.jets_first

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Endpoint.jets_last
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Endpoint.jets_last

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Endpoint.jets_first_vertex
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Endpoint.jets_first_vertex

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Endpoint.jets_last_vertex
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Endpoint.jets_last_vertex

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Endpoint.retained_factors
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Endpoint.retained_factors

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Endpoint.empty_factor
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Endpoint.empty_factor

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Endpoint.jetTop_first
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Endpoint.jetTop_first

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Endpoint.jetTop_last
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Endpoint.jetTop_last

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Endpoint.trace_first
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Endpoint.trace_first

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Endpoint.trace_last
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Endpoint.trace_last

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Endpoint.integral_first
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Endpoint.integral_first

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Endpoint.integral_last
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Endpoint.integral_last

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Endpoint.tendsto_first
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Endpoint.tendsto_first

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Endpoint.tendsto_last
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Endpoint.tendsto_last

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Endpoint.signed_first
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Endpoint.signed_first

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Endpoint.signed_last
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Endpoint.signed_last

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Endpoint.tendsto_signed_first
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Endpoint.tendsto_signed_first

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Endpoint.tendsto_signed_last
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Endpoint.tendsto_signed_last

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Endpoint.source_with_vertices
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Endpoint.source_with_vertices

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Endpoint.firstProduct_degree
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Endpoint.firstProduct_degree

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Endpoint.lastProduct_degree
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Endpoint.lastProduct_degree

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Endpoint.unary_products
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Endpoint.unary_products

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Endpoint.cup
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Endpoint.cup

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Endpoint.cup_degree
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Endpoint.cup_degree

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Endpoint.firstProduct_support
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Endpoint.firstProduct_support

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Endpoint.lastProduct_support
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Endpoint.lastProduct_support

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Endpoint.sum_cup
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Endpoint.sum_cup

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Endpoint.cup_first
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Endpoint.cup_first

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Endpoint.cup_positive
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Endpoint.cup_positive

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Endpoint.cup_last
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Endpoint.cup_last

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Endpoint.cup_outside
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Endpoint.cup_outside

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Endpoint.cup_binary
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Endpoint.cup_binary

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Endpoint.firstProduct_zero_of_ne
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Endpoint.firstProduct_zero_of_ne

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Endpoint.lastProduct_zero_of_ne
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Endpoint.lastProduct_zero_of_ne

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Endpoint.source_function
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Endpoint.source_function

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Endpoint.source_interior
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Endpoint.source_interior

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Endpoint.source_two_functions
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Endpoint.source_two_functions

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Scalar.component
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Scalar.component

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Scalar.component_succ
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Scalar.component_succ

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Scalar.component_single
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Scalar.component_single

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Scalar.component_vertex_zero
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Scalar.component_vertex_zero

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Scalar.component_degree
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Scalar.component_degree

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Scalar.splitProduct
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Scalar.splitProduct

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Scalar.cutAt
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Scalar.cutAt

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Scalar.cutAt_support
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Scalar.cutAt_support

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Scalar.whole_pull
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Scalar.whole_pull

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Scalar.vertex_pull
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Scalar.vertex_pull

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Scalar.cutAt_first
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Scalar.cutAt_first

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Scalar.cutAt_last
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Scalar.cutAt_last

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Scalar.cutAt_interior
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Scalar.cutAt_interior

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Scalar.orderedCup
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Scalar.orderedCup

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Scalar.orderedCup_at
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Scalar.orderedCup_at

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Scalar.orderedCup_outside
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Scalar.orderedCup_outside

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Scalar.orderedCup_sum
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Scalar.orderedCup_sum

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Scalar.orderedCup_degree
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Scalar.orderedCup_degree

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Scalar.positiveCup_eq_sum
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Scalar.positiveCup_eq_sum

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Scalar.orderedCup_eq_cup
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Scalar.orderedCup_eq_cup

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Scalar.orderedCup_positive
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Scalar.orderedCup_positive

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Scalar.orderedCup_prefixHeight
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Scalar.orderedCup_prefixHeight

#check GlobalResolutions.Kernel.TimeShuffle.Raw.sourceBarSum_eq_full_add_vertex_cups
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.sourceBarSum_eq_full_add_vertex_cups

#check GlobalResolutions.Kernel.TimeShuffle.Raw.sourceBarSum_eq_full_add_splits
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.sourceBarSum_eq_full_add_splits

#check GlobalResolutions.Kernel.TimeShuffle.Raw.scalar_bar_equation
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.scalar_bar_equation

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Scalar.derived
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Scalar.derived

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Scalar.merged
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Scalar.merged

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Scalar.omissions
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Scalar.omissions

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Scalar.derived_succ
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Scalar.derived_succ

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Scalar.merged_succ
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Scalar.merged_succ

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Scalar.component_zero_of_degree
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Scalar.component_zero_of_degree

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Scalar.component_negative
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Scalar.component_negative

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Scalar.omitted_zero_of_degree
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Scalar.omitted_zero_of_degree

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Scalar.omissions_zero_of_degree
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Scalar.omissions_zero_of_degree

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Scalar.derived_zero_of_degree
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Scalar.derived_zero_of_degree

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Scalar.merged_zero_of_degree
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Scalar.merged_zero_of_degree

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Scalar.orderedCup_zero_of_degree
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Scalar.orderedCup_zero_of_degree

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Scalar.negative_equation_terms
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Scalar.negative_equation_terms

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Scalar.orderedCup_vertex_binary
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Scalar.orderedCup_vertex_binary

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Scalar.component_merged_vertex_binary
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Scalar.component_merged_vertex_binary

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Scalar.component_derived_vertex
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Scalar.component_derived_vertex

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Scalar.orderedCup_vertex_zero
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Scalar.orderedCup_vertex_zero

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Scalar.orderedCup_eq_merged_vertex
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Scalar.orderedCup_eq_merged_vertex

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Scalar.vertex_equation
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Scalar.vertex_equation

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Edge.one
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Edge.one

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Edge.value
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Edge.value

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Edge.factors
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Edge.factors

#check GlobalResolutions.Kernel.Bar.Edge.integral_zero_of_mem
#print axioms GlobalResolutions.Kernel.Bar.Edge.integral_zero_of_mem

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Edge.degree_one_of_ne_zero
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Edge.degree_one_of_ne_zero

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Edge.wordIntegral_eq
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Edge.wordIntegral_eq

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Edge.before
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Edge.before

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Edge.after
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Edge.after

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Edge.replace_list
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Edge.replace_list

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Edge.merged_list
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Edge.merged_list

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Edge.before_succ
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Edge.before_succ

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Edge.after_castSucc
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Edge.after_castSucc

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Edge.before_last
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Edge.before_last

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Edge.after_zero
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Edge.after_zero

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Edge.value_zero
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Edge.value_zero

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Edge.one_zero
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Edge.one_zero

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Edge.continuous_one
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Edge.continuous_one

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Edge.derivative_value
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Edge.derivative_value

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Edge.one_wedge
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Edge.one_wedge

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Edge.factors_differentiated
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Edge.factors_differentiated

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Edge.factors_differentiated_ne
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Edge.factors_differentiated_ne

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Edge.factors_merged
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Edge.factors_merged

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Edge.factors_merged_ne
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Edge.factors_merged_ne

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Edge.upper
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Edge.upper

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Edge.lower
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Edge.lower

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Edge.upper_zero
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Edge.upper_zero

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Edge.lower_last
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Edge.lower_last

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Edge.upper_succ
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Edge.upper_succ

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Edge.lower_castSucc
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Edge.lower_castSucc

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Edge.lower_zero_of_positive
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Edge.lower_zero_of_positive

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Edge.merged_integral
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Edge.merged_integral

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Edge.prefix_step
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Edge.prefix_step

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Edge.signed_merger
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Edge.signed_merger

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Edge.sum_mergers
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Edge.sum_mergers

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Edge.ends
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Edge.ends

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Edge.sum_ends
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Edge.sum_ends

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Scalar.edge_omissions_single
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Scalar.edge_omissions_single

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Scalar.edge_cups
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Scalar.edge_cups

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Scalar.edge_target
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Scalar.edge_target

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Edge.differentiated_integral
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Edge.differentiated_integral

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Edge.slot_boundary
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Edge.slot_boundary

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Edge.source
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Edge.source

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Scalar.component_unary
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Scalar.component_unary

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Scalar.edge_equation
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Scalar.edge_equation

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Scalar.function_edge
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Scalar.function_edge

#check GlobalResolutions.Kernel.TimeShuffle.Raw.Scalar.bar_equation
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.Scalar.bar_equation

#check GlobalResolutions.Kernel.Bar.FunctionWord.integral_factor
#print axioms GlobalResolutions.Kernel.Bar.FunctionWord.integral_factor

#check GlobalResolutions.Kernel.Bar.FunctionWord.split_sign
#print axioms GlobalResolutions.Kernel.Bar.FunctionWord.split_sign

#check GlobalResolutions.Kernel.Bar.FunctionWord.slot
#print axioms GlobalResolutions.Kernel.Bar.FunctionWord.slot

#check GlobalResolutions.Kernel.Bar.FunctionWord.operand_eq
#print axioms GlobalResolutions.Kernel.Bar.FunctionWord.operand_eq

#check GlobalResolutions.Kernel.Bar.FunctionWord.degrees_eq
#print axioms GlobalResolutions.Kernel.Bar.FunctionWord.degrees_eq

#check GlobalResolutions.Kernel.Bar.FunctionWord.changed_word
#print axioms GlobalResolutions.Kernel.Bar.FunctionWord.changed_word

#check GlobalResolutions.Kernel.Bar.FunctionWord.bare_single
#print axioms GlobalResolutions.Kernel.Bar.FunctionWord.bare_single

#check GlobalResolutions.Kernel.Bar.FunctionWord.vertex_factor
#print axioms GlobalResolutions.Kernel.Bar.FunctionWord.vertex_factor

#check GlobalResolutions.Kernel.Bar.FunctionWord.split_faces
#print axioms GlobalResolutions.Kernel.Bar.FunctionWord.split_faces

#check GlobalResolutions.Kernel.Bar.FunctionWord.cut_letters
#print axioms GlobalResolutions.Kernel.Bar.FunctionWord.cut_letters

#check GlobalResolutions.Kernel.Bar.FunctionWord.front_degree
#print axioms GlobalResolutions.Kernel.Bar.FunctionWord.front_degree

#check GlobalResolutions.Kernel.Bar.FunctionWord.first_degree
#print axioms GlobalResolutions.Kernel.Bar.FunctionWord.first_degree

#check GlobalResolutions.Kernel.Bar.FunctionWord.cut_sign
#print axioms GlobalResolutions.Kernel.Bar.FunctionWord.cut_sign

#check GlobalResolutions.Kernel.Bar.Inserted.excess
#print axioms GlobalResolutions.Kernel.Bar.Inserted.excess

#check GlobalResolutions.Kernel.Bar.Inserted.weight
#print axioms GlobalResolutions.Kernel.Bar.Inserted.weight

#check GlobalResolutions.Kernel.Bar.Inserted.crossing
#print axioms GlobalResolutions.Kernel.Bar.Inserted.crossing

#check GlobalResolutions.Kernel.Bar.Inserted.excess_append
#print axioms GlobalResolutions.Kernel.Bar.Inserted.excess_append

#check GlobalResolutions.Kernel.Bar.Inserted.weight_append
#print axioms GlobalResolutions.Kernel.Bar.Inserted.weight_append

#check GlobalResolutions.Kernel.Bar.Inserted.crossing_append
#print axioms GlobalResolutions.Kernel.Bar.Inserted.crossing_append

#check GlobalResolutions.Kernel.Bar.Inserted.cost_sign
#print axioms GlobalResolutions.Kernel.Bar.Inserted.cost_sign

#check GlobalResolutions.Kernel.Bar.Inserted.derivative_sign
#print axioms GlobalResolutions.Kernel.Bar.Inserted.derivative_sign

#check GlobalResolutions.Kernel.Bar.Inserted.merger_sign
#print axioms GlobalResolutions.Kernel.Bar.Inserted.merger_sign

#check GlobalResolutions.Kernel.Bar.Inserted.cut_sign
#print axioms GlobalResolutions.Kernel.Bar.Inserted.cut_sign

#check GlobalResolutions.Kernel.Bar.Inserted.crossing_ofFn
#print axioms GlobalResolutions.Kernel.Bar.Inserted.crossing_ofFn

#check GlobalResolutions.Kernel.Bar.Inserted.crossing_succ
#print axioms GlobalResolutions.Kernel.Bar.Inserted.crossing_succ

#check GlobalResolutions.Kernel.TimeShuffle.Raw.wordIntegral_smul_slot
#print axioms GlobalResolutions.Kernel.TimeShuffle.Raw.wordIntegral_smul_slot

#check GlobalResolutions.Kernel.Bar.Inserted.faceValue
#print axioms GlobalResolutions.Kernel.Bar.Inserted.faceValue

#check GlobalResolutions.Kernel.Bar.Inserted.faceValue_ofFn
#print axioms GlobalResolutions.Kernel.Bar.Inserted.faceValue_ofFn

#check GlobalResolutions.Kernel.Bar.Inserted.scalar
#print axioms GlobalResolutions.Kernel.Bar.Inserted.scalar

#check GlobalResolutions.Kernel.Bar.Inserted.scalar_ofFn
#print axioms GlobalResolutions.Kernel.Bar.Inserted.scalar_ofFn

#check GlobalResolutions.Kernel.Bar.Inserted.table
#print axioms GlobalResolutions.Kernel.Bar.Inserted.table

#check GlobalResolutions.Kernel.Bar.Inserted.raiseLetter
#print axioms GlobalResolutions.Kernel.Bar.Inserted.raiseLetter

#check GlobalResolutions.Kernel.Bar.Inserted.joinLetter
#print axioms GlobalResolutions.Kernel.Bar.Inserted.joinLetter

#check GlobalResolutions.Kernel.Bar.Inserted.first
#print axioms GlobalResolutions.Kernel.Bar.Inserted.first

#check GlobalResolutions.Kernel.Bar.Inserted.second
#print axioms GlobalResolutions.Kernel.Bar.Inserted.second

#check GlobalResolutions.Kernel.Bar.Inserted.raise_bound
#print axioms GlobalResolutions.Kernel.Bar.Inserted.raise_bound

#check GlobalResolutions.Kernel.Bar.Inserted.join_bound
#print axioms GlobalResolutions.Kernel.Bar.Inserted.join_bound

#check GlobalResolutions.Kernel.Bar.Inserted.unary_original
#print axioms GlobalResolutions.Kernel.Bar.Inserted.unary_original

#check GlobalResolutions.Kernel.Bar.Inserted.binary_original
#print axioms GlobalResolutions.Kernel.Bar.Inserted.binary_original

#check GlobalResolutions.Kernel.Bar.Inserted.split_value
#print axioms GlobalResolutions.Kernel.Bar.Inserted.split_value

#check GlobalResolutions.Kernel.Bar.Inserted.faceValue_degree
#print axioms GlobalResolutions.Kernel.Bar.Inserted.faceValue_degree

#check GlobalResolutions.Kernel.Bar.Inserted.weight_take
#print axioms GlobalResolutions.Kernel.Bar.Inserted.weight_take

#check GlobalResolutions.Kernel.Bar.Inserted.excess_take
#print axioms GlobalResolutions.Kernel.Bar.Inserted.excess_take

#check GlobalResolutions.Kernel.Bar.Inserted.suspended_scalar
#print axioms GlobalResolutions.Kernel.Bar.Inserted.suspended_scalar

#check GlobalResolutions.Kernel.Bar.Inserted.chosen
#print axioms GlobalResolutions.Kernel.Bar.Inserted.chosen

#check GlobalResolutions.Kernel.Bar.Inserted.raisedValue
#print axioms GlobalResolutions.Kernel.Bar.Inserted.raisedValue

#check GlobalResolutions.Kernel.Bar.Inserted.mergedValue
#print axioms GlobalResolutions.Kernel.Bar.Inserted.mergedValue

#check GlobalResolutions.Kernel.Bar.Inserted.raisedValue_eq
#print axioms GlobalResolutions.Kernel.Bar.Inserted.raisedValue_eq

#check GlobalResolutions.Kernel.Bar.Inserted.mergedValue_eq
#print axioms GlobalResolutions.Kernel.Bar.Inserted.mergedValue_eq

#check GlobalResolutions.Kernel.Bar.Inserted.raised_sign_apply
#print axioms GlobalResolutions.Kernel.Bar.Inserted.raised_sign_apply

#check GlobalResolutions.Kernel.Bar.Inserted.joined_sign_apply
#print axioms GlobalResolutions.Kernel.Bar.Inserted.joined_sign_apply

#check GlobalResolutions.Kernel.Bar.Inserted.unary_term
#print axioms GlobalResolutions.Kernel.Bar.Inserted.unary_term

#check GlobalResolutions.Kernel.Bar.Inserted.binary_term
#print axioms GlobalResolutions.Kernel.Bar.Inserted.binary_term

#check GlobalResolutions.Kernel.Bar.Inserted.face_expanded
#print axioms GlobalResolutions.Kernel.Bar.Inserted.face_expanded

#check GlobalResolutions.Kernel.Bar.Inserted.fullFace_expanded
#print axioms GlobalResolutions.Kernel.Bar.Inserted.fullFace_expanded

#check GlobalResolutions.Kernel.Bar.Inserted.split_expanded
#print axioms GlobalResolutions.Kernel.Bar.Inserted.split_expanded

#check GlobalResolutions.Kernel.Bar.Inserted.splitValue
#print axioms GlobalResolutions.Kernel.Bar.Inserted.splitValue

#check GlobalResolutions.Kernel.Bar.Inserted.cut_expanded
#print axioms GlobalResolutions.Kernel.Bar.Inserted.cut_expanded

#check GlobalResolutions.Kernel.Bar.Inserted.cuts_expanded
#print axioms GlobalResolutions.Kernel.Bar.Inserted.cuts_expanded

#check GlobalResolutions.Kernel.Bar.Inserted.scalarInput
#print axioms GlobalResolutions.Kernel.Bar.Inserted.scalarInput

#check GlobalResolutions.Kernel.Bar.Inserted.scalarOutput
#print axioms GlobalResolutions.Kernel.Bar.Inserted.scalarOutput

#check GlobalResolutions.Kernel.Bar.Inserted.splitValue_eq
#print axioms GlobalResolutions.Kernel.Bar.Inserted.splitValue_eq

#check GlobalResolutions.Kernel.Bar.Inserted.scalar_equation
#print axioms GlobalResolutions.Kernel.Bar.Inserted.scalar_equation

#check GlobalResolutions.Kernel.Bar.Inserted.input_expanded
#print axioms GlobalResolutions.Kernel.Bar.Inserted.input_expanded

#check GlobalResolutions.Kernel.Bar.Inserted.output_expanded
#print axioms GlobalResolutions.Kernel.Bar.Inserted.output_expanded

#check GlobalResolutions.Kernel.Bar.Inserted.positive_word
#print axioms GlobalResolutions.Kernel.Bar.Inserted.positive_word

#check GlobalResolutions.Kernel.Bar.Inserted.vertex_word
#print axioms GlobalResolutions.Kernel.Bar.Inserted.vertex_word

#check GlobalResolutions.Kernel.Bar.inserted_word
#print axioms GlobalResolutions.Kernel.Bar.inserted_word

#check GlobalResolutions.Kernel.Bar.faceWordIdentities
#print axioms GlobalResolutions.Kernel.Bar.faceWordIdentities

#check GlobalResolutions.Kernel.Bar.groups_eq
#print axioms GlobalResolutions.Kernel.Bar.groups_eq

#check GlobalResolutions.Kernel.Bar.sums_eq
#print axioms GlobalResolutions.Kernel.Bar.sums_eq

#check GlobalResolutions.Kernel.Bar.cochain_equation_of_flat
#print axioms GlobalResolutions.Kernel.Bar.cochain_equation_of_flat

#check GlobalResolutions.Kernel.Bar.simplex_equation_of_flat
#print axioms GlobalResolutions.Kernel.Bar.simplex_equation_of_flat

#check GlobalResolutions.Kernel.Bar.FramedAt.object_mc_of_flat
#print axioms GlobalResolutions.Kernel.Bar.FramedAt.object_mc_of_flat

#check GlobalResolutions.Kernel.Bar.FramedAt.flatTwisting
#print axioms GlobalResolutions.Kernel.Bar.FramedAt.flatTwisting

#check GlobalResolutions.Kernel.Bar.FramedAt.taylor_identity_closed_of_flat
#print axioms GlobalResolutions.Kernel.Bar.FramedAt.taylor_identity_closed_of_flat

#check GlobalResolutions.Kernel.Bar.FramedAt.taylor_equation_of_flat
#print axioms GlobalResolutions.Kernel.Bar.FramedAt.taylor_equation_of_flat

#check GlobalResolutions.Kernel.Bar.FramedAt.taylor_equation_D_of_flat
#print axioms GlobalResolutions.Kernel.Bar.FramedAt.taylor_equation_D_of_flat

#check GlobalResolutions.Kernel.Bar.SmoothSliceAt
#print axioms GlobalResolutions.Kernel.Bar.SmoothSliceAt

#check GlobalResolutions.Kernel.Bar.SmoothSliceAt.freeze
#print axioms GlobalResolutions.Kernel.Bar.SmoothSliceAt.freeze

#check GlobalResolutions.Kernel.Bar.SmoothForms.slice
#print axioms GlobalResolutions.Kernel.Bar.SmoothForms.slice

#check GlobalResolutions.Kernel.Bar.ChartSmooth.slice
#print axioms GlobalResolutions.Kernel.Bar.ChartSmooth.slice

#check GlobalResolutions.Kernel.Bar.faceSeries_family
#print axioms GlobalResolutions.Kernel.Bar.faceSeries_family

#check GlobalResolutions.Kernel.Bar.changeParameter_homDifferential
#print axioms GlobalResolutions.Kernel.Bar.changeParameter_homDifferential

#check GlobalResolutions.Kernel.Bar.Change.replace_family
#print axioms GlobalResolutions.Kernel.Bar.Change.replace_family

#check GlobalResolutions.Kernel.Bar.homCochain_family
#print axioms GlobalResolutions.Kernel.Bar.homCochain_family

#check GlobalResolutions.Kernel.Bar.compositionCochain_family
#print axioms GlobalResolutions.Kernel.Bar.compositionCochain_family

#check GlobalResolutions.Kernel.Bar.frontSeries_family
#print axioms GlobalResolutions.Kernel.Bar.frontSeries_family

#check GlobalResolutions.Kernel.Bar.backSeries_family
#print axioms GlobalResolutions.Kernel.Bar.backSeries_family

#check GlobalResolutions.Kernel.Bar.FramedAt.object_mc_slice
#print axioms GlobalResolutions.Kernel.Bar.FramedAt.object_mc_slice

#check GlobalResolutions.Kernel.Bar.FramedAt.taylor_equation_slice
#print axioms GlobalResolutions.Kernel.Bar.FramedAt.taylor_equation_slice

#check GlobalResolutions.Kernel.Bar.ZeroFormAt.product_right
#print axioms GlobalResolutions.Kernel.Bar.ZeroFormAt.product_right

#check GlobalResolutions.Kernel.Bar.ZeroFormAt.product_left
#print axioms GlobalResolutions.Kernel.Bar.ZeroFormAt.product_left

#check GlobalResolutions.Kernel.Bar.HomClosedAt
#print axioms GlobalResolutions.Kernel.Bar.HomClosedAt

#check GlobalResolutions.Kernel.Bar.faceSeries_zero_input
#print axioms GlobalResolutions.Kernel.Bar.faceSeries_zero_input

#check GlobalResolutions.Kernel.Bar.homCochain_zeroForm
#print axioms GlobalResolutions.Kernel.Bar.homCochain_zeroForm

#check GlobalResolutions.Kernel.Bar.ClosedSlot.atVertices
#print axioms GlobalResolutions.Kernel.Bar.ClosedSlot.atVertices

#check GlobalResolutions.Kernel.Bar.ClosedSlot.faceSeries_unary
#print axioms GlobalResolutions.Kernel.Bar.ClosedSlot.faceSeries_unary

#check GlobalResolutions.Kernel.Bar.ClosedSlot.differential_atVertices
#print axioms GlobalResolutions.Kernel.Bar.ClosedSlot.differential_atVertices

#check GlobalResolutions.Kernel.Bar.ClosedSlot.atVertices_mul
#print axioms GlobalResolutions.Kernel.Bar.ClosedSlot.atVertices_mul

#check GlobalResolutions.Kernel.Bar.ClosedSlot.mul_atVertices
#print axioms GlobalResolutions.Kernel.Bar.ClosedSlot.mul_atVertices

#check GlobalResolutions.Kernel.Bar.ClosedSlot.atVertices_grade
#print axioms GlobalResolutions.Kernel.Bar.ClosedSlot.atVertices_grade

#check GlobalResolutions.Kernel.Bar.ClosedSlot.pairSeries
#print axioms GlobalResolutions.Kernel.Bar.ClosedSlot.pairSeries

#check GlobalResolutions.Kernel.Bar.ClosedSlot.pairSeries_zero
#print axioms GlobalResolutions.Kernel.Bar.ClosedSlot.pairSeries_zero

#check GlobalResolutions.Kernel.Bar.ClosedSlot.composition_source
#print axioms GlobalResolutions.Kernel.Bar.ClosedSlot.composition_source

#check GlobalResolutions.Kernel.Bar.ClosedSlot.composition_target
#print axioms GlobalResolutions.Kernel.Bar.ClosedSlot.composition_target

#check GlobalResolutions.Kernel.Bar.ClosedSlot.composition_interior
#print axioms GlobalResolutions.Kernel.Bar.ClosedSlot.composition_interior

#check GlobalResolutions.Kernel.Bar.ClosedSlot.frontSeries_zero
#print axioms GlobalResolutions.Kernel.Bar.ClosedSlot.frontSeries_zero

#check GlobalResolutions.Kernel.Bar.ClosedSlot.backSeries_zero
#print axioms GlobalResolutions.Kernel.Bar.ClosedSlot.backSeries_zero

#check GlobalResolutions.Kernel.Bar.ClosedSlot.target_exponent
#print axioms GlobalResolutions.Kernel.Bar.ClosedSlot.target_exponent

#check GlobalResolutions.Kernel.Bar.ClosedSlot.properCuts
#print axioms GlobalResolutions.Kernel.Bar.ClosedSlot.properCuts

#check GlobalResolutions.Kernel.Bar.ClosedSlot.properCuts_one
#print axioms GlobalResolutions.Kernel.Bar.ClosedSlot.properCuts_one

#check GlobalResolutions.Kernel.Bar.ClosedSlot.properCuts_source
#print axioms GlobalResolutions.Kernel.Bar.ClosedSlot.properCuts_source

#check GlobalResolutions.Kernel.Bar.ClosedSlot.properCuts_target
#print axioms GlobalResolutions.Kernel.Bar.ClosedSlot.properCuts_target

#check GlobalResolutions.Kernel.Bar.ClosedSlot.properCuts_interior
#print axioms GlobalResolutions.Kernel.Bar.ClosedSlot.properCuts_interior

#check GlobalResolutions.Kernel.Bar.ClosedSlot.back_at_source
#print axioms GlobalResolutions.Kernel.Bar.ClosedSlot.back_at_source

#check GlobalResolutions.Kernel.Bar.ClosedSlot.front_at_target
#print axioms GlobalResolutions.Kernel.Bar.ClosedSlot.front_at_target

#check GlobalResolutions.Kernel.Bar.ClosedSlot.front_at_source
#print axioms GlobalResolutions.Kernel.Bar.ClosedSlot.front_at_source

#check GlobalResolutions.Kernel.Bar.ClosedSlot.back_at_target
#print axioms GlobalResolutions.Kernel.Bar.ClosedSlot.back_at_target

#check GlobalResolutions.Kernel.Bar.ClosedSlot.pairSeries_at
#print axioms GlobalResolutions.Kernel.Bar.ClosedSlot.pairSeries_at

#check GlobalResolutions.Kernel.Bar.FramedAt.closed_unary
#print axioms GlobalResolutions.Kernel.Bar.FramedAt.closed_unary

#check GlobalResolutions.Kernel.Bar.FramedAt.closed_unary_apply
#print axioms GlobalResolutions.Kernel.Bar.FramedAt.closed_unary_apply

#check GlobalResolutions.Kernel.Bar.FramedAt.cuts_eq_compositions
#print axioms GlobalResolutions.Kernel.Bar.FramedAt.cuts_eq_compositions

#check GlobalResolutions.Kernel.Bar.FramedAt.closed_source
#print axioms GlobalResolutions.Kernel.Bar.FramedAt.closed_source

#check GlobalResolutions.Kernel.Bar.FramedAt.closed_target
#print axioms GlobalResolutions.Kernel.Bar.FramedAt.closed_target

#check GlobalResolutions.Kernel.Bar.FramedAt.closed_source_apply
#print axioms GlobalResolutions.Kernel.Bar.FramedAt.closed_source_apply

#check GlobalResolutions.Kernel.Bar.FramedAt.closed_target_apply
#print axioms GlobalResolutions.Kernel.Bar.FramedAt.closed_target_apply

#check GlobalResolutions.Kernel.Bar.FramedAt.closed_interior
#print axioms GlobalResolutions.Kernel.Bar.FramedAt.closed_interior

#check GlobalResolutions.Kernel.Bar.FrameChange.objects
#print axioms GlobalResolutions.Kernel.Bar.FrameChange.objects

#check GlobalResolutions.Kernel.Bar.FrameChange.arrows
#print axioms GlobalResolutions.Kernel.Bar.FrameChange.arrows

#check GlobalResolutions.Kernel.Bar.FrameChange.word
#print axioms GlobalResolutions.Kernel.Bar.FrameChange.word

#check GlobalResolutions.Kernel.Bar.FrameChange.degrees
#print axioms GlobalResolutions.Kernel.Bar.FrameChange.degrees

#check GlobalResolutions.Kernel.Bar.FrameChange.degrees_source
#print axioms GlobalResolutions.Kernel.Bar.FrameChange.degrees_source

#check GlobalResolutions.Kernel.Bar.FrameChange.degrees_target
#print axioms GlobalResolutions.Kernel.Bar.FrameChange.degrees_target

#check GlobalResolutions.Kernel.Bar.FrameChange.word_source
#print axioms GlobalResolutions.Kernel.Bar.FrameChange.word_source

#check GlobalResolutions.Kernel.Bar.FrameChange.word_target
#print axioms GlobalResolutions.Kernel.Bar.FrameChange.word_target

#check GlobalResolutions.Kernel.Bar.FrameChange.word_mark
#print axioms GlobalResolutions.Kernel.Bar.FrameChange.word_mark

#check GlobalResolutions.Kernel.Bar.FrameChange.word_before
#print axioms GlobalResolutions.Kernel.Bar.FrameChange.word_before

#check GlobalResolutions.Kernel.Bar.FrameChange.word_after
#print axioms GlobalResolutions.Kernel.Bar.FrameChange.word_after

#check GlobalResolutions.Kernel.Bar.FrameChange.degrees_mark
#print axioms GlobalResolutions.Kernel.Bar.FrameChange.degrees_mark

#check GlobalResolutions.Kernel.Bar.FrameChange.word_flat
#print axioms GlobalResolutions.Kernel.Bar.FrameChange.word_flat

#check GlobalResolutions.Kernel.Bar.FrameChange.word_smooth
#print axioms GlobalResolutions.Kernel.Bar.FrameChange.word_smooth

#check GlobalResolutions.Kernel.Bar.FrameChange.word_closed
#print axioms GlobalResolutions.Kernel.Bar.FrameChange.word_closed

#check GlobalResolutions.Kernel.Bar.FrameChange.word_framed
#print axioms GlobalResolutions.Kernel.Bar.FrameChange.word_framed

#check GlobalResolutions.Kernel.Bar.FrameChange.pair_step
#print axioms GlobalResolutions.Kernel.Bar.FrameChange.pair_step

#check GlobalResolutions.Kernel.Bar.FrameChange.object_naturality
#print axioms GlobalResolutions.Kernel.Bar.FrameChange.object_naturality

#check GlobalResolutions.Kernel.Bar.FrameChange.taylor_naturality
#print axioms GlobalResolutions.Kernel.Bar.FrameChange.taylor_naturality

#check GlobalResolutions.Kernel.Bar.FrameChange.differential_mem_block
#print axioms GlobalResolutions.Kernel.Bar.FrameChange.differential_mem_block

#check GlobalResolutions.Kernel.Bar.FrameChange.gauge_closed
#print axioms GlobalResolutions.Kernel.Bar.FrameChange.gauge_closed

#check GlobalResolutions.Kernel.Bar.FrameChange.gauge_hom
#print axioms GlobalResolutions.Kernel.Bar.FrameChange.gauge_hom

#check GlobalResolutions.Kernel.Bar.FrameChange.gauge_square
#print axioms GlobalResolutions.Kernel.Bar.FrameChange.gauge_square

#check GlobalResolutions.Kernel.Bar.FrameChange.gauge_object
#print axioms GlobalResolutions.Kernel.Bar.FrameChange.gauge_object

#check GlobalResolutions.Kernel.Bar.FrameChange.gauge_taylor
#print axioms GlobalResolutions.Kernel.Bar.FrameChange.gauge_taylor

#check GlobalResolutions.Kernel.Bar.FrameChange.gauge_object_series
#print axioms GlobalResolutions.Kernel.Bar.FrameChange.gauge_object_series

#check GlobalResolutions.Kernel.Bar.FrameChange.gauge_series
#print axioms GlobalResolutions.Kernel.Bar.FrameChange.gauge_series

#check GlobalResolutions.Kernel.Bar.FramedSlot
#print axioms GlobalResolutions.Kernel.Bar.FramedSlot

#check GlobalResolutions.Kernel.Bar.FramedAt.slot
#print axioms GlobalResolutions.Kernel.Bar.FramedAt.slot

#check GlobalResolutions.Kernel.Bar.FramedSlot.support
#print axioms GlobalResolutions.Kernel.Bar.FramedSlot.support

#check GlobalResolutions.Kernel.Bar.FramedSlot.product
#print axioms GlobalResolutions.Kernel.Bar.FramedSlot.product

#check GlobalResolutions.Kernel.Bar.FramedSlot.differential
#print axioms GlobalResolutions.Kernel.Bar.FramedSlot.differential

#check GlobalResolutions.Kernel.Bar.SmoothSliceAt.congr
#print axioms GlobalResolutions.Kernel.Bar.SmoothSliceAt.congr

#check GlobalResolutions.Kernel.Bar.SmoothSliceAt.differentiableWithinAt
#print axioms GlobalResolutions.Kernel.Bar.SmoothSliceAt.differentiableWithinAt

#check GlobalResolutions.Kernel.Bar.SmoothSliceAt.add
#print axioms GlobalResolutions.Kernel.Bar.SmoothSliceAt.add

#check GlobalResolutions.Kernel.Bar.SmoothSliceAt.product
#print axioms GlobalResolutions.Kernel.Bar.SmoothSliceAt.product

#check GlobalResolutions.Kernel.Bar.SmoothSliceAt.differential
#print axioms GlobalResolutions.Kernel.Bar.SmoothSliceAt.differential

#check GlobalResolutions.Kernel.Bar.wedge_one_left
#print axioms GlobalResolutions.Kernel.Bar.wedge_one_left

#check GlobalResolutions.Kernel.Bar.wedge_one_right
#print axioms GlobalResolutions.Kernel.Bar.wedge_one_right

#check GlobalResolutions.Kernel.Bar.ZeroFormAt.differential_off
#print axioms GlobalResolutions.Kernel.Bar.ZeroFormAt.differential_off

#check GlobalResolutions.Kernel.Bar.ZeroFormAt.product_differential_left
#print axioms GlobalResolutions.Kernel.Bar.ZeroFormAt.product_differential_left

#check GlobalResolutions.Kernel.Bar.ZeroFormAt.product_differential_right
#print axioms GlobalResolutions.Kernel.Bar.ZeroFormAt.product_differential_right

#check GlobalResolutions.Kernel.Bar.differential_product_left
#print axioms GlobalResolutions.Kernel.Bar.differential_product_left

#check GlobalResolutions.Kernel.Bar.differential_product_right
#print axioms GlobalResolutions.Kernel.Bar.differential_product_right

#check GlobalResolutions.Kernel.Bar.FrameChange.transform
#print axioms GlobalResolutions.Kernel.Bar.FrameChange.transform

#check GlobalResolutions.Kernel.Bar.FrameChange.transform_object
#print axioms GlobalResolutions.Kernel.Bar.FrameChange.transform_object

#check GlobalResolutions.Kernel.Bar.FrameChange.transform_arrow
#print axioms GlobalResolutions.Kernel.Bar.FrameChange.transform_arrow

#check GlobalResolutions.Kernel.Bar.FrameChange.gauge_smooth
#print axioms GlobalResolutions.Kernel.Bar.FrameChange.gauge_smooth

#check GlobalResolutions.Kernel.Bar.FrameChange.gauge_framed
#print axioms GlobalResolutions.Kernel.Bar.FrameChange.gauge_framed

#check GlobalResolutions.Kernel.Bar.FrameChange.curvature_mem_block
#print axioms GlobalResolutions.Kernel.Bar.FrameChange.curvature_mem_block

#check GlobalResolutions.Kernel.Bar.FrameChange.differential_twice
#print axioms GlobalResolutions.Kernel.Bar.FrameChange.differential_twice

#check GlobalResolutions.Kernel.Bar.FrameChange.curvature_naturality
#print axioms GlobalResolutions.Kernel.Bar.FrameChange.curvature_naturality

#check GlobalResolutions.Kernel.Bar.FrameChange.gauge_curvature
#print axioms GlobalResolutions.Kernel.Bar.FrameChange.gauge_curvature

#check GlobalResolutions.Kernel.Bar.FrameChange.gauge_flat
#print axioms GlobalResolutions.Kernel.Bar.FrameChange.gauge_flat

#check GlobalResolutions.Kernel.Bar.FrameChange.gauge_object_of_flat
#print axioms GlobalResolutions.Kernel.Bar.FrameChange.gauge_object_of_flat

#check GlobalResolutions.Kernel.Bar.FrameChange.gauge_taylor_of_flat
#print axioms GlobalResolutions.Kernel.Bar.FrameChange.gauge_taylor_of_flat

#check GlobalResolutions.Kernel.Bar.FrameChange.transform_object_series
#print axioms GlobalResolutions.Kernel.Bar.FrameChange.transform_object_series

#check GlobalResolutions.Kernel.Bar.FrameChange.transform_series
#print axioms GlobalResolutions.Kernel.Bar.FrameChange.transform_series

#check GlobalResolutions.Kernel.Bar.ProjectiveFrame.origin_mem
#print axioms GlobalResolutions.Kernel.Bar.ProjectiveFrame.origin_mem

#check GlobalResolutions.Kernel.Bar.ProjectiveFrame.radial_mem
#print axioms GlobalResolutions.Kernel.Bar.ProjectiveFrame.radial_mem

#check GlobalResolutions.Kernel.Bar.ProjectiveFrame.uniform_subdivision
#print axioms GlobalResolutions.Kernel.Bar.ProjectiveFrame.uniform_subdivision

#check GlobalResolutions.Kernel.Bar.ProjectiveFrame.step
#print axioms GlobalResolutions.Kernel.Bar.ProjectiveFrame.step

#check GlobalResolutions.Kernel.Bar.ProjectiveFrame.step_self
#print axioms GlobalResolutions.Kernel.Bar.ProjectiveFrame.step_self

#check GlobalResolutions.Kernel.Bar.ProjectiveFrame.step_mul
#print axioms GlobalResolutions.Kernel.Bar.ProjectiveFrame.step_mul

#check GlobalResolutions.Kernel.Bar.ProjectiveFrame.composite
#print axioms GlobalResolutions.Kernel.Bar.ProjectiveFrame.composite

#check GlobalResolutions.Kernel.Bar.ProjectiveFrame.composite_succ
#print axioms GlobalResolutions.Kernel.Bar.ProjectiveFrame.composite_succ

#check GlobalResolutions.Kernel.Bar.ProjectiveFrame.composite_mul
#print axioms GlobalResolutions.Kernel.Bar.ProjectiveFrame.composite_mul

#check GlobalResolutions.Kernel.Bar.ProjectiveFrame.composite_isUnit
#print axioms GlobalResolutions.Kernel.Bar.ProjectiveFrame.composite_isUnit

#check GlobalResolutions.Kernel.Bar.ProjectiveFrame.eventually_step_isUnit
#print axioms GlobalResolutions.Kernel.Bar.ProjectiveFrame.eventually_step_isUnit

#check GlobalResolutions.Kernel.Bar.ProjectiveFrame.radial
#print axioms GlobalResolutions.Kernel.Bar.ProjectiveFrame.radial

#check GlobalResolutions.Kernel.Bar.ProjectiveFrame.radial_units
#print axioms GlobalResolutions.Kernel.Bar.ProjectiveFrame.radial_units

#check GlobalResolutions.Kernel.Bar.extends_const
#print axioms GlobalResolutions.Kernel.Bar.extends_const

#check GlobalResolutions.Kernel.Bar.Extends.mono
#print axioms GlobalResolutions.Kernel.Bar.Extends.mono

#check GlobalResolutions.Kernel.Bar.Extends.comp
#print axioms GlobalResolutions.Kernel.Bar.Extends.comp

#check GlobalResolutions.Kernel.Bar.Extends.inverse
#print axioms GlobalResolutions.Kernel.Bar.Extends.inverse

#check GlobalResolutions.Kernel.Bar.extends_matrix
#print axioms GlobalResolutions.Kernel.Bar.extends_matrix

#check GlobalResolutions.Kernel.Bar.Extends.entry
#print axioms GlobalResolutions.Kernel.Bar.Extends.entry

#check GlobalResolutions.Kernel.Bar.Extends.matrix_mul
#print axioms GlobalResolutions.Kernel.Bar.Extends.matrix_mul

#check GlobalResolutions.Kernel.Bar.ProjectiveFrame.extends_radial
#print axioms GlobalResolutions.Kernel.Bar.ProjectiveFrame.extends_radial

#check GlobalResolutions.Kernel.Bar.ProjectiveFrame.radial_mul
#print axioms GlobalResolutions.Kernel.Bar.ProjectiveFrame.radial_mul

#check GlobalResolutions.Kernel.Bar.ProjectiveFrame.local_conjugation
#print axioms GlobalResolutions.Kernel.Bar.ProjectiveFrame.local_conjugation

#check GlobalResolutions.Kernel.Bar.ProjectiveFrame.basis_split
#print axioms GlobalResolutions.Kernel.Bar.ProjectiveFrame.basis_split

#check GlobalResolutions.Kernel.Bar.ProjectiveFrame.FrameOn
#print axioms GlobalResolutions.Kernel.Bar.ProjectiveFrame.FrameOn

#check GlobalResolutions.Kernel.Bar.ProjectiveFrame.FrameOn.mono
#print axioms GlobalResolutions.Kernel.Bar.ProjectiveFrame.FrameOn.mono

#check GlobalResolutions.Kernel.Bar.ProjectiveFrame.local_frame
#print axioms GlobalResolutions.Kernel.Bar.ProjectiveFrame.local_frame

#check GlobalResolutions.Kernel.Bar.ProjectiveFrame.local_frame_of_entries
#print axioms GlobalResolutions.Kernel.Bar.ProjectiveFrame.local_frame_of_entries

#check GlobalResolutions.Kernel.Bar.ProjectiveFrame.FrameOn.transition_self
#print axioms GlobalResolutions.Kernel.Bar.ProjectiveFrame.FrameOn.transition_self

#check GlobalResolutions.Kernel.Bar.ProjectiveFrame.FrameOn.transition_extends
#print axioms GlobalResolutions.Kernel.Bar.ProjectiveFrame.FrameOn.transition_extends

#check GlobalResolutions.Kernel.Bar.ProjectiveFrame.FrameOn.columns_transition
#print axioms GlobalResolutions.Kernel.Bar.ProjectiveFrame.FrameOn.columns_transition

#check GlobalResolutions.Kernel.Bar.ProjectiveFrame.FrameOn.transition_rows
#print axioms GlobalResolutions.Kernel.Bar.ProjectiveFrame.FrameOn.transition_rows

#check GlobalResolutions.Kernel.Bar.ProjectiveFrame.FrameOn.transition_cocycle
#print axioms GlobalResolutions.Kernel.Bar.ProjectiveFrame.FrameOn.transition_cocycle

#check GlobalResolutions.Kernel.Bar.ProjectiveFrame.FrameOn.transition_inverse
#print axioms GlobalResolutions.Kernel.Bar.ProjectiveFrame.FrameOn.transition_inverse

#check GlobalResolutions.Kernel.Bar.ProjectiveFrame.projection
#print axioms GlobalResolutions.Kernel.Bar.ProjectiveFrame.projection

#check GlobalResolutions.Kernel.Bar.ProjectiveFrame.projection_mul
#print axioms GlobalResolutions.Kernel.Bar.ProjectiveFrame.projection_mul

#check GlobalResolutions.Kernel.Bar.ProjectiveFrame.fiber_split
#print axioms GlobalResolutions.Kernel.Bar.ProjectiveFrame.fiber_split

#check GlobalResolutions.Kernel.Bar.ProjectiveFrame.fiber_coordinates
#print axioms GlobalResolutions.Kernel.Bar.ProjectiveFrame.fiber_coordinates

#check GlobalResolutions.Kernel.Bar.ProjectiveFrame.fiber_coordinates_symm
#print axioms GlobalResolutions.Kernel.Bar.ProjectiveFrame.fiber_coordinates_symm

#check GlobalResolutions.Kernel.Bar.ProjectiveFrame.inFrames
#print axioms GlobalResolutions.Kernel.Bar.ProjectiveFrame.inFrames

#check GlobalResolutions.Kernel.Bar.ProjectiveFrame.extends_inFrames
#print axioms GlobalResolutions.Kernel.Bar.ProjectiveFrame.extends_inFrames

#check GlobalResolutions.Kernel.Bar.ProjectiveFrame.inFrames_id
#print axioms GlobalResolutions.Kernel.Bar.ProjectiveFrame.inFrames_id

#check GlobalResolutions.Kernel.Bar.ProjectiveFrame.inFrames_comp
#print axioms GlobalResolutions.Kernel.Bar.ProjectiveFrame.inFrames_comp

#check GlobalResolutions.Kernel.Bar.ProjectiveFrame.inFrames_inverse
#print axioms GlobalResolutions.Kernel.Bar.ProjectiveFrame.inFrames_inverse

#check GlobalResolutions.Kernel.Bar.ProjectiveFrame.inFrames_apply
#print axioms GlobalResolutions.Kernel.Bar.ProjectiveFrame.inFrames_apply

#check GlobalResolutions.Kernel.Bar.ProjectiveFrame.CoordinatesOn
#print axioms GlobalResolutions.Kernel.Bar.ProjectiveFrame.CoordinatesOn

#check GlobalResolutions.Kernel.Bar.ProjectiveFrame.CoordinatesOn.mono
#print axioms GlobalResolutions.Kernel.Bar.ProjectiveFrame.CoordinatesOn.mono

#check GlobalResolutions.Kernel.Bar.ProjectiveFrame.coordinates_of_frame
#print axioms GlobalResolutions.Kernel.Bar.ProjectiveFrame.coordinates_of_frame

#check GlobalResolutions.Kernel.Bar.ProjectiveFrame.local_frame_of_split
#print axioms GlobalResolutions.Kernel.Bar.ProjectiveFrame.local_frame_of_split

#check GlobalResolutions.Kernel.Bar.ProjectiveFrame.local_coordinates
#print axioms GlobalResolutions.Kernel.Bar.ProjectiveFrame.local_coordinates

#check GlobalResolutions.Kernel.Bar.ProjectiveFrame.local_coordinates_family
#print axioms GlobalResolutions.Kernel.Bar.ProjectiveFrame.local_coordinates_family

#check GlobalResolutions.Kernel.Bar.ProjectiveFrame.FrameOn.comp
#print axioms GlobalResolutions.Kernel.Bar.ProjectiveFrame.FrameOn.comp

#check GlobalResolutions.Kernel.Bar.ProjectiveFrame.CoordinatesOn.comp
#print axioms GlobalResolutions.Kernel.Bar.ProjectiveFrame.CoordinatesOn.comp

#check GlobalResolutions.Kernel.Bar.ProjectiveFrame.CoordinatesOn.face
#print axioms GlobalResolutions.Kernel.Bar.ProjectiveFrame.CoordinatesOn.face

#check GlobalResolutions.Kernel.Bar.ProjectiveFrame.extends_evaluation
#print axioms GlobalResolutions.Kernel.Bar.ProjectiveFrame.extends_evaluation

#check GlobalResolutions.Kernel.Bar.ProjectiveFrame.smooth_local_coordinates
#print axioms GlobalResolutions.Kernel.Bar.ProjectiveFrame.smooth_local_coordinates

#check GlobalResolutions.Kernel.Bar.FrameChange.function_slot
#print axioms GlobalResolutions.Kernel.Bar.FrameChange.function_slot

#check GlobalResolutions.Kernel.Bar.FrameChange.PreservesImage
#print axioms GlobalResolutions.Kernel.Bar.FrameChange.PreservesImage

#check GlobalResolutions.Kernel.Bar.FrameChange.FlatOnImage
#print axioms GlobalResolutions.Kernel.Bar.FrameChange.FlatOnImage

#check GlobalResolutions.Kernel.Bar.FrameChange.flatOnImage_of_flat
#print axioms GlobalResolutions.Kernel.Bar.FrameChange.flatOnImage_of_flat

#check GlobalResolutions.Kernel.Bar.FrameChange.BlockFunction
#print axioms GlobalResolutions.Kernel.Bar.FrameChange.BlockFunction

#check GlobalResolutions.Kernel.Bar.FrameChange.ImageFrame
#print axioms GlobalResolutions.Kernel.Bar.FrameChange.ImageFrame

#check GlobalResolutions.Kernel.Bar.FrameChange.BlockFunction.slot
#print axioms GlobalResolutions.Kernel.Bar.FrameChange.BlockFunction.slot

#check GlobalResolutions.Kernel.Bar.FrameChange.BlockFunction.mem_block
#print axioms GlobalResolutions.Kernel.Bar.FrameChange.BlockFunction.mem_block

#check GlobalResolutions.Kernel.Bar.FrameChange.BlockFunction.product
#print axioms GlobalResolutions.Kernel.Bar.FrameChange.BlockFunction.product

#check GlobalResolutions.Kernel.Bar.FrameChange.ImageFrame.columns_rows_columns
#print axioms GlobalResolutions.Kernel.Bar.FrameChange.ImageFrame.columns_rows_columns

#check GlobalResolutions.Kernel.Bar.FrameChange.ImageFrame.image_columns
#print axioms GlobalResolutions.Kernel.Bar.FrameChange.ImageFrame.image_columns

#check GlobalResolutions.Kernel.Bar.FrameChange.ImageFrame.rows_image
#print axioms GlobalResolutions.Kernel.Bar.FrameChange.ImageFrame.rows_image

#check GlobalResolutions.Kernel.Bar.FrameChange.ImageFrame.image_idem
#print axioms GlobalResolutions.Kernel.Bar.FrameChange.ImageFrame.image_idem

#check GlobalResolutions.Kernel.Bar.FrameChange.transition
#print axioms GlobalResolutions.Kernel.Bar.FrameChange.transition

#check GlobalResolutions.Kernel.Bar.FrameChange.ImageFrame.transition_apply
#print axioms GlobalResolutions.Kernel.Bar.FrameChange.ImageFrame.transition_apply

#check GlobalResolutions.Kernel.Bar.FrameChange.ImageFrame.transition_function
#print axioms GlobalResolutions.Kernel.Bar.FrameChange.ImageFrame.transition_function

#check GlobalResolutions.Kernel.Bar.FrameChange.ImageFrame.columns_transition
#print axioms GlobalResolutions.Kernel.Bar.FrameChange.ImageFrame.columns_transition

#check GlobalResolutions.Kernel.Bar.FrameChange.ImageFrame.rows_transition
#print axioms GlobalResolutions.Kernel.Bar.FrameChange.ImageFrame.rows_transition

#check GlobalResolutions.Kernel.Bar.FrameChange.ImageFrame.transition_cocycle
#print axioms GlobalResolutions.Kernel.Bar.FrameChange.ImageFrame.transition_cocycle

#check GlobalResolutions.Kernel.Bar.FrameChange.ImageFrame.transition_inverse
#print axioms GlobalResolutions.Kernel.Bar.FrameChange.ImageFrame.transition_inverse

#check GlobalResolutions.Kernel.Bar.FrameChange.differential_factor
#print axioms GlobalResolutions.Kernel.Bar.FrameChange.differential_factor

#check GlobalResolutions.Kernel.Bar.FrameChange.image_columns_closed
#print axioms GlobalResolutions.Kernel.Bar.FrameChange.image_columns_closed

#check GlobalResolutions.Kernel.Bar.FrameChange.image_change_object
#print axioms GlobalResolutions.Kernel.Bar.FrameChange.image_change_object

#check GlobalResolutions.Kernel.Bar.FrameChange.ImageFrame.projection_smooth
#print axioms GlobalResolutions.Kernel.Bar.FrameChange.ImageFrame.projection_smooth

#check GlobalResolutions.Kernel.Bar.FrameChange.ImageFrame.smooth
#print axioms GlobalResolutions.Kernel.Bar.FrameChange.ImageFrame.smooth

#check GlobalResolutions.Kernel.Bar.FrameChange.ImageFrame.framed
#print axioms GlobalResolutions.Kernel.Bar.FrameChange.ImageFrame.framed

#check GlobalResolutions.Kernel.Bar.FrameChange.ImageFrame.closed
#print axioms GlobalResolutions.Kernel.Bar.FrameChange.ImageFrame.closed

#check GlobalResolutions.Kernel.Bar.FrameChange.ImageFrame.curvature_eq
#print axioms GlobalResolutions.Kernel.Bar.FrameChange.ImageFrame.curvature_eq

#check GlobalResolutions.Kernel.Bar.FrameChange.ImageFrame.flat
#print axioms GlobalResolutions.Kernel.Bar.FrameChange.ImageFrame.flat

#check GlobalResolutions.Kernel.Bar.FrameChange.ImageFrame.preserves_of_closed
#print axioms GlobalResolutions.Kernel.Bar.FrameChange.ImageFrame.preserves_of_closed

#check GlobalResolutions.Kernel.Bar.FrameChange.ImageFrame.preserves_iff
#print axioms GlobalResolutions.Kernel.Bar.FrameChange.ImageFrame.preserves_iff

#check GlobalResolutions.Kernel.Bar.FrameChange.ImageFrame.curvature_on_image
#print axioms GlobalResolutions.Kernel.Bar.FrameChange.ImageFrame.curvature_on_image

#check GlobalResolutions.Kernel.Bar.FrameChange.ImageFrame.flat_iff
#print axioms GlobalResolutions.Kernel.Bar.FrameChange.ImageFrame.flat_iff

#check GlobalResolutions.Kernel.Bar.FrameChange.ImageFrame.change_object
#print axioms GlobalResolutions.Kernel.Bar.FrameChange.ImageFrame.change_object

#check GlobalResolutions.Kernel.Bar.FrameChange.ImageFrame.change_arrow
#print axioms GlobalResolutions.Kernel.Bar.FrameChange.ImageFrame.change_arrow

#check GlobalResolutions.Kernel.Bar.FrameChange.ImageFrame.object_gauge
#print axioms GlobalResolutions.Kernel.Bar.FrameChange.ImageFrame.object_gauge

#check GlobalResolutions.Kernel.Bar.FrameChange.ImageFrame.taylor_gauge
#print axioms GlobalResolutions.Kernel.Bar.FrameChange.ImageFrame.taylor_gauge

#check GlobalResolutions.Kernel.Bar.FrameChange.ImageFrame.supported
#print axioms GlobalResolutions.Kernel.Bar.FrameChange.ImageFrame.supported

#check GlobalResolutions.Kernel.Bar.FrameChange.ImageFrame.cancel_endpoints
#print axioms GlobalResolutions.Kernel.Bar.FrameChange.ImageFrame.cancel_endpoints

#check GlobalResolutions.Kernel.Bar.FrameChange.ImageFrame.object_eq
#print axioms GlobalResolutions.Kernel.Bar.FrameChange.ImageFrame.object_eq

#check GlobalResolutions.Kernel.Bar.FrameChange.ImageFrame.taylor_eq
#print axioms GlobalResolutions.Kernel.Bar.FrameChange.ImageFrame.taylor_eq

#check GlobalResolutions.Kernel.Bar.FrameChange.ImageFrame.object_series_eq
#print axioms GlobalResolutions.Kernel.Bar.FrameChange.ImageFrame.object_series_eq

#check GlobalResolutions.Kernel.Bar.FrameChange.ImageFrame.series_eq
#print axioms GlobalResolutions.Kernel.Bar.FrameChange.ImageFrame.series_eq

#check GlobalResolutions.Kernel.Bar.FrameChange.ImageFrame.imageMap
#print axioms GlobalResolutions.Kernel.Bar.FrameChange.ImageFrame.imageMap

#check GlobalResolutions.Kernel.Bar.FrameChange.ImageFrame.imageMap_apply
#print axioms GlobalResolutions.Kernel.Bar.FrameChange.ImageFrame.imageMap_apply

#check GlobalResolutions.Kernel.Bar.FrameChange.ImageFrame.imageMap_id
#print axioms GlobalResolutions.Kernel.Bar.FrameChange.ImageFrame.imageMap_id

#check GlobalResolutions.Kernel.Bar.FrameChange.ImageFrame.imageMap_comp
#print axioms GlobalResolutions.Kernel.Bar.FrameChange.ImageFrame.imageMap_comp

#check GlobalResolutions.Kernel.Bar.FrameChange.ImageFrame.imageMap_congr
#print axioms GlobalResolutions.Kernel.Bar.FrameChange.ImageFrame.imageMap_congr

#check GlobalResolutions.Kernel.Bar.FrameChange.ImageFrame.object_map_eq
#print axioms GlobalResolutions.Kernel.Bar.FrameChange.ImageFrame.object_map_eq

#check GlobalResolutions.Kernel.Bar.FrameChange.ImageFrame.taylor_map_eq
#print axioms GlobalResolutions.Kernel.Bar.FrameChange.ImageFrame.taylor_map_eq

#check GlobalResolutions.Kernel.Bar.ProjectiveFrame.inclusion
#print axioms GlobalResolutions.Kernel.Bar.ProjectiveFrame.inclusion

#check GlobalResolutions.Kernel.Bar.ProjectiveFrame.transpose_inclusion_mul
#print axioms GlobalResolutions.Kernel.Bar.ProjectiveFrame.transpose_inclusion_mul

#check GlobalResolutions.Kernel.Bar.ProjectiveFrame.inclusion_mulVec
#print axioms GlobalResolutions.Kernel.Bar.ProjectiveFrame.inclusion_mulVec

#check GlobalResolutions.Kernel.Bar.ProjectiveFrame.pad
#print axioms GlobalResolutions.Kernel.Bar.ProjectiveFrame.pad

#check GlobalResolutions.Kernel.Bar.ProjectiveFrame.pad_apply
#print axioms GlobalResolutions.Kernel.Bar.ProjectiveFrame.pad_apply

#check GlobalResolutions.Kernel.Bar.ProjectiveFrame.pad_support
#print axioms GlobalResolutions.Kernel.Bar.ProjectiveFrame.pad_support

#check GlobalResolutions.Kernel.Bar.ProjectiveFrame.pad_one
#print axioms GlobalResolutions.Kernel.Bar.ProjectiveFrame.pad_one

#check GlobalResolutions.Kernel.Bar.ProjectiveFrame.pad_mul
#print axioms GlobalResolutions.Kernel.Bar.ProjectiveFrame.pad_mul

#check GlobalResolutions.Kernel.Bar.ProjectiveFrame.extends_pad
#print axioms GlobalResolutions.Kernel.Bar.ProjectiveFrame.extends_pad

#check GlobalResolutions.Kernel.Bar.ProjectiveFrame.GradedIndex
#print axioms GlobalResolutions.Kernel.Bar.ProjectiveFrame.GradedIndex

#check GlobalResolutions.Kernel.Bar.ProjectiveFrame.GradedIndex.freeLabel
#print axioms GlobalResolutions.Kernel.Bar.ProjectiveFrame.GradedIndex.freeLabel

#check GlobalResolutions.Kernel.Bar.ProjectiveFrame.GradedIndex.frameLabel
#print axioms GlobalResolutions.Kernel.Bar.ProjectiveFrame.GradedIndex.frameLabel

#check GlobalResolutions.Kernel.Bar.ProjectiveFrame.GradedIndex.free
#print axioms GlobalResolutions.Kernel.Bar.ProjectiveFrame.GradedIndex.free

#check GlobalResolutions.Kernel.Bar.ProjectiveFrame.GradedIndex.frame
#print axioms GlobalResolutions.Kernel.Bar.ProjectiveFrame.GradedIndex.frame

#check GlobalResolutions.Kernel.Bar.ProjectiveFrame.GradedIndex.obj
#print axioms GlobalResolutions.Kernel.Bar.ProjectiveFrame.GradedIndex.obj

#check GlobalResolutions.Kernel.Bar.ProjectiveFrame.GradedIndex.grade
#print axioms GlobalResolutions.Kernel.Bar.ProjectiveFrame.GradedIndex.grade

#check GlobalResolutions.Kernel.Bar.ProjectiveFrame.GradedIndex.labels_ne
#print axioms GlobalResolutions.Kernel.Bar.ProjectiveFrame.GradedIndex.labels_ne

#check GlobalResolutions.Kernel.Bar.ProjectiveFrame.GradedIndex.obj_free_iff
#print axioms GlobalResolutions.Kernel.Bar.ProjectiveFrame.GradedIndex.obj_free_iff

#check GlobalResolutions.Kernel.Bar.ProjectiveFrame.GradedIndex.obj_frame_iff
#print axioms GlobalResolutions.Kernel.Bar.ProjectiveFrame.GradedIndex.obj_frame_iff

#check GlobalResolutions.Kernel.Bar.ProjectiveFrame.gradedBlock
#print axioms GlobalResolutions.Kernel.Bar.ProjectiveFrame.gradedBlock

#check GlobalResolutions.Kernel.Bar.ProjectiveFrame.gradedBlock_apply
#print axioms GlobalResolutions.Kernel.Bar.ProjectiveFrame.gradedBlock_apply

#check GlobalResolutions.Kernel.Bar.ProjectiveFrame.gradedBlock_support
#print axioms GlobalResolutions.Kernel.Bar.ProjectiveFrame.gradedBlock_support

#check GlobalResolutions.Kernel.Bar.ProjectiveFrame.gradedBlock_mul
#print axioms GlobalResolutions.Kernel.Bar.ProjectiveFrame.gradedBlock_mul

#check GlobalResolutions.Kernel.Bar.ProjectiveFrame.gradedBlock_one
#print axioms GlobalResolutions.Kernel.Bar.ProjectiveFrame.gradedBlock_one

#check GlobalResolutions.Kernel.Bar.ProjectiveFrame.extends_gradedBlock
#print axioms GlobalResolutions.Kernel.Bar.ProjectiveFrame.extends_gradedBlock

#check GlobalResolutions.Kernel.Bar.ProjectiveFrame.GradedFrame
#print axioms GlobalResolutions.Kernel.Bar.ProjectiveFrame.GradedFrame

#check GlobalResolutions.Kernel.Bar.ProjectiveFrame.GradedFrame.restrict
#print axioms GlobalResolutions.Kernel.Bar.ProjectiveFrame.GradedFrame.restrict

#check GlobalResolutions.Kernel.Bar.ProjectiveFrame.GradedFrame.pullback
#print axioms GlobalResolutions.Kernel.Bar.ProjectiveFrame.GradedFrame.pullback

#check GlobalResolutions.Kernel.Bar.ProjectiveFrame.GradedFrame.ranks
#print axioms GlobalResolutions.Kernel.Bar.ProjectiveFrame.GradedFrame.ranks

#check GlobalResolutions.Kernel.Bar.ProjectiveFrame.local_graded_frame
#print axioms GlobalResolutions.Kernel.Bar.ProjectiveFrame.local_graded_frame

#check GlobalResolutions.Kernel.Bar.ProjectiveFrame.gradedProjection
#print axioms GlobalResolutions.Kernel.Bar.ProjectiveFrame.gradedProjection

#check GlobalResolutions.Kernel.Bar.ProjectiveFrame.GradedFrame.columns
#print axioms GlobalResolutions.Kernel.Bar.ProjectiveFrame.GradedFrame.columns

#check GlobalResolutions.Kernel.Bar.ProjectiveFrame.GradedFrame.rows
#print axioms GlobalResolutions.Kernel.Bar.ProjectiveFrame.GradedFrame.rows

#check GlobalResolutions.Kernel.Bar.ProjectiveFrame.GradedFrame.extends_columns
#print axioms GlobalResolutions.Kernel.Bar.ProjectiveFrame.GradedFrame.extends_columns

#check GlobalResolutions.Kernel.Bar.ProjectiveFrame.GradedFrame.extends_rows
#print axioms GlobalResolutions.Kernel.Bar.ProjectiveFrame.GradedFrame.extends_rows

#check GlobalResolutions.Kernel.Bar.ProjectiveFrame.GradedFrame.columns_rows
#print axioms GlobalResolutions.Kernel.Bar.ProjectiveFrame.GradedFrame.columns_rows

#check GlobalResolutions.Kernel.Bar.ProjectiveFrame.GradedFrame.rows_columns
#print axioms GlobalResolutions.Kernel.Bar.ProjectiveFrame.GradedFrame.rows_columns

#check GlobalResolutions.Kernel.Bar.ProjectiveFrame.GradedFrame.extends_projection
#print axioms GlobalResolutions.Kernel.Bar.ProjectiveFrame.GradedFrame.extends_projection

#check GlobalResolutions.Kernel.Bar.ProjectiveFrame.asForm
#print axioms GlobalResolutions.Kernel.Bar.ProjectiveFrame.asForm

#check GlobalResolutions.Kernel.Bar.ProjectiveFrame.asForm_zero
#print axioms GlobalResolutions.Kernel.Bar.ProjectiveFrame.asForm_zero

#check GlobalResolutions.Kernel.Bar.ProjectiveFrame.asForm_of_ne
#print axioms GlobalResolutions.Kernel.Bar.ProjectiveFrame.asForm_of_ne

#check GlobalResolutions.Kernel.Bar.ProjectiveFrame.asForm_injective
#print axioms GlobalResolutions.Kernel.Bar.ProjectiveFrame.asForm_injective

#check GlobalResolutions.Kernel.Bar.ProjectiveFrame.pull_asForm
#print axioms GlobalResolutions.Kernel.Bar.ProjectiveFrame.pull_asForm

#check GlobalResolutions.Kernel.Bar.ProjectiveFrame.smoothForms_asForm
#print axioms GlobalResolutions.Kernel.Bar.ProjectiveFrame.smoothForms_asForm

#check GlobalResolutions.Kernel.Bar.ProjectiveFrame.asForm_const
#print axioms GlobalResolutions.Kernel.Bar.ProjectiveFrame.asForm_const

#check GlobalResolutions.Kernel.Bar.ProjectiveFrame.asForm_zeroFormAt
#print axioms GlobalResolutions.Kernel.Bar.ProjectiveFrame.asForm_zeroFormAt

#check GlobalResolutions.Kernel.Bar.ProjectiveFrame.changeParameter_asForm
#print axioms GlobalResolutions.Kernel.Bar.ProjectiveFrame.changeParameter_asForm

#check GlobalResolutions.Kernel.Bar.ProjectiveFrame.blockFunction_asForm
#print axioms GlobalResolutions.Kernel.Bar.ProjectiveFrame.blockFunction_asForm

#check GlobalResolutions.Kernel.Bar.ProjectiveFrame.GradedFrame.smooth_columns
#print axioms GlobalResolutions.Kernel.Bar.ProjectiveFrame.GradedFrame.smooth_columns

#check GlobalResolutions.Kernel.Bar.ProjectiveFrame.GradedFrame.smooth_rows
#print axioms GlobalResolutions.Kernel.Bar.ProjectiveFrame.GradedFrame.smooth_rows

#check GlobalResolutions.Kernel.Bar.ProjectiveFrame.GradedFrame.smooth_projection
#print axioms GlobalResolutions.Kernel.Bar.ProjectiveFrame.GradedFrame.smooth_projection

#check GlobalResolutions.Kernel.Bar.ProjectiveFrame.GradedFrame.projection_function
#print axioms GlobalResolutions.Kernel.Bar.ProjectiveFrame.GradedFrame.projection_function

#check GlobalResolutions.Kernel.Bar.ProjectiveFrame.GradedFrame.imageFrame
#print axioms GlobalResolutions.Kernel.Bar.ProjectiveFrame.GradedFrame.imageFrame

#check GlobalResolutions.Kernel.Bar.ProjectiveFrame.graded_fiber_split
#print axioms GlobalResolutions.Kernel.Bar.ProjectiveFrame.graded_fiber_split

#check GlobalResolutions.Kernel.Bar.ProjectiveFrame.tensor_range
#print axioms GlobalResolutions.Kernel.Bar.ProjectiveFrame.tensor_range

#check GlobalResolutions.Kernel.Bar.ProjectiveFrame.tensor_sum_range
#print axioms GlobalResolutions.Kernel.Bar.ProjectiveFrame.tensor_sum_range

#check GlobalResolutions.Kernel.Bar.ProjectiveFrame.GradedSplit
#print axioms GlobalResolutions.Kernel.Bar.ProjectiveFrame.GradedSplit

#check GlobalResolutions.Kernel.Bar.ProjectiveFrame.GradedSplit.exists_split
#print axioms GlobalResolutions.Kernel.Bar.ProjectiveFrame.GradedSplit.exists_split

#check GlobalResolutions.Kernel.Bar.ProjectiveFrame.GradedSplit.evaluated
#print axioms GlobalResolutions.Kernel.Bar.ProjectiveFrame.GradedSplit.evaluated

#check GlobalResolutions.Kernel.Bar.ProjectiveFrame.GradedSplit.evaluated_mul
#print axioms GlobalResolutions.Kernel.Bar.ProjectiveFrame.GradedSplit.evaluated_mul

#check GlobalResolutions.Kernel.Bar.ProjectiveFrame.GradedSplit.extends_evaluated
#print axioms GlobalResolutions.Kernel.Bar.ProjectiveFrame.GradedSplit.extends_evaluated

#check GlobalResolutions.Kernel.Bar.ProjectiveFrame.GradedSplit.local_frames
#print axioms GlobalResolutions.Kernel.Bar.ProjectiveFrame.GradedSplit.local_frames

#check GlobalResolutions.Kernel.Bar.ProjectiveFrame.smooth_graded_frames
#print axioms GlobalResolutions.Kernel.Bar.ProjectiveFrame.smooth_graded_frames

#check GlobalResolutions.Kernel.Bar.ProjectiveFrame.GradedSplit.fiberEquiv
#print axioms GlobalResolutions.Kernel.Bar.ProjectiveFrame.GradedSplit.fiberEquiv

#check GlobalResolutions.Kernel.Bar.ProjectiveFrame.GradedSplit.fiberEquiv_lof
#print axioms GlobalResolutions.Kernel.Bar.ProjectiveFrame.GradedSplit.fiberEquiv_lof

#check GlobalResolutions.Kernel.Bar.ProjectiveFrame.GradedSplit.fiberEquiv_entry
#print axioms GlobalResolutions.Kernel.Bar.ProjectiveFrame.GradedSplit.fiberEquiv_entry

#check GlobalResolutions.Kernel.Bar.ProjectiveFrame.GradedSplit.fiberEquiv_support
#print axioms GlobalResolutions.Kernel.Bar.ProjectiveFrame.GradedSplit.fiberEquiv_support

#check GlobalResolutions.Kernel.Bar.ProjectiveFrame.EvaluatedFiber
#print axioms GlobalResolutions.Kernel.Bar.ProjectiveFrame.EvaluatedFiber

#check GlobalResolutions.Kernel.Bar.ProjectiveFrame.GradedSplit.tensorMap
#print axioms GlobalResolutions.Kernel.Bar.ProjectiveFrame.GradedSplit.tensorMap

#check GlobalResolutions.Kernel.Bar.ProjectiveFrame.GradedSplit.tensorMap_image
#print axioms GlobalResolutions.Kernel.Bar.ProjectiveFrame.GradedSplit.tensorMap_image

#check GlobalResolutions.Kernel.Bar.ProjectiveFrame.GradedSplit.tensorMap_apply
#print axioms GlobalResolutions.Kernel.Bar.ProjectiveFrame.GradedSplit.tensorMap_apply

#check GlobalResolutions.Kernel.Bar.ProjectiveFrame.GradedSplit.tensorMap_id
#print axioms GlobalResolutions.Kernel.Bar.ProjectiveFrame.GradedSplit.tensorMap_id

#check GlobalResolutions.Kernel.Bar.ProjectiveFrame.GradedSplit.tensorMap_comp
#print axioms GlobalResolutions.Kernel.Bar.ProjectiveFrame.GradedSplit.tensorMap_comp

#check GlobalResolutions.Kernel.Bar.ProjectiveFrame.GradedSplit.tensorMap_congr
#print axioms GlobalResolutions.Kernel.Bar.ProjectiveFrame.GradedSplit.tensorMap_congr

#check GlobalResolutions.Kernel.Bar.ProjectiveFrame.GradedFrame.compress
#print axioms GlobalResolutions.Kernel.Bar.ProjectiveFrame.GradedFrame.compress

#check GlobalResolutions.Kernel.Bar.ProjectiveFrame.GradedSplit.object_tensorMap_eq
#print axioms GlobalResolutions.Kernel.Bar.ProjectiveFrame.GradedSplit.object_tensorMap_eq

#check GlobalResolutions.Kernel.Bar.ProjectiveFrame.GradedSplit.taylor_tensorMap_eq
#print axioms GlobalResolutions.Kernel.Bar.ProjectiveFrame.GradedSplit.taylor_tensorMap_eq

#check GlobalResolutions.Kernel.Bar.FrameChange.differential_of_sum
#print axioms GlobalResolutions.Kernel.Bar.FrameChange.differential_of_sum

#check GlobalResolutions.Kernel.Bar.FrameChange.differential_slot
#print axioms GlobalResolutions.Kernel.Bar.FrameChange.differential_slot

#check GlobalResolutions.Kernel.Bar.Projected.EqOnSlice
#print axioms GlobalResolutions.Kernel.Bar.Projected.EqOnSlice

#check GlobalResolutions.Kernel.Bar.Projected.Fixed
#print axioms GlobalResolutions.Kernel.Bar.Projected.Fixed

#check GlobalResolutions.Kernel.Bar.Projected.Projection
#print axioms GlobalResolutions.Kernel.Bar.Projected.Projection

#check GlobalResolutions.Kernel.Bar.Projected.EqOnSlice.symm
#print axioms GlobalResolutions.Kernel.Bar.Projected.EqOnSlice.symm

#check GlobalResolutions.Kernel.Bar.Projected.EqOnSlice.trans
#print axioms GlobalResolutions.Kernel.Bar.Projected.EqOnSlice.trans

#check GlobalResolutions.Kernel.Bar.Projected.EqOnSlice.differential
#print axioms GlobalResolutions.Kernel.Bar.Projected.EqOnSlice.differential

#check GlobalResolutions.Kernel.Bar.Projected.EqOnSlice.product
#print axioms GlobalResolutions.Kernel.Bar.Projected.EqOnSlice.product

#check GlobalResolutions.Kernel.Bar.Projected.Fixed.eq
#print axioms GlobalResolutions.Kernel.Bar.Projected.Fixed.eq

#check GlobalResolutions.Kernel.Bar.Projected.Projection.fixed
#print axioms GlobalResolutions.Kernel.Bar.Projected.Projection.fixed

#check GlobalResolutions.Kernel.Bar.Projected.Projection.project
#print axioms GlobalResolutions.Kernel.Bar.Projected.Projection.project

#check GlobalResolutions.Kernel.Bar.Projected.Fixed.product
#print axioms GlobalResolutions.Kernel.Bar.Projected.Fixed.product

#check GlobalResolutions.Kernel.Bar.Projected.Operator
#print axioms GlobalResolutions.Kernel.Bar.Projected.Operator

#check GlobalResolutions.Kernel.Bar.Projected.curvature_columns
#print axioms GlobalResolutions.Kernel.Bar.Projected.curvature_columns

#check GlobalResolutions.Kernel.Bar.SmoothSliceAt.smul
#print axioms GlobalResolutions.Kernel.Bar.SmoothSliceAt.smul

#check GlobalResolutions.Kernel.Bar.SmoothSliceAt.sub
#print axioms GlobalResolutions.Kernel.Bar.SmoothSliceAt.sub

#check GlobalResolutions.Kernel.Bar.product_sub_left
#print axioms GlobalResolutions.Kernel.Bar.product_sub_left

#check GlobalResolutions.Kernel.Bar.product_add_right
#print axioms GlobalResolutions.Kernel.Bar.product_add_right

#check GlobalResolutions.Kernel.Bar.product_smul_right
#print axioms GlobalResolutions.Kernel.Bar.product_smul_right

#check GlobalResolutions.Kernel.Bar.differential_smul
#print axioms GlobalResolutions.Kernel.Bar.differential_smul

#check GlobalResolutions.Kernel.Bar.Projected.grassmann
#print axioms GlobalResolutions.Kernel.Bar.Projected.grassmann

#check GlobalResolutions.Kernel.Bar.Projected.product_one
#print axioms GlobalResolutions.Kernel.Bar.Projected.product_one

#check GlobalResolutions.Kernel.Bar.Projected.grassmann_leibniz
#print axioms GlobalResolutions.Kernel.Bar.Projected.grassmann_leibniz

#check GlobalResolutions.Kernel.Bar.Projected.grassmann_square
#print axioms GlobalResolutions.Kernel.Bar.Projected.grassmann_square

#check GlobalResolutions.Kernel.Bar.Projected.action
#print axioms GlobalResolutions.Kernel.Bar.Projected.action

#check GlobalResolutions.Kernel.Bar.Projected.ambient
#print axioms GlobalResolutions.Kernel.Bar.Projected.ambient

#check GlobalResolutions.Kernel.Bar.Projected.covariant
#print axioms GlobalResolutions.Kernel.Bar.Projected.covariant

#check GlobalResolutions.Kernel.Bar.Projected.covariant_split
#print axioms GlobalResolutions.Kernel.Bar.Projected.covariant_split

#check GlobalResolutions.Kernel.Bar.Projected.covariant_ambient
#print axioms GlobalResolutions.Kernel.Bar.Projected.covariant_ambient

#check GlobalResolutions.Kernel.Bar.Projected.smooth_ambient
#print axioms GlobalResolutions.Kernel.Bar.Projected.smooth_ambient

#check GlobalResolutions.Kernel.Bar.Projected.Fixed.add
#print axioms GlobalResolutions.Kernel.Bar.Projected.Fixed.add

#check GlobalResolutions.Kernel.Bar.Projected.Fixed.smul
#print axioms GlobalResolutions.Kernel.Bar.Projected.Fixed.smul

#check GlobalResolutions.Kernel.Bar.Projected.covariant_add
#print axioms GlobalResolutions.Kernel.Bar.Projected.covariant_add

#check GlobalResolutions.Kernel.Bar.Projected.covariant_smul
#print axioms GlobalResolutions.Kernel.Bar.Projected.covariant_smul

#check GlobalResolutions.Kernel.Bar.Projected.Generators
#print axioms GlobalResolutions.Kernel.Bar.Projected.Generators

#check GlobalResolutions.Kernel.Bar.Projected.Operator.action_eq
#print axioms GlobalResolutions.Kernel.Bar.Projected.Operator.action_eq

#check GlobalResolutions.Kernel.Bar.Projected.Operator.generators
#print axioms GlobalResolutions.Kernel.Bar.Projected.Operator.generators

#check GlobalResolutions.Kernel.Bar.Projected.Operator.restrict
#print axioms GlobalResolutions.Kernel.Bar.Projected.Operator.restrict

#check GlobalResolutions.Kernel.Bar.Projected.Operator.map_add
#print axioms GlobalResolutions.Kernel.Bar.Projected.Operator.map_add

#check GlobalResolutions.Kernel.Bar.Projected.Operator.map_smul
#print axioms GlobalResolutions.Kernel.Bar.Projected.Operator.map_smul

#check GlobalResolutions.Kernel.Bar.Projected.Operator.eq_iff
#print axioms GlobalResolutions.Kernel.Bar.Projected.Operator.eq_iff

#check GlobalResolutions.Kernel.Bar.Projected.covariant_columns
#print axioms GlobalResolutions.Kernel.Bar.Projected.covariant_columns

#check GlobalResolutions.Kernel.Bar.Projected.product_restrict
#print axioms GlobalResolutions.Kernel.Bar.Projected.product_restrict

#check GlobalResolutions.Kernel.Bar.Projected.covariant_of_columns
#print axioms GlobalResolutions.Kernel.Bar.Projected.covariant_of_columns

#check GlobalResolutions.Kernel.Bar.Projected.restricted_curvature
#print axioms GlobalResolutions.Kernel.Bar.Projected.restricted_curvature

#check GlobalResolutions.Kernel.Bar.Projected.generators_iff
#print axioms GlobalResolutions.Kernel.Bar.Projected.generators_iff

#check GlobalResolutions.Kernel.Bar.Projected.Generators.columns
#print axioms GlobalResolutions.Kernel.Bar.Projected.Generators.columns

#check GlobalResolutions.Kernel.Bar.Projected.Generators.ambient_mul
#print axioms GlobalResolutions.Kernel.Bar.Projected.Generators.ambient_mul

#check GlobalResolutions.Kernel.Bar.Projected.Generators.preserves
#print axioms GlobalResolutions.Kernel.Bar.Projected.Generators.preserves

#check GlobalResolutions.Kernel.Bar.Projected.Generators.flat
#print axioms GlobalResolutions.Kernel.Bar.Projected.Generators.flat

#check GlobalResolutions.Kernel.Bar.Projected.Operator.ambient_slot
#print axioms GlobalResolutions.Kernel.Bar.Projected.Operator.ambient_slot

#check GlobalResolutions.Kernel.Bar.Projected.Operator.extends_iff
#print axioms GlobalResolutions.Kernel.Bar.Projected.Operator.extends_iff

#check GlobalResolutions.Kernel.Bar.Projected.restriction_unique
#print axioms GlobalResolutions.Kernel.Bar.Projected.restriction_unique

#check GlobalResolutions.Kernel.Bar.Projected.edge_operator
#print axioms GlobalResolutions.Kernel.Bar.Projected.edge_operator

#check GlobalResolutions.Kernel.Bar.Projected.word
#print axioms GlobalResolutions.Kernel.Bar.Projected.word

#check GlobalResolutions.Kernel.Bar.Projected.WordAt
#print axioms GlobalResolutions.Kernel.Bar.Projected.WordAt

#check GlobalResolutions.Kernel.Bar.Projected.WordAt.smooth
#print axioms GlobalResolutions.Kernel.Bar.Projected.WordAt.smooth

#check GlobalResolutions.Kernel.Bar.Projected.WordAt.framed
#print axioms GlobalResolutions.Kernel.Bar.Projected.WordAt.framed

#check GlobalResolutions.Kernel.Bar.Projected.WordAt.preserves
#print axioms GlobalResolutions.Kernel.Bar.Projected.WordAt.preserves

#check GlobalResolutions.Kernel.Bar.Projected.WordAt.flat
#print axioms GlobalResolutions.Kernel.Bar.Projected.WordAt.flat

#check GlobalResolutions.Kernel.Bar.Projected.fixed_columns
#print axioms GlobalResolutions.Kernel.Bar.Projected.fixed_columns

#check GlobalResolutions.Kernel.Bar.Projected.WordAt.compressed_object
#print axioms GlobalResolutions.Kernel.Bar.Projected.WordAt.compressed_object

#check GlobalResolutions.Kernel.Bar.Projected.WordAt.compressed_flat
#print axioms GlobalResolutions.Kernel.Bar.Projected.WordAt.compressed_flat

#check GlobalResolutions.Kernel.Bar.Projected.action_congr
#print axioms GlobalResolutions.Kernel.Bar.Projected.action_congr

#check GlobalResolutions.Kernel.Bar.Projected.action_add
#print axioms GlobalResolutions.Kernel.Bar.Projected.action_add

#check GlobalResolutions.Kernel.Bar.Projected.action_maps
#print axioms GlobalResolutions.Kernel.Bar.Projected.action_maps

#check GlobalResolutions.Kernel.Bar.Projected.action_slot
#print axioms GlobalResolutions.Kernel.Bar.Projected.action_slot

#check GlobalResolutions.Kernel.Bar.Projected.edge_assoc
#print axioms GlobalResolutions.Kernel.Bar.Projected.edge_assoc

#check GlobalResolutions.Kernel.Bar.Projected.action_leibniz
#print axioms GlobalResolutions.Kernel.Bar.Projected.action_leibniz

#check GlobalResolutions.Kernel.Bar.Projected.edge_square
#print axioms GlobalResolutions.Kernel.Bar.Projected.edge_square

#check GlobalResolutions.Kernel.Bar.Projected.edge_iff
#print axioms GlobalResolutions.Kernel.Bar.Projected.edge_iff

#check GlobalResolutions.Kernel.Bar.Projected.graded_word
#print axioms GlobalResolutions.Kernel.Bar.Projected.graded_word

#check GlobalResolutions.Kernel.Bar.Projected.object_tensorMap_eq
#print axioms GlobalResolutions.Kernel.Bar.Projected.object_tensorMap_eq

#check GlobalResolutions.Kernel.Bar.Projected.taylor_tensorMap_eq
#print axioms GlobalResolutions.Kernel.Bar.Projected.taylor_tensorMap_eq

#check GlobalResolutions.Kernel.Bar.Projected.product_add_left
#print axioms GlobalResolutions.Kernel.Bar.Projected.product_add_left

#check GlobalResolutions.Kernel.Bar.Projected.product_assoc
#print axioms GlobalResolutions.Kernel.Bar.Projected.product_assoc

#check GlobalResolutions.Kernel.Bar.product_smul_left
#print axioms GlobalResolutions.Kernel.Bar.product_smul_left

#check GlobalResolutions.Kernel.Bar.product_sub_right
#print axioms GlobalResolutions.Kernel.Bar.product_sub_right

#check GlobalResolutions.Kernel.Bar.Projected.signed_product_differential_right
#print axioms GlobalResolutions.Kernel.Bar.Projected.signed_product_differential_right

#check GlobalResolutions.Kernel.Bar.Projected.partialForm
#print axioms GlobalResolutions.Kernel.Bar.Projected.partialForm

#check GlobalResolutions.Kernel.Bar.Projected.partialForm_product
#print axioms GlobalResolutions.Kernel.Bar.Projected.partialForm_product

#check GlobalResolutions.Kernel.Bar.Projected.coordinate
#print axioms GlobalResolutions.Kernel.Bar.Projected.coordinate

#check GlobalResolutions.Kernel.Bar.Projected.dx
#print axioms GlobalResolutions.Kernel.Bar.Projected.dx

#check GlobalResolutions.Kernel.Bar.Projected.dx_commute
#print axioms GlobalResolutions.Kernel.Bar.Projected.dx_commute

#check GlobalResolutions.Kernel.Bar.Projected.differential_coordinates
#print axioms GlobalResolutions.Kernel.Bar.Projected.differential_coordinates

#check GlobalResolutions.Kernel.Bar.Projected.differential_product
#print axioms GlobalResolutions.Kernel.Bar.Projected.differential_product

#check GlobalResolutions.Kernel.Bar.Projected.EqOnSlice.add
#print axioms GlobalResolutions.Kernel.Bar.Projected.EqOnSlice.add

#check GlobalResolutions.Kernel.Bar.Projected.EqOnSlice.sub
#print axioms GlobalResolutions.Kernel.Bar.Projected.EqOnSlice.sub

#check GlobalResolutions.Kernel.Bar.Projected.EqOnSlice.smul
#print axioms GlobalResolutions.Kernel.Bar.Projected.EqOnSlice.smul

#check GlobalResolutions.Kernel.Bar.Projected.Fixed.sub
#print axioms GlobalResolutions.Kernel.Bar.Projected.Fixed.sub

#check GlobalResolutions.Kernel.Bar.Projected.commutator
#print axioms GlobalResolutions.Kernel.Bar.Projected.commutator

#check GlobalResolutions.Kernel.Bar.Projected.covariant_leibniz
#print axioms GlobalResolutions.Kernel.Bar.Projected.covariant_leibniz

#check GlobalResolutions.Kernel.Bar.Projected.covariant_square
#print axioms GlobalResolutions.Kernel.Bar.Projected.covariant_square

#check GlobalResolutions.Kernel.Bar.Projected.projected_leibniz
#print axioms GlobalResolutions.Kernel.Bar.Projected.projected_leibniz

#check GlobalResolutions.Kernel.Bar.Projected.Generators.action_square
#print axioms GlobalResolutions.Kernel.Bar.Projected.Generators.action_square

#check GlobalResolutions.Kernel.Bar.Projected.Generators.operator
#print axioms GlobalResolutions.Kernel.Bar.Projected.Generators.operator

#check GlobalResolutions.Kernel.Bar.Projected.operator_iff
#print axioms GlobalResolutions.Kernel.Bar.Projected.operator_iff

#check GlobalResolutions.Kernel.Bar.Projected.Morphism
#print axioms GlobalResolutions.Kernel.Bar.Projected.Morphism

#check GlobalResolutions.Kernel.Bar.Projected.Morphism.action_eq
#print axioms GlobalResolutions.Kernel.Bar.Projected.Morphism.action_eq

#check GlobalResolutions.Kernel.Bar.Projected.Morphism.slot
#print axioms GlobalResolutions.Kernel.Bar.Projected.Morphism.slot

#check GlobalResolutions.Kernel.Bar.Projected.Morphism.supported
#print axioms GlobalResolutions.Kernel.Bar.Projected.Morphism.supported

#check GlobalResolutions.Kernel.Bar.Projected.Morphism.eq_iff
#print axioms GlobalResolutions.Kernel.Bar.Projected.Morphism.eq_iff

#check GlobalResolutions.Kernel.Bar.Projected.Morphism.map_add
#print axioms GlobalResolutions.Kernel.Bar.Projected.Morphism.map_add

#check GlobalResolutions.Kernel.Bar.Projected.Morphism.map_smul
#print axioms GlobalResolutions.Kernel.Bar.Projected.Morphism.map_smul

#check GlobalResolutions.Kernel.Bar.Projected.Morphism.map_sub_smul
#print axioms GlobalResolutions.Kernel.Bar.Projected.Morphism.map_sub_smul

#check GlobalResolutions.Kernel.Bar.Projected.Operator.map_sub_smul
#print axioms GlobalResolutions.Kernel.Bar.Projected.Operator.map_sub_smul

#check GlobalResolutions.Kernel.Bar.Projected.identity
#print axioms GlobalResolutions.Kernel.Bar.Projected.identity

#check GlobalResolutions.Kernel.Bar.Projected.Morphism.comp
#print axioms GlobalResolutions.Kernel.Bar.Projected.Morphism.comp

#check GlobalResolutions.Kernel.Bar.Projected.Morphism.comp_matrix
#print axioms GlobalResolutions.Kernel.Bar.Projected.Morphism.comp_matrix

#check GlobalResolutions.Kernel.Bar.Projected.reconstruct
#print axioms GlobalResolutions.Kernel.Bar.Projected.reconstruct

#check GlobalResolutions.Kernel.Bar.Projected.covariant_coordinate
#print axioms GlobalResolutions.Kernel.Bar.Projected.covariant_coordinate

#check GlobalResolutions.Kernel.Bar.Projected.Morphism.commutator_linear
#print axioms GlobalResolutions.Kernel.Bar.Projected.Morphism.commutator_linear

#check GlobalResolutions.Kernel.Bar.Projected.Morphism.commutator_map
#print axioms GlobalResolutions.Kernel.Bar.Projected.Morphism.commutator_map

#check GlobalResolutions.Kernel.Bar.Projected.left_morphism
#print axioms GlobalResolutions.Kernel.Bar.Projected.left_morphism

#check GlobalResolutions.Kernel.Bar.Projected.morphism_iff
#print axioms GlobalResolutions.Kernel.Bar.Projected.morphism_iff

#check GlobalResolutions.Kernel.Bar.Projected.commutator_id
#print axioms GlobalResolutions.Kernel.Bar.Projected.commutator_id

#check GlobalResolutions.Kernel.Bar.Projected.Morphism.commutator_square
#print axioms GlobalResolutions.Kernel.Bar.Projected.Morphism.commutator_square

#check GlobalResolutions.Kernel.Bar.Projected.Morphism.commutator_comp
#print axioms GlobalResolutions.Kernel.Bar.Projected.Morphism.commutator_comp

#check GlobalResolutions.Kernel.Bar.Projected.hom_restriction
#print axioms GlobalResolutions.Kernel.Bar.Projected.hom_restriction

#check GlobalResolutions.Kernel.Bar.Projected.Morphism.commutator_extension
#print axioms GlobalResolutions.Kernel.Bar.Projected.Morphism.commutator_extension

#check GlobalResolutions.Kernel.Bar.Projected.Morphism.commutator_restrict
#print axioms GlobalResolutions.Kernel.Bar.Projected.Morphism.commutator_restrict

#check GlobalResolutions.Kernel.Bar.Projected.Morphism.commutator_on_fixed
#print axioms GlobalResolutions.Kernel.Bar.Projected.Morphism.commutator_on_fixed

#check GlobalResolutions.Kernel.Bar.Projected.coordinate_id
#print axioms GlobalResolutions.Kernel.Bar.Projected.coordinate_id

#check GlobalResolutions.Kernel.Bar.Projected.Morphism.coordinate
#print axioms GlobalResolutions.Kernel.Bar.Projected.Morphism.coordinate

#check GlobalResolutions.Kernel.Bar.Projected.Morphism.coordinate_comp
#print axioms GlobalResolutions.Kernel.Bar.Projected.Morphism.coordinate_comp

#check GlobalResolutions.Kernel.Bar.Projected.Morphism.coordinate_matrix
#print axioms GlobalResolutions.Kernel.Bar.Projected.Morphism.coordinate_matrix

#check GlobalResolutions.Kernel.Bar.Projected.EqOnSlice.hom
#print axioms GlobalResolutions.Kernel.Bar.Projected.EqOnSlice.hom

#check GlobalResolutions.Kernel.Bar.Projected.Morphism.coordinate_hom
#print axioms GlobalResolutions.Kernel.Bar.Projected.Morphism.coordinate_hom

#check GlobalResolutions.Kernel.Bar.Projected.representatives
#print axioms GlobalResolutions.Kernel.Bar.Projected.representatives

#check GlobalResolutions.Kernel.Bar.Projected.coordinates
#print axioms GlobalResolutions.Kernel.Bar.Projected.coordinates

#check GlobalResolutions.Kernel.Bar.Projected.MorphismWordAt
#print axioms GlobalResolutions.Kernel.Bar.Projected.MorphismWordAt

#check GlobalResolutions.Kernel.Bar.Projected.MorphismWordAt.wordAt
#print axioms GlobalResolutions.Kernel.Bar.Projected.MorphismWordAt.wordAt

#check GlobalResolutions.Kernel.Bar.Projected.MorphismWordAt.compressed
#print axioms GlobalResolutions.Kernel.Bar.Projected.MorphismWordAt.compressed

#check GlobalResolutions.Kernel.Bar.Projected.MorphismWordAt.framed
#print axioms GlobalResolutions.Kernel.Bar.Projected.MorphismWordAt.framed

#check GlobalResolutions.Kernel.Bar.Projected.MorphismWordAt.smooth
#print axioms GlobalResolutions.Kernel.Bar.Projected.MorphismWordAt.smooth

#check GlobalResolutions.Kernel.Bar.Projected.MorphismWordAt.flat
#print axioms GlobalResolutions.Kernel.Bar.Projected.MorphismWordAt.flat

#check GlobalResolutions.Kernel.Bar.Projected.MorphismWordAt.hom
#print axioms GlobalResolutions.Kernel.Bar.Projected.MorphismWordAt.hom

#check GlobalResolutions.Kernel.Bar.Projected.MorphismWordAt.composition
#print axioms GlobalResolutions.Kernel.Bar.Projected.MorphismWordAt.composition

#check GlobalResolutions.Kernel.Bar.Projected.MorphismWordAt.transform_hom
#print axioms GlobalResolutions.Kernel.Bar.Projected.MorphismWordAt.transform_hom

#check GlobalResolutions.Kernel.Bar.Projected.MorphismWordAt.transform_composition
#print axioms GlobalResolutions.Kernel.Bar.Projected.MorphismWordAt.transform_composition

#check GlobalResolutions.Kernel.Bar.Projected.faceSeries_congr
#print axioms GlobalResolutions.Kernel.Bar.Projected.faceSeries_congr

#check GlobalResolutions.Kernel.Bar.Projected.objectCochain_congr
#print axioms GlobalResolutions.Kernel.Bar.Projected.objectCochain_congr

#check GlobalResolutions.Kernel.Bar.Projected.replace_congr
#print axioms GlobalResolutions.Kernel.Bar.Projected.replace_congr

#check GlobalResolutions.Kernel.Bar.Projected.commutatorCochain
#print axioms GlobalResolutions.Kernel.Bar.Projected.commutatorCochain

#check GlobalResolutions.Kernel.Bar.Projected.compositeCochain
#print axioms GlobalResolutions.Kernel.Bar.Projected.compositeCochain

#check GlobalResolutions.Kernel.Bar.Projected.MorphismWordAt.hom_eq
#print axioms GlobalResolutions.Kernel.Bar.Projected.MorphismWordAt.hom_eq

#check GlobalResolutions.Kernel.Bar.Projected.MorphismWordAt.composition_eq
#print axioms GlobalResolutions.Kernel.Bar.Projected.MorphismWordAt.composition_eq

#check GlobalResolutions.Kernel.Bar.Projected.MorphismWordAt.object_mc
#print axioms GlobalResolutions.Kernel.Bar.Projected.MorphismWordAt.object_mc

#check GlobalResolutions.Kernel.Bar.Projected.MorphismWordAt.taylor_equation
#print axioms GlobalResolutions.Kernel.Bar.Projected.MorphismWordAt.taylor_equation

#check GlobalResolutions.Kernel.Bar.Projected.MorphismWordAt.of_graded_frame
#print axioms GlobalResolutions.Kernel.Bar.Projected.MorphismWordAt.of_graded_frame

#check GlobalResolutions.Kernel.Bar.Projected.MorphismWordAt.graded_coordinates
#print axioms GlobalResolutions.Kernel.Bar.Projected.MorphismWordAt.graded_coordinates

#check GlobalResolutions.Kernel.Bar.Projected.MorphismWordAt.object_tensorMap_eq
#print axioms GlobalResolutions.Kernel.Bar.Projected.MorphismWordAt.object_tensorMap_eq

#check GlobalResolutions.Kernel.Bar.Projected.MorphismWordAt.taylor_tensorMap_eq
#print axioms GlobalResolutions.Kernel.Bar.Projected.MorphismWordAt.taylor_tensorMap_eq

#check GlobalResolutions.Kernel.Balanced.Grading
#print axioms GlobalResolutions.Kernel.Balanced.Grading

#check GlobalResolutions.Kernel.Balanced.Grading.induction
#print axioms GlobalResolutions.Kernel.Balanced.Grading.induction

#check GlobalResolutions.Kernel.Balanced.Grading.liftPieces
#print axioms GlobalResolutions.Kernel.Balanced.Grading.liftPieces

#check GlobalResolutions.Kernel.Balanced.Grading.liftPieces_of_mem
#print axioms GlobalResolutions.Kernel.Balanced.Grading.liftPieces_of_mem

#check GlobalResolutions.Kernel.Balanced.Grading.parity
#print axioms GlobalResolutions.Kernel.Balanced.Grading.parity

#check GlobalResolutions.Kernel.Balanced.Grading.parity_of_mem
#print axioms GlobalResolutions.Kernel.Balanced.Grading.parity_of_mem

#check GlobalResolutions.Kernel.Balanced.RingGrade
#print axioms GlobalResolutions.Kernel.Balanced.RingGrade

#check GlobalResolutions.Kernel.Balanced.RingGrade.GradedComm
#print axioms GlobalResolutions.Kernel.Balanced.RingGrade.GradedComm

#check GlobalResolutions.Kernel.Balanced.ScalarMap
#print axioms GlobalResolutions.Kernel.Balanced.ScalarMap

#check GlobalResolutions.Kernel.Balanced.ScalarMap.comp
#print axioms GlobalResolutions.Kernel.Balanced.ScalarMap.comp

#check GlobalResolutions.Kernel.Balanced.Right
#print axioms GlobalResolutions.Kernel.Balanced.Right

#check GlobalResolutions.Kernel.Balanced.RingGrade.DegreeZero
#print axioms GlobalResolutions.Kernel.Balanced.RingGrade.DegreeZero

#check GlobalResolutions.Kernel.Balanced.ScalarMap.central
#print axioms GlobalResolutions.Kernel.Balanced.ScalarMap.central

#check GlobalResolutions.Kernel.Balanced.ScalarMap.algebra
#print axioms GlobalResolutions.Kernel.Balanced.ScalarMap.algebra

#check GlobalResolutions.Kernel.Balanced.ScalarMap.tower
#print axioms GlobalResolutions.Kernel.Balanced.ScalarMap.tower

#check GlobalResolutions.Kernel.Balanced.ScalarMap.mul_eq_smul
#print axioms GlobalResolutions.Kernel.Balanced.ScalarMap.mul_eq_smul

#check GlobalResolutions.Kernel.Balanced.Right.ofModule
#print axioms GlobalResolutions.Kernel.Balanced.Right.ofModule

#check GlobalResolutions.Kernel.Balanced.Right.ofModule_act
#print axioms GlobalResolutions.Kernel.Balanced.Right.ofModule_act

#check GlobalResolutions.Kernel.Balanced.basePart
#print axioms GlobalResolutions.Kernel.Balanced.basePart

#check GlobalResolutions.Kernel.Balanced.baseInternal
#print axioms GlobalResolutions.Kernel.Balanced.baseInternal

#check GlobalResolutions.Kernel.Balanced.RingGrade.base
#print axioms GlobalResolutions.Kernel.Balanced.RingGrade.base

#check GlobalResolutions.Kernel.Balanced.RingGrade.base_zero
#print axioms GlobalResolutions.Kernel.Balanced.RingGrade.base_zero

#check GlobalResolutions.Kernel.Balanced.ScalarMap.fromBase
#print axioms GlobalResolutions.Kernel.Balanced.ScalarMap.fromBase

#check GlobalResolutions.Kernel.Balanced.relations
#print axioms GlobalResolutions.Kernel.Balanced.relations

#check GlobalResolutions.Kernel.Balanced.Extension
#print axioms GlobalResolutions.Kernel.Balanced.Extension

#check GlobalResolutions.Kernel.Balanced.gen
#print axioms GlobalResolutions.Kernel.Balanced.gen

#check GlobalResolutions.Kernel.Balanced.balance
#print axioms GlobalResolutions.Kernel.Balanced.balance

#check GlobalResolutions.Kernel.Balanced.lift
#print axioms GlobalResolutions.Kernel.Balanced.lift

#check GlobalResolutions.Kernel.Balanced.lift_gen
#print axioms GlobalResolutions.Kernel.Balanced.lift_gen

#check GlobalResolutions.Kernel.Balanced.gen_induction
#print axioms GlobalResolutions.Kernel.Balanced.gen_induction

#check GlobalResolutions.Kernel.Balanced.gen_ext
#print axioms GlobalResolutions.Kernel.Balanced.gen_ext

#check GlobalResolutions.Kernel.Balanced.lift_unique
#print axioms GlobalResolutions.Kernel.Balanced.lift_unique

#check GlobalResolutions.Kernel.Balanced.totalPart
#print axioms GlobalResolutions.Kernel.Balanced.totalPart

#check GlobalResolutions.Kernel.Balanced.total_internal
#print axioms GlobalResolutions.Kernel.Balanced.total_internal

#check GlobalResolutions.Kernel.Balanced.totalGrade
#print axioms GlobalResolutions.Kernel.Balanced.totalGrade

#check GlobalResolutions.Kernel.Balanced.gen_mem
#print axioms GlobalResolutions.Kernel.Balanced.gen_mem

#check GlobalResolutions.Kernel.Balanced.grade_induction
#print axioms GlobalResolutions.Kernel.Balanced.grade_induction

#check GlobalResolutions.Kernel.Balanced.rightOnGenerators
#print axioms GlobalResolutions.Kernel.Balanced.rightOnGenerators

#check GlobalResolutions.Kernel.Balanced.rightAction
#print axioms GlobalResolutions.Kernel.Balanced.rightAction

#check GlobalResolutions.Kernel.Balanced.rightAction_gen
#print axioms GlobalResolutions.Kernel.Balanced.rightAction_gen

#check GlobalResolutions.Kernel.Balanced.rightAction_unit
#print axioms GlobalResolutions.Kernel.Balanced.rightAction_unit

#check GlobalResolutions.Kernel.Balanced.rightAction_assoc
#print axioms GlobalResolutions.Kernel.Balanced.rightAction_assoc

#check GlobalResolutions.Kernel.Balanced.extend
#print axioms GlobalResolutions.Kernel.Balanced.extend

#check GlobalResolutions.Kernel.Balanced.extend_act_gen
#print axioms GlobalResolutions.Kernel.Balanced.extend_act_gen

#check GlobalResolutions.Kernel.Balanced.Differential
#print axioms GlobalResolutions.Kernel.Balanced.Differential

#check GlobalResolutions.Kernel.Balanced.ScalarMap.Commutes
#print axioms GlobalResolutions.Kernel.Balanced.ScalarMap.Commutes

#check GlobalResolutions.Kernel.Balanced.Connection
#print axioms GlobalResolutions.Kernel.Balanced.Connection

#check GlobalResolutions.Kernel.Balanced.Morphism
#print axioms GlobalResolutions.Kernel.Balanced.Morphism

#check GlobalResolutions.Kernel.Balanced.onPairs
#print axioms GlobalResolutions.Kernel.Balanced.onPairs

#check GlobalResolutions.Kernel.Balanced.onPairs_balanced
#print axioms GlobalResolutions.Kernel.Balanced.onPairs_balanced

#check GlobalResolutions.Kernel.Balanced.tensorD
#print axioms GlobalResolutions.Kernel.Balanced.tensorD

#check GlobalResolutions.Kernel.Balanced.tensorD_gen
#print axioms GlobalResolutions.Kernel.Balanced.tensorD_gen

#check GlobalResolutions.Kernel.Balanced.tensorD_square
#print axioms GlobalResolutions.Kernel.Balanced.tensorD_square

#check GlobalResolutions.Kernel.Balanced.tensorD_degree
#print axioms GlobalResolutions.Kernel.Balanced.tensorD_degree

#check GlobalResolutions.Kernel.Balanced.tensorD_leibniz
#print axioms GlobalResolutions.Kernel.Balanced.tensorD_leibniz

#check GlobalResolutions.Kernel.Balanced.extendConnection
#print axioms GlobalResolutions.Kernel.Balanced.extendConnection

#check GlobalResolutions.Kernel.Balanced.extendConnection_gen
#print axioms GlobalResolutions.Kernel.Balanced.extendConnection_gen

#check GlobalResolutions.Kernel.Balanced.Morphism.id
#print axioms GlobalResolutions.Kernel.Balanced.Morphism.id

#check GlobalResolutions.Kernel.Balanced.Morphism.add
#print axioms GlobalResolutions.Kernel.Balanced.Morphism.add

#check GlobalResolutions.Kernel.Balanced.Morphism.smul
#print axioms GlobalResolutions.Kernel.Balanced.Morphism.smul

#check GlobalResolutions.Kernel.Balanced.Morphism.comp
#print axioms GlobalResolutions.Kernel.Balanced.Morphism.comp

#check GlobalResolutions.Kernel.Balanced.homD
#print axioms GlobalResolutions.Kernel.Balanced.homD

#check GlobalResolutions.Kernel.Balanced.homD_apply
#print axioms GlobalResolutions.Kernel.Balanced.homD_apply

#check GlobalResolutions.Kernel.Balanced.Morphism.homD
#print axioms GlobalResolutions.Kernel.Balanced.Morphism.homD

#check GlobalResolutions.Kernel.Balanced.homD_square
#print axioms GlobalResolutions.Kernel.Balanced.homD_square

#check GlobalResolutions.Kernel.Balanced.homD_comp
#print axioms GlobalResolutions.Kernel.Balanced.homD_comp

#check GlobalResolutions.Kernel.Balanced.extendMap
#print axioms GlobalResolutions.Kernel.Balanced.extendMap

#check GlobalResolutions.Kernel.Balanced.extendMap_gen
#print axioms GlobalResolutions.Kernel.Balanced.extendMap_gen

#check GlobalResolutions.Kernel.Balanced.extendMap_morphism
#print axioms GlobalResolutions.Kernel.Balanced.extendMap_morphism

#check GlobalResolutions.Kernel.Balanced.extendMap_id
#print axioms GlobalResolutions.Kernel.Balanced.extendMap_id

#check GlobalResolutions.Kernel.Balanced.extendMap_comp
#print axioms GlobalResolutions.Kernel.Balanced.extendMap_comp

#check GlobalResolutions.Kernel.Balanced.extendMap_add
#print axioms GlobalResolutions.Kernel.Balanced.extendMap_add

#check GlobalResolutions.Kernel.Balanced.extendMap_smul
#print axioms GlobalResolutions.Kernel.Balanced.extendMap_smul

#check GlobalResolutions.Kernel.Balanced.extendMap_homD
#print axioms GlobalResolutions.Kernel.Balanced.extendMap_homD

#check GlobalResolutions.Kernel.Balanced.Grading.transfer
#print axioms GlobalResolutions.Kernel.Balanced.Grading.transfer

#check GlobalResolutions.Kernel.Balanced.Grading.mem_transfer
#print axioms GlobalResolutions.Kernel.Balanced.Grading.mem_transfer

#check GlobalResolutions.Kernel.Balanced.conjugate
#print axioms GlobalResolutions.Kernel.Balanced.conjugate

#check GlobalResolutions.Kernel.Balanced.conjugate_apply
#print axioms GlobalResolutions.Kernel.Balanced.conjugate_apply

#check GlobalResolutions.Kernel.Balanced.conjugate_degree
#print axioms GlobalResolutions.Kernel.Balanced.conjugate_degree

#check GlobalResolutions.Kernel.Balanced.conjugate_id
#print axioms GlobalResolutions.Kernel.Balanced.conjugate_id

#check GlobalResolutions.Kernel.Balanced.conjugate_comp
#print axioms GlobalResolutions.Kernel.Balanced.conjugate_comp

#check GlobalResolutions.Kernel.Balanced.conjugate_square
#print axioms GlobalResolutions.Kernel.Balanced.conjugate_square

#check GlobalResolutions.Kernel.Balanced.conjugate_homD
#print axioms GlobalResolutions.Kernel.Balanced.conjugate_homD

#check GlobalResolutions.Kernel.Balanced.ordinary
#print axioms GlobalResolutions.Kernel.Balanced.ordinary

#check GlobalResolutions.Kernel.Balanced.ordinary_gen
#print axioms GlobalResolutions.Kernel.Balanced.ordinary_gen

#check GlobalResolutions.Kernel.Balanced.ordinary_symm_tmul
#print axioms GlobalResolutions.Kernel.Balanced.ordinary_symm_tmul

#check GlobalResolutions.Kernel.Balanced.ordinary_act
#print axioms GlobalResolutions.Kernel.Balanced.ordinary_act

#check GlobalResolutions.Kernel.Balanced.ordinary_degree
#print axioms GlobalResolutions.Kernel.Balanced.ordinary_degree

#check GlobalResolutions.Kernel.Balanced.flatten
#print axioms GlobalResolutions.Kernel.Balanced.flatten

#check GlobalResolutions.Kernel.Balanced.flatten_gen
#print axioms GlobalResolutions.Kernel.Balanced.flatten_gen

#check GlobalResolutions.Kernel.Balanced.flatten_symm_gen
#print axioms GlobalResolutions.Kernel.Balanced.flatten_symm_gen

#check GlobalResolutions.Kernel.Balanced.flatten_grade
#print axioms GlobalResolutions.Kernel.Balanced.flatten_grade

#check GlobalResolutions.Kernel.Balanced.flatten_symm_grade
#print axioms GlobalResolutions.Kernel.Balanced.flatten_symm_grade

#check GlobalResolutions.Kernel.Balanced.flatten_act
#print axioms GlobalResolutions.Kernel.Balanced.flatten_act

#check GlobalResolutions.Kernel.Balanced.flatten_symm_act
#print axioms GlobalResolutions.Kernel.Balanced.flatten_symm_act

#check GlobalResolutions.Kernel.Balanced.signOnPairs
#print axioms GlobalResolutions.Kernel.Balanced.signOnPairs

#check GlobalResolutions.Kernel.Balanced.signOnPairs_of_mem
#print axioms GlobalResolutions.Kernel.Balanced.signOnPairs_of_mem

#check GlobalResolutions.Kernel.Balanced.signOnPairs_balanced
#print axioms GlobalResolutions.Kernel.Balanced.signOnPairs_balanced

#check GlobalResolutions.Kernel.Balanced.twist
#print axioms GlobalResolutions.Kernel.Balanced.twist

#check GlobalResolutions.Kernel.Balanced.twist_gen
#print axioms GlobalResolutions.Kernel.Balanced.twist_gen

#check GlobalResolutions.Kernel.Balanced.Interchanges
#print axioms GlobalResolutions.Kernel.Balanced.Interchanges

#check GlobalResolutions.Kernel.Balanced.Interchanges.smul
#print axioms GlobalResolutions.Kernel.Balanced.Interchanges.smul

#check GlobalResolutions.Kernel.Balanced.Interchanges.degree
#print axioms GlobalResolutions.Kernel.Balanced.Interchanges.degree

#check GlobalResolutions.Kernel.Balanced.Interchanges.leibniz
#print axioms GlobalResolutions.Kernel.Balanced.Interchanges.leibniz

#check GlobalResolutions.Kernel.Balanced.Interchanges.linear
#print axioms GlobalResolutions.Kernel.Balanced.Interchanges.linear

#check GlobalResolutions.Kernel.Balanced.braid
#print axioms GlobalResolutions.Kernel.Balanced.braid

#check GlobalResolutions.Kernel.Balanced.braid_gen
#print axioms GlobalResolutions.Kernel.Balanced.braid_gen

#check GlobalResolutions.Kernel.Balanced.braid_symm_tmul
#print axioms GlobalResolutions.Kernel.Balanced.braid_symm_tmul

#check GlobalResolutions.Kernel.Balanced.braid_interchanges
#print axioms GlobalResolutions.Kernel.Balanced.braid_interchanges

#check GlobalResolutions.Kernel.Balanced.formsFirst
#print axioms GlobalResolutions.Kernel.Balanced.formsFirst

#check GlobalResolutions.Kernel.Balanced.formsFirst_gen
#print axioms GlobalResolutions.Kernel.Balanced.formsFirst_gen

#check GlobalResolutions.Kernel.Balanced.formsFirst_symm_tmul
#print axioms GlobalResolutions.Kernel.Balanced.formsFirst_symm_tmul

#check GlobalResolutions.Kernel.Balanced.formsFirst_degree
#print axioms GlobalResolutions.Kernel.Balanced.formsFirst_degree

#check GlobalResolutions.Kernel.Balanced.formsFirst_interchanges
#print axioms GlobalResolutions.Kernel.Balanced.formsFirst_interchanges

#check GlobalResolutions.Kernel.Balanced.leftD
#print axioms GlobalResolutions.Kernel.Balanced.leftD

#check GlobalResolutions.Kernel.Balanced.leftD_gen
#print axioms GlobalResolutions.Kernel.Balanced.leftD_gen

#check GlobalResolutions.Kernel.Balanced.leftD_square
#print axioms GlobalResolutions.Kernel.Balanced.leftD_square

#check GlobalResolutions.Kernel.Balanced.leftD_degree
#print axioms GlobalResolutions.Kernel.Balanced.leftD_degree

#check GlobalResolutions.Kernel.Balanced.leftD_leibniz
#print axioms GlobalResolutions.Kernel.Balanced.leftD_leibniz

#check GlobalResolutions.Kernel.Balanced.leftMap
#print axioms GlobalResolutions.Kernel.Balanced.leftMap

#check GlobalResolutions.Kernel.Balanced.leftMap_gen
#print axioms GlobalResolutions.Kernel.Balanced.leftMap_gen

#check GlobalResolutions.Kernel.Balanced.leftMap_degree
#print axioms GlobalResolutions.Kernel.Balanced.leftMap_degree

#check GlobalResolutions.Kernel.Balanced.leftMap_linear
#print axioms GlobalResolutions.Kernel.Balanced.leftMap_linear

#check GlobalResolutions.Kernel.Balanced.leftMap_id
#print axioms GlobalResolutions.Kernel.Balanced.leftMap_id

#check GlobalResolutions.Kernel.Balanced.leftMap_comp
#print axioms GlobalResolutions.Kernel.Balanced.leftMap_comp

#check GlobalResolutions.Kernel.Balanced.leftMap_homD
#print axioms GlobalResolutions.Kernel.Balanced.leftMap_homD

#check GlobalResolutions.Kernel.Balanced.formsFirst_unit
#print axioms GlobalResolutions.Kernel.Balanced.formsFirst_unit

#check GlobalResolutions.Kernel.Balanced.formsFirst_leibniz
#print axioms GlobalResolutions.Kernel.Balanced.formsFirst_leibniz

#check GlobalResolutions.Kernel.Balanced.formsFirst_linear
#print axioms GlobalResolutions.Kernel.Balanced.formsFirst_linear

#check GlobalResolutions.Kernel.Bar.ScalarSlice.PureAt
#print axioms GlobalResolutions.Kernel.Bar.ScalarSlice.PureAt

#check GlobalResolutions.Kernel.Bar.ScalarSlice.smooth_zero
#print axioms GlobalResolutions.Kernel.Bar.ScalarSlice.smooth_zero

#check GlobalResolutions.Kernel.Bar.ScalarSlice.Values
#print axioms GlobalResolutions.Kernel.Bar.ScalarSlice.Values

#check GlobalResolutions.Kernel.Bar.ScalarSlice.restrict
#print axioms GlobalResolutions.Kernel.Bar.ScalarSlice.restrict

#check GlobalResolutions.Kernel.Bar.ScalarSlice.subspace
#print axioms GlobalResolutions.Kernel.Bar.ScalarSlice.subspace

#check GlobalResolutions.Kernel.Bar.ScalarSlice.Space
#print axioms GlobalResolutions.Kernel.Bar.ScalarSlice.Space

#check GlobalResolutions.Kernel.Bar.ScalarSlice.instAddCommGroup
#print axioms GlobalResolutions.Kernel.Bar.ScalarSlice.instAddCommGroup

#check GlobalResolutions.Kernel.Bar.ScalarSlice.instModule
#print axioms GlobalResolutions.Kernel.Bar.ScalarSlice.instModule

#check GlobalResolutions.Kernel.Bar.ScalarSlice.eval
#print axioms GlobalResolutions.Kernel.Bar.ScalarSlice.eval

#check GlobalResolutions.Kernel.Bar.ScalarSlice.ext
#print axioms GlobalResolutions.Kernel.Bar.ScalarSlice.ext

#check GlobalResolutions.Kernel.Bar.ScalarSlice.ofForm
#print axioms GlobalResolutions.Kernel.Bar.ScalarSlice.ofForm

#check GlobalResolutions.Kernel.Bar.ScalarSlice.eval_ofForm
#print axioms GlobalResolutions.Kernel.Bar.ScalarSlice.eval_ofForm

#check GlobalResolutions.Kernel.Bar.ScalarSlice.exists_rep
#print axioms GlobalResolutions.Kernel.Bar.ScalarSlice.exists_rep

#check GlobalResolutions.Kernel.Bar.ScalarSlice.ofForm_eq_iff
#print axioms GlobalResolutions.Kernel.Bar.ScalarSlice.ofForm_eq_iff

#check GlobalResolutions.Kernel.Bar.ScalarSlice.ofForm_zero
#print axioms GlobalResolutions.Kernel.Bar.ScalarSlice.ofForm_zero

#check GlobalResolutions.Kernel.Bar.ScalarSlice.ofForm_add
#print axioms GlobalResolutions.Kernel.Bar.ScalarSlice.ofForm_add

#check GlobalResolutions.Kernel.Bar.ScalarSlice.ofForm_smul
#print axioms GlobalResolutions.Kernel.Bar.ScalarSlice.ofForm_smul

#check GlobalResolutions.Kernel.Bar.ScalarSlice.wedge_comm
#print axioms GlobalResolutions.Kernel.Bar.ScalarSlice.wedge_comm

#check GlobalResolutions.Kernel.Bar.ScalarSlice.product_comm
#print axioms GlobalResolutions.Kernel.Bar.ScalarSlice.product_comm

#check GlobalResolutions.Kernel.Bar.ScalarSlice.pull_smooth
#print axioms GlobalResolutions.Kernel.Bar.ScalarSlice.pull_smooth

#check GlobalResolutions.Kernel.Bar.ScalarSlice.pull_congr
#print axioms GlobalResolutions.Kernel.Bar.ScalarSlice.pull_congr

#check GlobalResolutions.Kernel.Bar.ScalarSlice.pull_pure
#print axioms GlobalResolutions.Kernel.Bar.ScalarSlice.pull_pure

#check GlobalResolutions.Kernel.Bar.ScalarSlice.pull_differential
#print axioms GlobalResolutions.Kernel.Bar.ScalarSlice.pull_differential

#check GlobalResolutions.Kernel.Bar.ScalarSlice.part
#print axioms GlobalResolutions.Kernel.Bar.ScalarSlice.part

#check GlobalResolutions.Kernel.Bar.ScalarSlice.ofForm_mem
#print axioms GlobalResolutions.Kernel.Bar.ScalarSlice.ofForm_mem

#check GlobalResolutions.Kernel.Bar.ScalarSlice.part_outside
#print axioms GlobalResolutions.Kernel.Bar.ScalarSlice.part_outside

#check GlobalResolutions.Kernel.Bar.ScalarSlice.smooth_isolate
#print axioms GlobalResolutions.Kernel.Bar.ScalarSlice.smooth_isolate

#check GlobalResolutions.Kernel.Bar.ScalarSlice.isolate_mem
#print axioms GlobalResolutions.Kernel.Bar.ScalarSlice.isolate_mem

#check GlobalResolutions.Kernel.Bar.ScalarSlice.sum_isolate
#print axioms GlobalResolutions.Kernel.Bar.ScalarSlice.sum_isolate

#check GlobalResolutions.Kernel.Bar.ScalarSlice.internal
#print axioms GlobalResolutions.Kernel.Bar.ScalarSlice.internal

#check GlobalResolutions.Kernel.Bar.ScalarSlice.grade
#print axioms GlobalResolutions.Kernel.Bar.ScalarSlice.grade

#check GlobalResolutions.Kernel.Bar.ScalarSlice.rep
#print axioms GlobalResolutions.Kernel.Bar.ScalarSlice.rep

#check GlobalResolutions.Kernel.Bar.ScalarSlice.smooth_rep
#print axioms GlobalResolutions.Kernel.Bar.ScalarSlice.smooth_rep

#check GlobalResolutions.Kernel.Bar.ScalarSlice.ofForm_rep
#print axioms GlobalResolutions.Kernel.Bar.ScalarSlice.ofForm_rep

#check GlobalResolutions.Kernel.Bar.ScalarSlice.rep_ofForm
#print axioms GlobalResolutions.Kernel.Bar.ScalarSlice.rep_ofForm

#check GlobalResolutions.Kernel.Bar.ScalarSlice.ofForm_congr
#print axioms GlobalResolutions.Kernel.Bar.ScalarSlice.ofForm_congr

#check GlobalResolutions.Kernel.Bar.ScalarSlice.signed
#print axioms GlobalResolutions.Kernel.Bar.ScalarSlice.signed

#check GlobalResolutions.Kernel.Bar.ScalarSlice.signed_ofForm
#print axioms GlobalResolutions.Kernel.Bar.ScalarSlice.signed_ofForm

#check GlobalResolutions.Kernel.Bar.ScalarSlice.signedLinear
#print axioms GlobalResolutions.Kernel.Bar.ScalarSlice.signedLinear

#check GlobalResolutions.Kernel.Bar.ScalarSlice.multiply
#print axioms GlobalResolutions.Kernel.Bar.ScalarSlice.multiply

#check GlobalResolutions.Kernel.Bar.ScalarSlice.instMul
#print axioms GlobalResolutions.Kernel.Bar.ScalarSlice.instMul

#check GlobalResolutions.Kernel.Bar.ScalarSlice.mul_ofForm
#print axioms GlobalResolutions.Kernel.Bar.ScalarSlice.mul_ofForm

#check GlobalResolutions.Kernel.Bar.ScalarSlice.pure_product
#print axioms GlobalResolutions.Kernel.Bar.ScalarSlice.pure_product

#check GlobalResolutions.Kernel.Bar.ScalarSlice.mul_mem
#print axioms GlobalResolutions.Kernel.Bar.ScalarSlice.mul_mem

#check GlobalResolutions.Kernel.Bar.ScalarSlice.smooth_constant
#print axioms GlobalResolutions.Kernel.Bar.ScalarSlice.smooth_constant

#check GlobalResolutions.Kernel.Bar.ScalarSlice.pure_constant
#print axioms GlobalResolutions.Kernel.Bar.ScalarSlice.pure_constant

#check GlobalResolutions.Kernel.Bar.ScalarSlice.instOne
#print axioms GlobalResolutions.Kernel.Bar.ScalarSlice.instOne

#check GlobalResolutions.Kernel.Bar.ScalarSlice.one_mem
#print axioms GlobalResolutions.Kernel.Bar.ScalarSlice.one_mem

#check GlobalResolutions.Kernel.Bar.ScalarSlice.distribute_left
#print axioms GlobalResolutions.Kernel.Bar.ScalarSlice.distribute_left

#check GlobalResolutions.Kernel.Bar.ScalarSlice.distribute_right
#print axioms GlobalResolutions.Kernel.Bar.ScalarSlice.distribute_right

#check GlobalResolutions.Kernel.Bar.ScalarSlice.associative
#print axioms GlobalResolutions.Kernel.Bar.ScalarSlice.associative

#check GlobalResolutions.Kernel.Bar.ScalarSlice.instRing
#print axioms GlobalResolutions.Kernel.Bar.ScalarSlice.instRing

#check GlobalResolutions.Kernel.Bar.ScalarSlice.instAlgebra
#print axioms GlobalResolutions.Kernel.Bar.ScalarSlice.instAlgebra

#check GlobalResolutions.Kernel.Bar.ScalarSlice.ringGrade
#print axioms GlobalResolutions.Kernel.Bar.ScalarSlice.ringGrade

#check GlobalResolutions.Kernel.Bar.ScalarSlice.gradedComm
#print axioms GlobalResolutions.Kernel.Bar.ScalarSlice.gradedComm

#check GlobalResolutions.Kernel.Bar.ScalarSlice.pure_differential
#print axioms GlobalResolutions.Kernel.Bar.ScalarSlice.pure_differential

#check GlobalResolutions.Kernel.Bar.ScalarSlice.exterior
#print axioms GlobalResolutions.Kernel.Bar.ScalarSlice.exterior

#check GlobalResolutions.Kernel.Bar.ScalarSlice.exterior_ofForm
#print axioms GlobalResolutions.Kernel.Bar.ScalarSlice.exterior_ofForm

#check GlobalResolutions.Kernel.Bar.ScalarSlice.d
#print axioms GlobalResolutions.Kernel.Bar.ScalarSlice.d

#check GlobalResolutions.Kernel.Bar.ScalarSlice.d_ofForm
#print axioms GlobalResolutions.Kernel.Bar.ScalarSlice.d_ofForm

#check GlobalResolutions.Kernel.Bar.ScalarSlice.d_mem
#print axioms GlobalResolutions.Kernel.Bar.ScalarSlice.d_mem

#check GlobalResolutions.Kernel.Bar.ScalarSlice.d_square
#print axioms GlobalResolutions.Kernel.Bar.ScalarSlice.d_square

#check GlobalResolutions.Kernel.Bar.ScalarSlice.d_leibniz
#print axioms GlobalResolutions.Kernel.Bar.ScalarSlice.d_leibniz

#check GlobalResolutions.Kernel.Bar.ScalarSlice.dg
#print axioms GlobalResolutions.Kernel.Bar.ScalarSlice.dg

#check GlobalResolutions.Kernel.Bar.ScalarSlice.mul_sum
#print axioms GlobalResolutions.Kernel.Bar.ScalarSlice.mul_sum

#check GlobalResolutions.Kernel.Bar.ScalarSlice.eval_mul
#print axioms GlobalResolutions.Kernel.Bar.ScalarSlice.eval_mul

#check GlobalResolutions.Kernel.Bar.ScalarSlice.eval_mul_zero
#print axioms GlobalResolutions.Kernel.Bar.ScalarSlice.eval_mul_zero

#check GlobalResolutions.Kernel.Bar.ScalarSlice.eval_d_zero
#print axioms GlobalResolutions.Kernel.Bar.ScalarSlice.eval_d_zero

#check GlobalResolutions.Kernel.Bar.ScalarSlice.eval_d_succ
#print axioms GlobalResolutions.Kernel.Bar.ScalarSlice.eval_d_succ

#check GlobalResolutions.Kernel.Bar.ScalarSlice.pullValue
#print axioms GlobalResolutions.Kernel.Bar.ScalarSlice.pullValue

#check GlobalResolutions.Kernel.Bar.ScalarSlice.pullValue_ofForm
#print axioms GlobalResolutions.Kernel.Bar.ScalarSlice.pullValue_ofForm

#check GlobalResolutions.Kernel.Bar.ScalarSlice.pullLinear
#print axioms GlobalResolutions.Kernel.Bar.ScalarSlice.pullLinear

#check GlobalResolutions.Kernel.Bar.ScalarSlice.pullLinear_ofForm
#print axioms GlobalResolutions.Kernel.Bar.ScalarSlice.pullLinear_ofForm

#check GlobalResolutions.Kernel.Bar.ScalarSlice.pullLinear_mul
#print axioms GlobalResolutions.Kernel.Bar.ScalarSlice.pullLinear_mul

#check GlobalResolutions.Kernel.Bar.ScalarSlice.pullback
#print axioms GlobalResolutions.Kernel.Bar.ScalarSlice.pullback

#check GlobalResolutions.Kernel.Bar.ScalarSlice.pullback_ofForm
#print axioms GlobalResolutions.Kernel.Bar.ScalarSlice.pullback_ofForm

#check GlobalResolutions.Kernel.Bar.ScalarSlice.pullback_commutes
#print axioms GlobalResolutions.Kernel.Bar.ScalarSlice.pullback_commutes

#check GlobalResolutions.Kernel.Bar.ScalarSlice.pullback_top
#print axioms GlobalResolutions.Kernel.Bar.ScalarSlice.pullback_top

#check GlobalResolutions.Kernel.Bar.ScalarSlice.pullback_comp
#print axioms GlobalResolutions.Kernel.Bar.ScalarSlice.pullback_comp

#check GlobalResolutions.Kernel.Bar.ScalarSlice.algebraMap_eq
#print axioms GlobalResolutions.Kernel.Bar.ScalarSlice.algebraMap_eq

#check GlobalResolutions.Kernel.Bar.ScalarSlice.d_constant
#print axioms GlobalResolutions.Kernel.Bar.ScalarSlice.d_constant

#check GlobalResolutions.Kernel.Bar.ScalarSlice.realD
#print axioms GlobalResolutions.Kernel.Bar.ScalarSlice.realD

#check GlobalResolutions.Kernel.Bar.ScalarSlice.point
#print axioms GlobalResolutions.Kernel.Bar.ScalarSlice.point

#check GlobalResolutions.Kernel.Bar.ScalarSlice.point_apply
#print axioms GlobalResolutions.Kernel.Bar.ScalarSlice.point_apply

#check GlobalResolutions.Kernel.Bar.ScalarSlice.point_commutes
#print axioms GlobalResolutions.Kernel.Bar.ScalarSlice.point_commutes

#check GlobalResolutions.Kernel.Bar.ScalarSlice.point_pullback
#print axioms GlobalResolutions.Kernel.Bar.ScalarSlice.point_pullback

#check GlobalResolutions.Kernel.Bar.ScalarSlice.point_bijective
#print axioms GlobalResolutions.Kernel.Bar.ScalarSlice.point_bijective

#check GlobalResolutions.Kernel.Bar.ScalarSlice.d_dimension_zero
#print axioms GlobalResolutions.Kernel.Bar.ScalarSlice.d_dimension_zero

#check GlobalResolutions.Kernel.Bar.ScalarFamily.values
#print axioms GlobalResolutions.Kernel.Bar.ScalarFamily.values

#check GlobalResolutions.Kernel.Bar.ScalarFamily.subspace
#print axioms GlobalResolutions.Kernel.Bar.ScalarFamily.subspace

#check GlobalResolutions.Kernel.Bar.ScalarFamily.values_mul
#print axioms GlobalResolutions.Kernel.Bar.ScalarFamily.values_mul

#check GlobalResolutions.Kernel.Bar.ScalarFamily.values_constant
#print axioms GlobalResolutions.Kernel.Bar.ScalarFamily.values_constant

#check GlobalResolutions.Kernel.Bar.ScalarFamily.subalgebra
#print axioms GlobalResolutions.Kernel.Bar.ScalarFamily.subalgebra

#check GlobalResolutions.Kernel.Bar.ScalarFamily.Space
#print axioms GlobalResolutions.Kernel.Bar.ScalarFamily.Space

#check GlobalResolutions.Kernel.Bar.ScalarFamily.instRing
#print axioms GlobalResolutions.Kernel.Bar.ScalarFamily.instRing

#check GlobalResolutions.Kernel.Bar.ScalarFamily.instAlgebra
#print axioms GlobalResolutions.Kernel.Bar.ScalarFamily.instAlgebra

#check GlobalResolutions.Kernel.Bar.ScalarFamily.atParam
#print axioms GlobalResolutions.Kernel.Bar.ScalarFamily.atParam

#check GlobalResolutions.Kernel.Bar.ScalarFamily.ext
#print axioms GlobalResolutions.Kernel.Bar.ScalarFamily.ext

#check GlobalResolutions.Kernel.Bar.ScalarFamily.ofForm
#print axioms GlobalResolutions.Kernel.Bar.ScalarFamily.ofForm

#check GlobalResolutions.Kernel.Bar.ScalarFamily.atParam_ofForm
#print axioms GlobalResolutions.Kernel.Bar.ScalarFamily.atParam_ofForm

#check GlobalResolutions.Kernel.Bar.ScalarFamily.exists_rep
#print axioms GlobalResolutions.Kernel.Bar.ScalarFamily.exists_rep

#check GlobalResolutions.Kernel.Bar.ScalarFamily.ofForm_eq_iff
#print axioms GlobalResolutions.Kernel.Bar.ScalarFamily.ofForm_eq_iff

#check GlobalResolutions.Kernel.Bar.ScalarFamily.ofForm_zero
#print axioms GlobalResolutions.Kernel.Bar.ScalarFamily.ofForm_zero

#check GlobalResolutions.Kernel.Bar.ScalarFamily.ofForm_add
#print axioms GlobalResolutions.Kernel.Bar.ScalarFamily.ofForm_add

#check GlobalResolutions.Kernel.Bar.ScalarFamily.ofForm_smul
#print axioms GlobalResolutions.Kernel.Bar.ScalarFamily.ofForm_smul

#check GlobalResolutions.Kernel.Bar.ScalarFamily.algebraMap_eq
#print axioms GlobalResolutions.Kernel.Bar.ScalarFamily.algebraMap_eq

#check GlobalResolutions.Kernel.Bar.ScalarFamily.mul_ofForm
#print axioms GlobalResolutions.Kernel.Bar.ScalarFamily.mul_ofForm

#check GlobalResolutions.Kernel.Bar.ScalarFamily.mul_sum
#print axioms GlobalResolutions.Kernel.Bar.ScalarFamily.mul_sum

#check GlobalResolutions.Kernel.Bar.SmoothParameter
#print axioms GlobalResolutions.Kernel.Bar.SmoothParameter

#check GlobalResolutions.Kernel.Bar.SmoothParameter.of_contDiff
#print axioms GlobalResolutions.Kernel.Bar.SmoothParameter.of_contDiff

#check GlobalResolutions.Kernel.Bar.SmoothParameter.of_extends
#print axioms GlobalResolutions.Kernel.Bar.SmoothParameter.of_extends

#check GlobalResolutions.Kernel.Bar.SmoothParameter.restrict
#print axioms GlobalResolutions.Kernel.Bar.SmoothParameter.restrict

#check GlobalResolutions.Kernel.Bar.SmoothParameter.id
#print axioms GlobalResolutions.Kernel.Bar.SmoothParameter.id

#check GlobalResolutions.Kernel.Bar.SmoothParameter.comp
#print axioms GlobalResolutions.Kernel.Bar.SmoothParameter.comp

#check GlobalResolutions.Kernel.Bar.SmoothForms.changeParameter
#print axioms GlobalResolutions.Kernel.Bar.SmoothForms.changeParameter

#check GlobalResolutions.Kernel.Bar.SmoothForms.of_local
#print axioms GlobalResolutions.Kernel.Bar.SmoothForms.of_local

#check GlobalResolutions.Kernel.Bar.glue_smoothForms
#print axioms GlobalResolutions.Kernel.Bar.glue_smoothForms

#check GlobalResolutions.Kernel.Bar.ScalarFamily.part
#print axioms GlobalResolutions.Kernel.Bar.ScalarFamily.part

#check GlobalResolutions.Kernel.Bar.ScalarFamily.ofForm_mem
#print axioms GlobalResolutions.Kernel.Bar.ScalarFamily.ofForm_mem

#check GlobalResolutions.Kernel.Bar.ScalarFamily.part_outside
#print axioms GlobalResolutions.Kernel.Bar.ScalarFamily.part_outside

#check GlobalResolutions.Kernel.Bar.ScalarFamily.isolate_mem
#print axioms GlobalResolutions.Kernel.Bar.ScalarFamily.isolate_mem

#check GlobalResolutions.Kernel.Bar.ScalarFamily.sum_isolate
#print axioms GlobalResolutions.Kernel.Bar.ScalarFamily.sum_isolate

#check GlobalResolutions.Kernel.Bar.ScalarFamily.internal
#print axioms GlobalResolutions.Kernel.Bar.ScalarFamily.internal

#check GlobalResolutions.Kernel.Bar.ScalarFamily.grade
#print axioms GlobalResolutions.Kernel.Bar.ScalarFamily.grade

#check GlobalResolutions.Kernel.Bar.ScalarFamily.mul_mem
#print axioms GlobalResolutions.Kernel.Bar.ScalarFamily.mul_mem

#check GlobalResolutions.Kernel.Bar.ScalarFamily.ringGrade
#print axioms GlobalResolutions.Kernel.Bar.ScalarFamily.ringGrade

#check GlobalResolutions.Kernel.Bar.ScalarFamily.gradedComm
#print axioms GlobalResolutions.Kernel.Bar.ScalarFamily.gradedComm

#check GlobalResolutions.Kernel.Bar.ScalarFamily.slice
#print axioms GlobalResolutions.Kernel.Bar.ScalarFamily.slice

#check GlobalResolutions.Kernel.Bar.ScalarFamily.slice_ofForm
#print axioms GlobalResolutions.Kernel.Bar.ScalarFamily.slice_ofForm

#check GlobalResolutions.Kernel.Bar.ScalarFamily.d_mem_subalgebra
#print axioms GlobalResolutions.Kernel.Bar.ScalarFamily.d_mem_subalgebra

#check GlobalResolutions.Kernel.Bar.ScalarFamily.d
#print axioms GlobalResolutions.Kernel.Bar.ScalarFamily.d

#check GlobalResolutions.Kernel.Bar.ScalarFamily.atParam_d
#print axioms GlobalResolutions.Kernel.Bar.ScalarFamily.atParam_d

#check GlobalResolutions.Kernel.Bar.ScalarFamily.d_ofForm
#print axioms GlobalResolutions.Kernel.Bar.ScalarFamily.d_ofForm

#check GlobalResolutions.Kernel.Bar.ScalarFamily.d_mem
#print axioms GlobalResolutions.Kernel.Bar.ScalarFamily.d_mem

#check GlobalResolutions.Kernel.Bar.ScalarFamily.d_square
#print axioms GlobalResolutions.Kernel.Bar.ScalarFamily.d_square

#check GlobalResolutions.Kernel.Bar.ScalarFamily.d_leibniz
#print axioms GlobalResolutions.Kernel.Bar.ScalarFamily.d_leibniz

#check GlobalResolutions.Kernel.Bar.ScalarFamily.dg
#print axioms GlobalResolutions.Kernel.Bar.ScalarFamily.dg

#check GlobalResolutions.Kernel.Bar.ScalarFamily.slice_commutes
#print axioms GlobalResolutions.Kernel.Bar.ScalarFamily.slice_commutes

#check GlobalResolutions.Kernel.Bar.ScalarFamily.d_constant
#print axioms GlobalResolutions.Kernel.Bar.ScalarFamily.d_constant

#check GlobalResolutions.Kernel.Bar.ScalarFamily.d_dimension_zero
#print axioms GlobalResolutions.Kernel.Bar.ScalarFamily.d_dimension_zero

#check GlobalResolutions.Kernel.Bar.ScalarFamily.pull_mem_subalgebra
#print axioms GlobalResolutions.Kernel.Bar.ScalarFamily.pull_mem_subalgebra

#check GlobalResolutions.Kernel.Bar.ScalarFamily.pullback
#print axioms GlobalResolutions.Kernel.Bar.ScalarFamily.pullback

#check GlobalResolutions.Kernel.Bar.ScalarFamily.slice_pullback
#print axioms GlobalResolutions.Kernel.Bar.ScalarFamily.slice_pullback

#check GlobalResolutions.Kernel.Bar.ScalarFamily.pullback_ofForm
#print axioms GlobalResolutions.Kernel.Bar.ScalarFamily.pullback_ofForm

#check GlobalResolutions.Kernel.Bar.ScalarFamily.pullback_commutes
#print axioms GlobalResolutions.Kernel.Bar.ScalarFamily.pullback_commutes

#check GlobalResolutions.Kernel.Bar.ScalarFamily.pullback_top
#print axioms GlobalResolutions.Kernel.Bar.ScalarFamily.pullback_top

#check GlobalResolutions.Kernel.Bar.ScalarFamily.pullback_comp
#print axioms GlobalResolutions.Kernel.Bar.ScalarFamily.pullback_comp

#check GlobalResolutions.Kernel.Bar.ScalarSlice.smooth_const_family
#print axioms GlobalResolutions.Kernel.Bar.ScalarSlice.smooth_const_family

#check GlobalResolutions.Kernel.Bar.ScalarSlice.relabelLinear
#print axioms GlobalResolutions.Kernel.Bar.ScalarSlice.relabelLinear

#check GlobalResolutions.Kernel.Bar.ScalarSlice.relabelLinear_mul
#print axioms GlobalResolutions.Kernel.Bar.ScalarSlice.relabelLinear_mul

#check GlobalResolutions.Kernel.Bar.ScalarSlice.relabel
#print axioms GlobalResolutions.Kernel.Bar.ScalarSlice.relabel

#check GlobalResolutions.Kernel.Bar.ScalarSlice.eval_relabel
#print axioms GlobalResolutions.Kernel.Bar.ScalarSlice.eval_relabel

#check GlobalResolutions.Kernel.Bar.ScalarSlice.relabel_ofForm
#print axioms GlobalResolutions.Kernel.Bar.ScalarSlice.relabel_ofForm

#check GlobalResolutions.Kernel.Bar.ScalarSlice.relabel_inverse
#print axioms GlobalResolutions.Kernel.Bar.ScalarSlice.relabel_inverse

#check GlobalResolutions.Kernel.Bar.ScalarSlice.relabel_commutes
#print axioms GlobalResolutions.Kernel.Bar.ScalarSlice.relabel_commutes

#check GlobalResolutions.Kernel.Bar.ScalarFamily.change_mem_subalgebra
#print axioms GlobalResolutions.Kernel.Bar.ScalarFamily.change_mem_subalgebra

#check GlobalResolutions.Kernel.Bar.ScalarFamily.change
#print axioms GlobalResolutions.Kernel.Bar.ScalarFamily.change

#check GlobalResolutions.Kernel.Bar.ScalarFamily.slice_change
#print axioms GlobalResolutions.Kernel.Bar.ScalarFamily.slice_change

#check GlobalResolutions.Kernel.Bar.ScalarFamily.change_ofForm
#print axioms GlobalResolutions.Kernel.Bar.ScalarFamily.change_ofForm

#check GlobalResolutions.Kernel.Bar.ScalarFamily.change_commutes
#print axioms GlobalResolutions.Kernel.Bar.ScalarFamily.change_commutes

#check GlobalResolutions.Kernel.Bar.ScalarFamily.change_id
#print axioms GlobalResolutions.Kernel.Bar.ScalarFamily.change_id

#check GlobalResolutions.Kernel.Bar.ScalarFamily.change_comp
#print axioms GlobalResolutions.Kernel.Bar.ScalarFamily.change_comp

#check GlobalResolutions.Kernel.Bar.ScalarFamily.change_congr
#print axioms GlobalResolutions.Kernel.Bar.ScalarFamily.change_congr

#check GlobalResolutions.Kernel.Bar.ScalarFamily.change_pullback
#print axioms GlobalResolutions.Kernel.Bar.ScalarFamily.change_pullback

#check GlobalResolutions.Kernel.Bar.ScalarFamily.smooth_iff_exists
#print axioms GlobalResolutions.Kernel.Bar.ScalarFamily.smooth_iff_exists

#check GlobalResolutions.Kernel.Bar.ScalarFamily.restrict
#print axioms GlobalResolutions.Kernel.Bar.ScalarFamily.restrict

#check GlobalResolutions.Kernel.Bar.ScalarFamily.restrict_commutes
#print axioms GlobalResolutions.Kernel.Bar.ScalarFamily.restrict_commutes

#check GlobalResolutions.Kernel.Bar.ScalarFamily.restrict_ofForm
#print axioms GlobalResolutions.Kernel.Bar.ScalarFamily.restrict_ofForm

#check GlobalResolutions.Kernel.Bar.ScalarFamily.slice_restrict
#print axioms GlobalResolutions.Kernel.Bar.ScalarFamily.slice_restrict

#check GlobalResolutions.Kernel.Bar.ScalarFamily.restrict_trans
#print axioms GlobalResolutions.Kernel.Bar.ScalarFamily.restrict_trans

#check GlobalResolutions.Kernel.Bar.ScalarFamily.gluing
#print axioms GlobalResolutions.Kernel.Bar.ScalarFamily.gluing

#check GlobalResolutions.Kernel.Bar.ManifoldParameter
#print axioms GlobalResolutions.Kernel.Bar.ManifoldParameter

#check GlobalResolutions.Kernel.Bar.ManifoldParameter.id
#print axioms GlobalResolutions.Kernel.Bar.ManifoldParameter.id

#check GlobalResolutions.Kernel.Bar.ManifoldParameter.comp
#print axioms GlobalResolutions.Kernel.Bar.ManifoldParameter.comp

#check GlobalResolutions.Kernel.Bar.ManifoldParameter.of_contMDiff
#print axioms GlobalResolutions.Kernel.Bar.ManifoldParameter.of_contMDiff

#check GlobalResolutions.Kernel.Bar.ChartSmoothAt
#print axioms GlobalResolutions.Kernel.Bar.ChartSmoothAt

#check GlobalResolutions.Kernel.Bar.chartSmooth_iff_forall
#print axioms GlobalResolutions.Kernel.Bar.chartSmooth_iff_forall

#check GlobalResolutions.Kernel.Bar.ChartSmoothAt.slice
#print axioms GlobalResolutions.Kernel.Bar.ChartSmoothAt.slice

#check GlobalResolutions.Kernel.Bar.chartSmoothAt_iff_local
#print axioms GlobalResolutions.Kernel.Bar.chartSmoothAt_iff_local

#check GlobalResolutions.Kernel.Bar.ChartSmoothAt.contMDiffWithinAt
#print axioms GlobalResolutions.Kernel.Bar.ChartSmoothAt.contMDiffWithinAt

#check GlobalResolutions.Kernel.Bar.ChartSmoothAt.changeParameter
#print axioms GlobalResolutions.Kernel.Bar.ChartSmoothAt.changeParameter

#check GlobalResolutions.Kernel.Bar.ChartSmoothAt.changeParameter_of_contMDiff
#print axioms GlobalResolutions.Kernel.Bar.ChartSmoothAt.changeParameter_of_contMDiff

#check GlobalResolutions.Kernel.Bar.ScalarFamily.subsingleton_empty
#print axioms GlobalResolutions.Kernel.Bar.ScalarFamily.subsingleton_empty

#check GlobalResolutions.Kernel.Bar.ScalarFamily.slice_surjective
#print axioms GlobalResolutions.Kernel.Bar.ScalarFamily.slice_surjective

#check GlobalResolutions.Kernel.Bar.ScalarFamily.slice_bijective_singleton
#print axioms GlobalResolutions.Kernel.Bar.ScalarFamily.slice_bijective_singleton

#check GlobalResolutions.Kernel.Bar.ScalarFamily.point
#print axioms GlobalResolutions.Kernel.Bar.ScalarFamily.point

#check GlobalResolutions.Kernel.Bar.ScalarFamily.point_ofForm
#print axioms GlobalResolutions.Kernel.Bar.ScalarFamily.point_ofForm

#check GlobalResolutions.Kernel.Bar.ScalarFamily.point_commutes
#print axioms GlobalResolutions.Kernel.Bar.ScalarFamily.point_commutes

#check GlobalResolutions.Kernel.Bar.ScalarFamily.point_pullback
#print axioms GlobalResolutions.Kernel.Bar.ScalarFamily.point_pullback

#check GlobalResolutions.Kernel.Bar.ScalarFamily.point_change
#print axioms GlobalResolutions.Kernel.Bar.ScalarFamily.point_change

#check GlobalResolutions.Kernel.Bar.ScalarFamily.ext_dimension_zero
#print axioms GlobalResolutions.Kernel.Bar.ScalarFamily.ext_dimension_zero

#check GlobalResolutions.Kernel.Bar.ScalarFamily.smooth_component_zero
#print axioms GlobalResolutions.Kernel.Bar.ScalarFamily.smooth_component_zero

#check GlobalResolutions.Kernel.Bar.ScalarFamily.smooth_asForm_iff
#print axioms GlobalResolutions.Kernel.Bar.ScalarFamily.smooth_asForm_iff

#check GlobalResolutions.Kernel.Bar.ScalarFamily.ofFunction
#print axioms GlobalResolutions.Kernel.Bar.ScalarFamily.ofFunction

#check GlobalResolutions.Kernel.Bar.ScalarFamily.ofFunction_mem
#print axioms GlobalResolutions.Kernel.Bar.ScalarFamily.ofFunction_mem

#check GlobalResolutions.Kernel.Bar.ScalarFamily.point_ofFunction
#print axioms GlobalResolutions.Kernel.Bar.ScalarFamily.point_ofFunction

#check GlobalResolutions.Kernel.Bar.ScalarFamily.ofFunction_eq_iff
#print axioms GlobalResolutions.Kernel.Bar.ScalarFamily.ofFunction_eq_iff

#check GlobalResolutions.Kernel.Bar.ScalarFamily.mem_zero_iff
#print axioms GlobalResolutions.Kernel.Bar.ScalarFamily.mem_zero_iff

#check GlobalResolutions.Kernel.Bar.ScalarFamily.d_ofFunction
#print axioms GlobalResolutions.Kernel.Bar.ScalarFamily.d_ofFunction

#check GlobalResolutions.Kernel.Bar.ScalarFamily.d_parameter
#print axioms GlobalResolutions.Kernel.Bar.ScalarFamily.d_parameter

#check GlobalResolutions.Kernel.Bar.ScalarFamily.inChart
#print axioms GlobalResolutions.Kernel.Bar.ScalarFamily.inChart

#check GlobalResolutions.Kernel.Bar.ScalarFamily.LocallySmooth
#print axioms GlobalResolutions.Kernel.Bar.ScalarFamily.LocallySmooth

#check GlobalResolutions.Kernel.Bar.ScalarFamily.locallySmooth_iff
#print axioms GlobalResolutions.Kernel.Bar.ScalarFamily.locallySmooth_iff

#check GlobalResolutions.Kernel.Bar.ScalarFamily.chart_pullSimplex
#print axioms GlobalResolutions.Kernel.Bar.ScalarFamily.chart_pullSimplex

#check GlobalResolutions.Kernel.Bar.ScalarFamily.locallySmooth_pullback
#print axioms GlobalResolutions.Kernel.Bar.ScalarFamily.locallySmooth_pullback

#check GlobalResolutions.Kernel.Bar.ScalarFamily.locallySmooth_change
#print axioms GlobalResolutions.Kernel.Bar.ScalarFamily.locallySmooth_change

#check GlobalResolutions.Kernel.Bar.ManifoldScalar.chartHom
#print axioms GlobalResolutions.Kernel.Bar.ManifoldScalar.chartHom

#check GlobalResolutions.Kernel.Bar.ManifoldScalar.chart_mono
#print axioms GlobalResolutions.Kernel.Bar.ManifoldScalar.chart_mono

#check GlobalResolutions.Kernel.Bar.ManifoldScalar.common_chart
#print axioms GlobalResolutions.Kernel.Bar.ManifoldScalar.common_chart

#check GlobalResolutions.Kernel.Bar.ManifoldScalar.algebra
#print axioms GlobalResolutions.Kernel.Bar.ManifoldScalar.algebra

#check GlobalResolutions.Kernel.Bar.ManifoldScalar.Space
#print axioms GlobalResolutions.Kernel.Bar.ManifoldScalar.Space

#check GlobalResolutions.Kernel.Bar.ManifoldScalar.instRing
#print axioms GlobalResolutions.Kernel.Bar.ManifoldScalar.instRing

#check GlobalResolutions.Kernel.Bar.ManifoldScalar.instAlgebra
#print axioms GlobalResolutions.Kernel.Bar.ManifoldScalar.instAlgebra

#check GlobalResolutions.Kernel.Bar.ManifoldScalar.atParam
#print axioms GlobalResolutions.Kernel.Bar.ManifoldScalar.atParam

#check GlobalResolutions.Kernel.Bar.ManifoldScalar.ext
#print axioms GlobalResolutions.Kernel.Bar.ManifoldScalar.ext

#check GlobalResolutions.Kernel.Bar.ManifoldScalar.ofForm
#print axioms GlobalResolutions.Kernel.Bar.ManifoldScalar.ofForm

#check GlobalResolutions.Kernel.Bar.ManifoldScalar.atParam_ofForm
#print axioms GlobalResolutions.Kernel.Bar.ManifoldScalar.atParam_ofForm

#check GlobalResolutions.Kernel.Bar.ManifoldScalar.exists_rep
#print axioms GlobalResolutions.Kernel.Bar.ManifoldScalar.exists_rep

#check GlobalResolutions.Kernel.Bar.ManifoldScalar.ofForm_eq_iff
#print axioms GlobalResolutions.Kernel.Bar.ManifoldScalar.ofForm_eq_iff

#check GlobalResolutions.Kernel.Bar.ManifoldScalar.part
#print axioms GlobalResolutions.Kernel.Bar.ManifoldScalar.part

#check GlobalResolutions.Kernel.Bar.ManifoldScalar.ofForm_mem
#print axioms GlobalResolutions.Kernel.Bar.ManifoldScalar.ofForm_mem

#check GlobalResolutions.Kernel.Bar.ManifoldScalar.chart_isolate
#print axioms GlobalResolutions.Kernel.Bar.ManifoldScalar.chart_isolate

#check GlobalResolutions.Kernel.Bar.ManifoldScalar.isolate_mem
#print axioms GlobalResolutions.Kernel.Bar.ManifoldScalar.isolate_mem

#check GlobalResolutions.Kernel.Bar.ManifoldScalar.sum_isolate
#print axioms GlobalResolutions.Kernel.Bar.ManifoldScalar.sum_isolate

#check GlobalResolutions.Kernel.Bar.ManifoldScalar.internal
#print axioms GlobalResolutions.Kernel.Bar.ManifoldScalar.internal

#check GlobalResolutions.Kernel.Bar.ManifoldScalar.ringGrade
#print axioms GlobalResolutions.Kernel.Bar.ManifoldScalar.ringGrade

#check GlobalResolutions.Kernel.Bar.ManifoldScalar.gradedComm
#print axioms GlobalResolutions.Kernel.Bar.ManifoldScalar.gradedComm

#check GlobalResolutions.Kernel.Bar.ManifoldScalar.slice
#print axioms GlobalResolutions.Kernel.Bar.ManifoldScalar.slice

#check GlobalResolutions.Kernel.Bar.ManifoldScalar.chart_product
#print axioms GlobalResolutions.Kernel.Bar.ManifoldScalar.chart_product

#check GlobalResolutions.Kernel.Bar.ManifoldScalar.mul_ofForm
#print axioms GlobalResolutions.Kernel.Bar.ManifoldScalar.mul_ofForm

#check GlobalResolutions.Kernel.Bar.ManifoldScalar.mul_sum
#print axioms GlobalResolutions.Kernel.Bar.ManifoldScalar.mul_sum

#check GlobalResolutions.Kernel.Bar.ManifoldScalar.chart_differential
#print axioms GlobalResolutions.Kernel.Bar.ManifoldScalar.chart_differential

#check GlobalResolutions.Kernel.Bar.ManifoldScalar.d_mem_algebra
#print axioms GlobalResolutions.Kernel.Bar.ManifoldScalar.d_mem_algebra

#check GlobalResolutions.Kernel.Bar.ManifoldScalar.d
#print axioms GlobalResolutions.Kernel.Bar.ManifoldScalar.d

#check GlobalResolutions.Kernel.Bar.ManifoldScalar.d_ofForm
#print axioms GlobalResolutions.Kernel.Bar.ManifoldScalar.d_ofForm

#check GlobalResolutions.Kernel.Bar.ManifoldScalar.dg
#print axioms GlobalResolutions.Kernel.Bar.ManifoldScalar.dg

#check GlobalResolutions.Kernel.Bar.ManifoldScalar.slice_commutes
#print axioms GlobalResolutions.Kernel.Bar.ManifoldScalar.slice_commutes

#check GlobalResolutions.Kernel.Bar.ManifoldScalar.d_dimension_zero
#print axioms GlobalResolutions.Kernel.Bar.ManifoldScalar.d_dimension_zero

#check GlobalResolutions.Kernel.Bar.ManifoldScalar.pullback
#print axioms GlobalResolutions.Kernel.Bar.ManifoldScalar.pullback

#check GlobalResolutions.Kernel.Bar.ManifoldScalar.slice_pullback
#print axioms GlobalResolutions.Kernel.Bar.ManifoldScalar.slice_pullback

#check GlobalResolutions.Kernel.Bar.ManifoldScalar.pullback_ofForm
#print axioms GlobalResolutions.Kernel.Bar.ManifoldScalar.pullback_ofForm

#check GlobalResolutions.Kernel.Bar.ManifoldScalar.pullback_commutes
#print axioms GlobalResolutions.Kernel.Bar.ManifoldScalar.pullback_commutes

#check GlobalResolutions.Kernel.Bar.ManifoldScalar.pullback_top
#print axioms GlobalResolutions.Kernel.Bar.ManifoldScalar.pullback_top

#check GlobalResolutions.Kernel.Bar.ManifoldScalar.pullback_comp
#print axioms GlobalResolutions.Kernel.Bar.ManifoldScalar.pullback_comp

#check GlobalResolutions.Kernel.Bar.ManifoldScalar.change
#print axioms GlobalResolutions.Kernel.Bar.ManifoldScalar.change

#check GlobalResolutions.Kernel.Bar.ManifoldScalar.slice_change
#print axioms GlobalResolutions.Kernel.Bar.ManifoldScalar.slice_change

#check GlobalResolutions.Kernel.Bar.ManifoldScalar.change_ofForm
#print axioms GlobalResolutions.Kernel.Bar.ManifoldScalar.change_ofForm

#check GlobalResolutions.Kernel.Bar.ManifoldScalar.change_commutes
#print axioms GlobalResolutions.Kernel.Bar.ManifoldScalar.change_commutes

#check GlobalResolutions.Kernel.Bar.ManifoldScalar.change_id
#print axioms GlobalResolutions.Kernel.Bar.ManifoldScalar.change_id

#check GlobalResolutions.Kernel.Bar.ManifoldScalar.change_comp
#print axioms GlobalResolutions.Kernel.Bar.ManifoldScalar.change_comp

#check GlobalResolutions.Kernel.Bar.ManifoldScalar.change_pullback
#print axioms GlobalResolutions.Kernel.Bar.ManifoldScalar.change_pullback

#check GlobalResolutions.Kernel.Bar.ManifoldScalar.chart_congr
#print axioms GlobalResolutions.Kernel.Bar.ManifoldScalar.chart_congr

#check GlobalResolutions.Kernel.Bar.ManifoldScalar.gluing
#print axioms GlobalResolutions.Kernel.Bar.ManifoldScalar.gluing

#check GlobalResolutions.Kernel.Bar.ScalarSlice.ext_zero
#print axioms GlobalResolutions.Kernel.Bar.ScalarSlice.ext_zero

#check GlobalResolutions.Kernel.Bar.ScalarSlice.oneValue
#print axioms GlobalResolutions.Kernel.Bar.ScalarSlice.oneValue

#check GlobalResolutions.Kernel.Bar.ScalarSlice.oneValue_ofForm
#print axioms GlobalResolutions.Kernel.Bar.ScalarSlice.oneValue_ofForm

#check GlobalResolutions.Kernel.Bar.ScalarSlice.ext_one
#print axioms GlobalResolutions.Kernel.Bar.ScalarSlice.ext_one

#check GlobalResolutions.Kernel.Bar.ScalarSlice.oneValue_d_ofForm
#print axioms GlobalResolutions.Kernel.Bar.ScalarSlice.oneValue_d_ofForm

#check GlobalResolutions.Kernel.Bar.ScalarSlice.oneValue_relabel
#print axioms GlobalResolutions.Kernel.Bar.ScalarSlice.oneValue_relabel

#check GlobalResolutions.Kernel.Bar.ScalarSlice.oneValue_pullback
#print axioms GlobalResolutions.Kernel.Bar.ScalarSlice.oneValue_pullback

#check GlobalResolutions.Kernel.Bar.ScalarSlice.oneValue_mul
#print axioms GlobalResolutions.Kernel.Bar.ScalarSlice.oneValue_mul

#check GlobalResolutions.Kernel.Bar.ScalarFamily.ext_zero
#print axioms GlobalResolutions.Kernel.Bar.ScalarFamily.ext_zero

#check GlobalResolutions.Kernel.Bar.ScalarFamily.oneValue
#print axioms GlobalResolutions.Kernel.Bar.ScalarFamily.oneValue

#check GlobalResolutions.Kernel.Bar.ScalarFamily.oneValue_ofForm
#print axioms GlobalResolutions.Kernel.Bar.ScalarFamily.oneValue_ofForm

#check GlobalResolutions.Kernel.Bar.ScalarFamily.ext_one
#print axioms GlobalResolutions.Kernel.Bar.ScalarFamily.ext_one

#check GlobalResolutions.Kernel.Bar.ScalarFamily.oneValue_d_ofFunction
#print axioms GlobalResolutions.Kernel.Bar.ScalarFamily.oneValue_d_ofFunction

#check GlobalResolutions.Kernel.Bar.ScalarFamily.oneValue_change
#print axioms GlobalResolutions.Kernel.Bar.ScalarFamily.oneValue_change

#check GlobalResolutions.Kernel.Bar.ScalarFamily.oneValue_pullback
#print axioms GlobalResolutions.Kernel.Bar.ScalarFamily.oneValue_pullback

#check GlobalResolutions.Kernel.Bar.ScalarFamily.oneValue_mul
#print axioms GlobalResolutions.Kernel.Bar.ScalarFamily.oneValue_mul

#check GlobalResolutions.Kernel.Bar.ScalarFamily.ofLinear
#print axioms GlobalResolutions.Kernel.Bar.ScalarFamily.ofLinear

#check GlobalResolutions.Kernel.Bar.ScalarFamily.ofLinear_mem
#print axioms GlobalResolutions.Kernel.Bar.ScalarFamily.ofLinear_mem

#check GlobalResolutions.Kernel.Bar.ScalarFamily.oneValue_ofLinear
#print axioms GlobalResolutions.Kernel.Bar.ScalarFamily.oneValue_ofLinear

#check GlobalResolutions.Kernel.Bar.ManifoldScalar.point
#print axioms GlobalResolutions.Kernel.Bar.ManifoldScalar.point

#check GlobalResolutions.Kernel.Bar.ManifoldScalar.point_ofForm
#print axioms GlobalResolutions.Kernel.Bar.ManifoldScalar.point_ofForm

#check GlobalResolutions.Kernel.Bar.ManifoldScalar.ext_zero
#print axioms GlobalResolutions.Kernel.Bar.ManifoldScalar.ext_zero

#check GlobalResolutions.Kernel.Bar.ManifoldScalar.oneValue
#print axioms GlobalResolutions.Kernel.Bar.ManifoldScalar.oneValue

#check GlobalResolutions.Kernel.Bar.ManifoldScalar.oneValue_ofForm
#print axioms GlobalResolutions.Kernel.Bar.ManifoldScalar.oneValue_ofForm

#check GlobalResolutions.Kernel.Bar.ManifoldScalar.ext_one
#print axioms GlobalResolutions.Kernel.Bar.ManifoldScalar.ext_one

#check GlobalResolutions.Kernel.Bar.ManifoldScalar.oneValue_d_ofForm
#print axioms GlobalResolutions.Kernel.Bar.ManifoldScalar.oneValue_d_ofForm

#check GlobalResolutions.Kernel.Bar.ManifoldScalar.point_pullback
#print axioms GlobalResolutions.Kernel.Bar.ManifoldScalar.point_pullback

#check GlobalResolutions.Kernel.Bar.ManifoldScalar.oneValue_pullback
#print axioms GlobalResolutions.Kernel.Bar.ManifoldScalar.oneValue_pullback

#check GlobalResolutions.Kernel.Bar.ManifoldScalar.point_change
#print axioms GlobalResolutions.Kernel.Bar.ManifoldScalar.point_change

#check GlobalResolutions.Kernel.Bar.ManifoldScalar.oneValue_change
#print axioms GlobalResolutions.Kernel.Bar.ManifoldScalar.oneValue_change

#check GlobalResolutions.Kernel.Bar.ManifoldScalar.oneValue_mul
#print axioms GlobalResolutions.Kernel.Bar.ManifoldScalar.oneValue_mul

#check GlobalResolutions.Kernel.Bar.ManifoldScalar.function_mem
#print axioms GlobalResolutions.Kernel.Bar.ManifoldScalar.function_mem

#check GlobalResolutions.Kernel.Bar.ManifoldScalar.ofLinear
#print axioms GlobalResolutions.Kernel.Bar.ManifoldScalar.ofLinear

#check GlobalResolutions.Kernel.Bar.ManifoldScalar.ofLinear_mem
#print axioms GlobalResolutions.Kernel.Bar.ManifoldScalar.ofLinear_mem

#check GlobalResolutions.Kernel.Bar.ManifoldScalar.oneValue_ofLinear
#print axioms GlobalResolutions.Kernel.Bar.ManifoldScalar.oneValue_ofLinear

#check GlobalResolutions.Kernel.Bar.MCFunctions.onTimes
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.onTimes

#check GlobalResolutions.Kernel.Bar.MCFunctions.onTimes_apply
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.onTimes_apply

#check GlobalResolutions.Kernel.Bar.MCFunctions.velocity
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.velocity

#check GlobalResolutions.Kernel.Bar.MCFunctions.velocity_eq_mfderivWithin
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.velocity_eq_mfderivWithin

#check GlobalResolutions.Kernel.Bar.MCFunctions.velocity_eq_mfderiv
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.velocity_eq_mfderiv

#check GlobalResolutions.Kernel.Bar.MCFunctions.velocity_dimension_zero
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.velocity_dimension_zero

#check GlobalResolutions.Kernel.Bar.MCFunctions.fderivWithin_apply_velocity
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.fderivWithin_apply_velocity

#check GlobalResolutions.Kernel.Bar.MCFunctions.contMDiffOn_simplex
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.contMDiffOn_simplex

#check GlobalResolutions.Kernel.Bar.MCFunctions.velocity_simplex
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.velocity_simplex

#check GlobalResolutions.Kernel.Bar.MCFunctions.onProduct
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.onProduct

#check GlobalResolutions.Kernel.Bar.MCFunctions.onProduct_apply
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.onProduct_apply

#check GlobalResolutions.Kernel.Bar.MCFunctions.Joint
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.Joint

#check GlobalResolutions.Kernel.Bar.MCFunctions.joint_iff
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.joint_iff

#check GlobalResolutions.Kernel.Bar.MCFunctions.Joint.of_contMDiff
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.Joint.of_contMDiff

#check GlobalResolutions.Kernel.Bar.MCFunctions.Joint.comp
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.Joint.comp

#check GlobalResolutions.Kernel.Bar.MCFunctions.Joint.slice
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.Joint.slice

#check GlobalResolutions.Kernel.Bar.MCFunctions.Joint.scalar
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.Joint.scalar

#check GlobalResolutions.Kernel.Bar.MCFunctions.Joint.change
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.Joint.change

#check GlobalResolutions.Kernel.Bar.MCFunctions.Joint.simplex
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.Joint.simplex

#check GlobalResolutions.Kernel.Bar.MCFunctions.ChartJoint
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.ChartJoint

#check GlobalResolutions.Kernel.Bar.MCFunctions.chartJoint_iff_local
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.chartJoint_iff_local

#check GlobalResolutions.Kernel.Bar.MCFunctions.ChartJoint.slice
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.ChartJoint.slice

#check GlobalResolutions.Kernel.Bar.MCFunctions.ChartJoint.comp
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.ChartJoint.comp

#check GlobalResolutions.Kernel.Bar.MCFunctions.ChartJoint.simplex
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.ChartJoint.simplex

#check GlobalResolutions.Kernel.Bar.MCFunctions.ChartJoint.change
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.ChartJoint.change

#check GlobalResolutions.Kernel.Bar.MCFunctions.chartJoint_open_iff
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.chartJoint_open_iff

#check GlobalResolutions.Kernel.Bar.MCFunctions.exists_mfderiv_eq
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.exists_mfderiv_eq

#check GlobalResolutions.Kernel.Bar.MCFunctions.tangent_ext
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.tangent_ext

#check GlobalResolutions.Kernel.Bar.MCFunctions.tangentEval
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.tangentEval

#check GlobalResolutions.Kernel.Bar.MCFunctions.contMDiff_tangentEval
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.contMDiff_tangentEval

#check GlobalResolutions.Kernel.Bar.MCFunctions.anchorFunction
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.anchorFunction

#check GlobalResolutions.Kernel.Bar.MCFunctions.anchorFunction_apply
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.anchorFunction_apply

#check GlobalResolutions.Kernel.Bar.MCFunctions.anchorFunction_mul
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.anchorFunction_mul

#check GlobalResolutions.Kernel.Bar.MCFunctions.anchorBundleMap
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.anchorBundleMap

#check GlobalResolutions.Kernel.Bar.MCFunctions.contMDiff_anchorFunction
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.contMDiff_anchorFunction

#check GlobalResolutions.Kernel.Bar.MCFunctions.contMDiffOn_anchorFunction_apply
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.contMDiffOn_anchorFunction_apply

#check GlobalResolutions.Kernel.Bar.MCFunctions.instSectionModule
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.instSectionModule

#check GlobalResolutions.Kernel.Bar.MCFunctions.section_smul_apply
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.section_smul_apply

#check GlobalResolutions.Kernel.Bar.MCFunctions.anchorDerivation
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.anchorDerivation

#check GlobalResolutions.Kernel.Bar.MCFunctions.anchorDerivation_apply
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.anchorDerivation_apply

#check GlobalResolutions.Kernel.Bar.MCFunctions.covectors
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.covectors

#check GlobalResolutions.Kernel.Bar.MCFunctions.smooth_covector
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.smooth_covector

#check GlobalResolutions.Kernel.Bar.MCFunctions.scale
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.scale

#check GlobalResolutions.Kernel.Bar.MCFunctions.scale_apply
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.scale_apply

#check GlobalResolutions.Kernel.Bar.MCFunctions.qFunction
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.qFunction

#check GlobalResolutions.Kernel.Bar.MCFunctions.qFunction_apply
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.qFunction_apply

#check GlobalResolutions.Kernel.Bar.MCFunctions.qFunction_mul
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.qFunction_mul

#check GlobalResolutions.Kernel.Bar.MCFunctions.onSections
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.onSections

#check GlobalResolutions.Kernel.Bar.MCFunctions.onSections_apply
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.onSections_apply

#check GlobalResolutions.Kernel.Bar.MCFunctions.onSections_scale
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.onSections_scale

#check GlobalResolutions.Kernel.Bar.MCFunctions.onSections_qFunction
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.onSections_qFunction

#check GlobalResolutions.Kernel.Bar.MCFunctions.fromValues
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.fromValues

#check GlobalResolutions.Kernel.Bar.MCFunctions.map_ext
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.map_ext

#check GlobalResolutions.Kernel.Bar.MCFunctions.Joint.smoothFunction
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.Joint.smoothFunction

#check GlobalResolutions.Kernel.Bar.MCFunctions.pullFunction
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.pullFunction

#check GlobalResolutions.Kernel.Bar.MCFunctions.pullFunction_mem
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.pullFunction_mem

#check GlobalResolutions.Kernel.Bar.MCFunctions.point_pullFunction
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.point_pullFunction

#check GlobalResolutions.Kernel.Bar.MCFunctions.functions
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.functions

#check GlobalResolutions.Kernel.Bar.MCFunctions.functions_apply
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.functions_apply

#check GlobalResolutions.Kernel.Bar.MCFunctions.point_functions
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.point_functions

#check GlobalResolutions.Kernel.Bar.MCFunctions.d_functions
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.d_functions

#check GlobalResolutions.Kernel.Bar.MCFunctions.functions_eval
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.functions_eval

#check GlobalResolutions.Kernel.Bar.MCFunctions.functions_unique
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.functions_unique

#check GlobalResolutions.Kernel.Bar.MCFunctions.functions_change
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.functions_change

#check GlobalResolutions.Kernel.Bar.MCFunctions.functions_pullback
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.functions_pullback

#check GlobalResolutions.Kernel.Bar.MCFunctions.functions_restrict
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.functions_restrict

#check GlobalResolutions.Kernel.Bar.MCFunctions.d_functions_change
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.d_functions_change

#check GlobalResolutions.Kernel.Bar.MCFunctions.d_functions_pullback
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.d_functions_pullback

#check GlobalResolutions.Kernel.Bar.MCFunctions.functions_representative
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.functions_representative

#check GlobalResolutions.Kernel.Bar.MCFunctions.functions_of_ambient
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.functions_of_ambient

#check GlobalResolutions.Kernel.Bar.MCFunctions.JointOne
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.JointOne

#check GlobalResolutions.Kernel.Bar.MCFunctions.JointOne.base
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.JointOne.base

#check GlobalResolutions.Kernel.Bar.MCFunctions.JointOne.change
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.JointOne.change

#check GlobalResolutions.Kernel.Bar.MCFunctions.JointOne.simplex
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.JointOne.simplex

#check GlobalResolutions.Kernel.Bar.MCFunctions.jointOne_of_local
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.jointOne_of_local

#check GlobalResolutions.Kernel.Bar.MCFunctions.JointOne.smooth_eval
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.JointOne.smooth_eval

#check GlobalResolutions.Kernel.Bar.MCFunctions.pullCovector
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.pullCovector

#check GlobalResolutions.Kernel.Bar.MCFunctions.pullCovector_mem
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.pullCovector_mem

#check GlobalResolutions.Kernel.Bar.MCFunctions.oneValue_pullCovector
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.oneValue_pullCovector

#check GlobalResolutions.Kernel.Bar.MCFunctions.oneForms
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.oneForms

#check GlobalResolutions.Kernel.Bar.MCFunctions.oneValue_oneForms
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.oneValue_oneForms

#check GlobalResolutions.Kernel.Bar.MCFunctions.oneForms_scale
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.oneForms_scale

#check GlobalResolutions.Kernel.Bar.MCFunctions.oneForms_change
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.oneForms_change

#check GlobalResolutions.Kernel.Bar.MCFunctions.oneForms_pullback
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.oneForms_pullback

#check GlobalResolutions.Kernel.Bar.MCFunctions.AnchorEquation
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.AnchorEquation

#check GlobalResolutions.Kernel.Bar.MCFunctions.anchorEquation_iff
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.anchorEquation_iff

#check GlobalResolutions.Kernel.Bar.MCFunctions.AnchorEquation.change
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.AnchorEquation.change

#check GlobalResolutions.Kernel.Bar.MCFunctions.AnchorEquation.simplex
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.AnchorEquation.simplex

#check GlobalResolutions.Kernel.Bar.MCFunctions.anchorEquation_zero
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.anchorEquation_zero

#check GlobalResolutions.Kernel.Bar.MCFunctions.anchorEquation_iff_functions
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.anchorEquation_iff_functions

#check GlobalResolutions.Kernel.Bar.MCFunctions.d_functions_of_anchor
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.d_functions_of_anchor

#check GlobalResolutions.Kernel.Bar.MCFunctions.d_functions_iff_anchor
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.d_functions_iff_anchor

#check GlobalResolutions.Kernel.Bar.MCFunctions.chart_function
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.chart_function

#check GlobalResolutions.Kernel.Bar.MCFunctions.ChartJoint.function
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.ChartJoint.function

#check GlobalResolutions.Kernel.Bar.MCFunctions.globalFunctions
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.globalFunctions

#check GlobalResolutions.Kernel.Bar.MCFunctions.globalFunctions_apply
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.globalFunctions_apply

#check GlobalResolutions.Kernel.Bar.MCFunctions.point_globalFunctions
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.point_globalFunctions

#check GlobalResolutions.Kernel.Bar.MCFunctions.d_globalFunctions
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.d_globalFunctions

#check GlobalResolutions.Kernel.Bar.MCFunctions.globalFunctions_change
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.globalFunctions_change

#check GlobalResolutions.Kernel.Bar.MCFunctions.globalFunctions_pullback
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.globalFunctions_pullback

#check GlobalResolutions.Kernel.Bar.MCFunctions.ChartJointOne
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.ChartJointOne

#check GlobalResolutions.Kernel.Bar.MCFunctions.ChartJointOne.base
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.ChartJointOne.base

#check GlobalResolutions.Kernel.Bar.MCFunctions.ChartJointOne.change
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.ChartJointOne.change

#check GlobalResolutions.Kernel.Bar.MCFunctions.ChartJointOne.simplex
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.ChartJointOne.simplex

#check GlobalResolutions.Kernel.Bar.MCFunctions.ChartJointOne.smooth_eval
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.ChartJointOne.smooth_eval

#check GlobalResolutions.Kernel.Bar.MCFunctions.globalCovector
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.globalCovector

#check GlobalResolutions.Kernel.Bar.MCFunctions.globalCovector_mem
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.globalCovector_mem

#check GlobalResolutions.Kernel.Bar.MCFunctions.oneValue_globalCovector
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.oneValue_globalCovector

#check GlobalResolutions.Kernel.Bar.MCFunctions.globalOneForms
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.globalOneForms

#check GlobalResolutions.Kernel.Bar.MCFunctions.oneValue_globalOneForms
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.oneValue_globalOneForms

#check GlobalResolutions.Kernel.Bar.MCFunctions.globalOneForms_scale
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.globalOneForms_scale

#check GlobalResolutions.Kernel.Bar.MCFunctions.globalOneForms_change
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.globalOneForms_change

#check GlobalResolutions.Kernel.Bar.MCFunctions.globalOneForms_pullback
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.globalOneForms_pullback

#check GlobalResolutions.Kernel.Bar.MCFunctions.d_globalFunctions_of_anchor
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.d_globalFunctions_of_anchor

#check GlobalResolutions.Kernel.Bar.MCFunctions.d_globalFunctions_iff_anchor
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.d_globalFunctions_iff_anchor

#check GlobalResolutions.Kernel.Bar.MCFunctions.ambient_criterion
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.ambient_criterion

#check GlobalResolutions.Kernel.Bar.MCFunctions.open_criterion
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.open_criterion

#check GlobalResolutions.Kernel.Bar.MCFunctions.asManifold
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.asManifold

#check GlobalResolutions.Kernel.Bar.MCFunctions.asManifold_ofForm
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.asManifold_ofForm

#check GlobalResolutions.Kernel.Bar.MCFunctions.asManifold_bijective
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.asManifold_bijective

#check GlobalResolutions.Kernel.Bar.MCFunctions.asManifold_mem
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.asManifold_mem

#check GlobalResolutions.Kernel.Bar.MCFunctions.asManifold_commutes
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.asManifold_commutes

#check GlobalResolutions.Kernel.Bar.MCFunctions.asManifold_pullback
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.asManifold_pullback

#check GlobalResolutions.Kernel.Bar.MCFunctions.smooth_open_realization
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.smooth_open_realization

#check GlobalResolutions.Kernel.Bar.MCFunctions.open_change
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.open_change

#check GlobalResolutions.Kernel.Bar.MCFunctions.asManifold_change
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.asManifold_change

#check GlobalResolutions.Kernel.Bar.MCFunctions.point_asManifold
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.point_asManifold

#check GlobalResolutions.Kernel.Bar.MCFunctions.oneValue_asManifold
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.oneValue_asManifold

#check GlobalResolutions.Kernel.Bar.MCFunctions.asManifold_functions
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.asManifold_functions

#check GlobalResolutions.Kernel.Bar.MCFunctions.chartJointOne_open_iff
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.chartJointOne_open_iff

#check GlobalResolutions.Kernel.Bar.MCFunctions.asManifold_oneForms
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.asManifold_oneForms

#check GlobalResolutions.Kernel.Bar.MCFunctions.anchoredForm
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.anchoredForm

#check GlobalResolutions.Kernel.Bar.MCFunctions.tangentId
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.tangentId

#check GlobalResolutions.Kernel.Bar.MCFunctions.anchorEquation_tangent
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.anchorEquation_tangent

#check GlobalResolutions.Kernel.Bar.MCFunctions.smooth_tangentId
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.smooth_tangentId

#check GlobalResolutions.Kernel.Bar.MCFunctions.df
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.df

#check GlobalResolutions.Kernel.Bar.MCFunctions.df_anchored
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.df_anchored

#check GlobalResolutions.Kernel.Bar.MCFunctions.d_functions_pointwise
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.d_functions_pointwise

#check GlobalResolutions.Kernel.Bar.MCFunctions.oneForms_df
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.oneForms_df

#check GlobalResolutions.Kernel.Bar.MCFunctions.d_functions_anchored_iff
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.d_functions_anchored_iff

#check GlobalResolutions.Kernel.Bar.MCFunctions.JointOne.anchored
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.JointOne.anchored

#check GlobalResolutions.Kernel.Bar.MCFunctions.oneForms_anchored
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.oneForms_anchored

#check GlobalResolutions.Kernel.Bar.MCFunctions.d_globalFunctions_pointwise
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.d_globalFunctions_pointwise

#check GlobalResolutions.Kernel.Bar.MCFunctions.globalOneForms_df
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.globalOneForms_df

#check GlobalResolutions.Kernel.Bar.MCFunctions.d_globalFunctions_anchored_iff
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.d_globalFunctions_anchored_iff

#check GlobalResolutions.Kernel.Bar.MCFunctions.ChartJointOne.anchored
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.ChartJointOne.anchored

#check GlobalResolutions.Kernel.Bar.MCFunctions.globalOneForms_anchored
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.globalOneForms_anchored

#check GlobalResolutions.Kernel.Bar.MCFunctions.InLocalFrame
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.InLocalFrame

#check GlobalResolutions.Kernel.Bar.MCFunctions.InLocalFrame.extension
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.InLocalFrame.extension

#check GlobalResolutions.Kernel.Bar.MCFunctions.jointOne_anchored_of_local
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.jointOne_anchored_of_local

#check GlobalResolutions.Kernel.Bar.MCFunctions.chartJointOne_anchored_of_local
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.chartJointOne_anchored_of_local

#check GlobalResolutions.Kernel.Bar.MCFunctions.Joint.smooth_velocity
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.Joint.smooth_velocity

#check GlobalResolutions.Kernel.Bar.MCFunctions.ChartJoint.smooth_velocity
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.ChartJoint.smooth_velocity

#check GlobalResolutions.Kernel.Bar.MCFunctions.d_functions_velocity
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.d_functions_velocity

#check GlobalResolutions.Kernel.Bar.MCFunctions.d_functions_local_iff
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.d_functions_local_iff

#check GlobalResolutions.Kernel.Bar.MCFunctions.d_globalFunctions_velocity
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.d_globalFunctions_velocity

#check GlobalResolutions.Kernel.Bar.MCFunctions.d_globalFunctions_local_iff
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.d_globalFunctions_local_iff

#check GlobalResolutions.Kernel.CE.degree
#print axioms GlobalResolutions.Kernel.CE.degree

#check GlobalResolutions.Kernel.CE.letter
#print axioms GlobalResolutions.Kernel.CE.letter

#check GlobalResolutions.Kernel.CE.Relation
#print axioms GlobalResolutions.Kernel.CE.Relation

#check GlobalResolutions.Kernel.CE.Relation.add
#print axioms GlobalResolutions.Kernel.CE.Relation.add

#check GlobalResolutions.Kernel.CE.Relation.smul
#print axioms GlobalResolutions.Kernel.CE.Relation.smul

#check GlobalResolutions.Kernel.CE.Relation.swap
#print axioms GlobalResolutions.Kernel.CE.Relation.swap

#check GlobalResolutions.Kernel.CE.Split
#print axioms GlobalResolutions.Kernel.CE.Split

#check GlobalResolutions.Kernel.CE.symbol
#print axioms GlobalResolutions.Kernel.CE.symbol

#check GlobalResolutions.Kernel.CE.symbol_mul
#print axioms GlobalResolutions.Kernel.CE.symbol_mul

#check GlobalResolutions.Kernel.CE.Signed
#print axioms GlobalResolutions.Kernel.CE.Signed

#check GlobalResolutions.Kernel.CE.evaluate
#print axioms GlobalResolutions.Kernel.CE.evaluate

#check GlobalResolutions.Kernel.CE.evaluate_letter
#print axioms GlobalResolutions.Kernel.CE.evaluate_letter

#check GlobalResolutions.Kernel.CE.evaluate_rel
#print axioms GlobalResolutions.Kernel.CE.evaluate_rel

#check GlobalResolutions.Kernel.CE.lift
#print axioms GlobalResolutions.Kernel.CE.lift

#check GlobalResolutions.Kernel.CE.lift_symbol
#print axioms GlobalResolutions.Kernel.CE.lift_symbol

#check GlobalResolutions.Kernel.CE.induction
#print axioms GlobalResolutions.Kernel.CE.induction

#check GlobalResolutions.Kernel.CE.hom_ext
#print axioms GlobalResolutions.Kernel.CE.hom_ext

#check GlobalResolutions.Kernel.CE.weights_internal
#print axioms GlobalResolutions.Kernel.CE.weights_internal

#check GlobalResolutions.Kernel.CE.Homogeneous
#print axioms GlobalResolutions.Kernel.CE.Homogeneous

#check GlobalResolutions.Kernel.CE.Homogeneous.zero
#print axioms GlobalResolutions.Kernel.CE.Homogeneous.zero

#check GlobalResolutions.Kernel.CE.Homogeneous.coeff
#print axioms GlobalResolutions.Kernel.CE.Homogeneous.coeff

#check GlobalResolutions.Kernel.CE.Homogeneous.gen
#print axioms GlobalResolutions.Kernel.CE.Homogeneous.gen

#check GlobalResolutions.Kernel.CE.Homogeneous.add
#print axioms GlobalResolutions.Kernel.CE.Homogeneous.add

#check GlobalResolutions.Kernel.CE.Homogeneous.mul
#print axioms GlobalResolutions.Kernel.CE.Homogeneous.mul

#check GlobalResolutions.Kernel.CE.part
#print axioms GlobalResolutions.Kernel.CE.part

#check GlobalResolutions.Kernel.CE.mem_part
#print axioms GlobalResolutions.Kernel.CE.mem_part

#check GlobalResolutions.Kernel.CE.mul_mem_sum
#print axioms GlobalResolutions.Kernel.CE.mul_mem_sum

#check GlobalResolutions.Kernel.CE.cover
#print axioms GlobalResolutions.Kernel.CE.cover

#check GlobalResolutions.Kernel.CE.normSign
#print axioms GlobalResolutions.Kernel.CE.normSign

#check GlobalResolutions.Kernel.CE.normSign_zero
#print axioms GlobalResolutions.Kernel.CE.normSign_zero

#check GlobalResolutions.Kernel.CE.normSign_succ
#print axioms GlobalResolutions.Kernel.CE.normSign_succ

#check GlobalResolutions.Kernel.CE.normSign_sq
#print axioms GlobalResolutions.Kernel.CE.normSign_sq

#check GlobalResolutions.Kernel.CE.xi
#print axioms GlobalResolutions.Kernel.CE.xi

#check GlobalResolutions.Kernel.CE.xi_apply
#print axioms GlobalResolutions.Kernel.CE.xi_apply

#check GlobalResolutions.Kernel.CE.xi_zero
#print axioms GlobalResolutions.Kernel.CE.xi_zero

#check GlobalResolutions.Kernel.CE.xi_involutive
#print axioms GlobalResolutions.Kernel.CE.xi_involutive

#check GlobalResolutions.Kernel.CE.xi_unary
#print axioms GlobalResolutions.Kernel.CE.xi_unary

#check GlobalResolutions.Kernel.CE.binary_defects_cancel
#print axioms GlobalResolutions.Kernel.CE.binary_defects_cancel

#check GlobalResolutions.Kernel.CE.squareTest_coordinates
#print axioms GlobalResolutions.Kernel.CE.squareTest_coordinates

#check GlobalResolutions.Kernel.CE.scaled
#print axioms GlobalResolutions.Kernel.CE.scaled

#check GlobalResolutions.Kernel.CE.scaled_signed
#print axioms GlobalResolutions.Kernel.CE.scaled_signed

#check GlobalResolutions.Kernel.CE.dilation
#print axioms GlobalResolutions.Kernel.CE.dilation

#check GlobalResolutions.Kernel.CE.dilation_apply
#print axioms GlobalResolutions.Kernel.CE.dilation_apply

#check GlobalResolutions.Kernel.CE.internal
#print axioms GlobalResolutions.Kernel.CE.internal

#check GlobalResolutions.Kernel.CE.grading
#print axioms GlobalResolutions.Kernel.CE.grading

#check GlobalResolutions.Kernel.CE.mem_grading
#print axioms GlobalResolutions.Kernel.CE.mem_grading

#check GlobalResolutions.Kernel.CE.symbol_mem
#print axioms GlobalResolutions.Kernel.CE.symbol_mem

#check GlobalResolutions.Kernel.CE.coeff_mem
#print axioms GlobalResolutions.Kernel.CE.coeff_mem

#check GlobalResolutions.Kernel.CE.symbol_comm
#print axioms GlobalResolutions.Kernel.CE.symbol_comm

#check GlobalResolutions.Kernel.CE.homogeneous_comm
#print axioms GlobalResolutions.Kernel.CE.homogeneous_comm

#check GlobalResolutions.Kernel.CE.gradedComm
#print axioms GlobalResolutions.Kernel.CE.gradedComm

#check GlobalResolutions.Kernel.CE.odd_square
#print axioms GlobalResolutions.Kernel.CE.odd_square

#check GlobalResolutions.Kernel.CE.constantTerm
#print axioms GlobalResolutions.Kernel.CE.constantTerm

#check GlobalResolutions.Kernel.CE.constantTerm_symbol
#print axioms GlobalResolutions.Kernel.CE.constantTerm_symbol

#check GlobalResolutions.Kernel.CE.coeff_injective
#print axioms GlobalResolutions.Kernel.CE.coeff_injective

#check GlobalResolutions.Kernel.CE.symbol_coordinates
#print axioms GlobalResolutions.Kernel.CE.symbol_coordinates

#check GlobalResolutions.Kernel.CE.symbol_injective
#print axioms GlobalResolutions.Kernel.CE.symbol_injective

#check GlobalResolutions.Kernel.CE.Homogeneous.neg
#print axioms GlobalResolutions.Kernel.CE.Homogeneous.neg

#check GlobalResolutions.Kernel.CE.Homogeneous.constant
#print axioms GlobalResolutions.Kernel.CE.Homogeneous.constant

#check GlobalResolutions.Kernel.CE.Homogeneous.linear
#print axioms GlobalResolutions.Kernel.CE.Homogeneous.linear

#check GlobalResolutions.Kernel.CE.degree_zero
#print axioms GlobalResolutions.Kernel.CE.degree_zero

#check GlobalResolutions.Kernel.CE.degree_one
#print axioms GlobalResolutions.Kernel.CE.degree_one

#check GlobalResolutions.Kernel.CE.signed_single
#print axioms GlobalResolutions.Kernel.CE.signed_single

#check GlobalResolutions.Kernel.CE.polynomial_retract
#print axioms GlobalResolutions.Kernel.CE.polynomial_retract

#check GlobalResolutions.Kernel.CE.even_polynomial_injective
#print axioms GlobalResolutions.Kernel.CE.even_polynomial_injective

#check GlobalResolutions.Kernel.CE.inclusion
#print axioms GlobalResolutions.Kernel.CE.inclusion

#check GlobalResolutions.Kernel.CE.inclusion_apply
#print axioms GlobalResolutions.Kernel.CE.inclusion_apply

#check GlobalResolutions.Kernel.CE.Values
#print axioms GlobalResolutions.Kernel.CE.Values

#check GlobalResolutions.Kernel.CE.Values.linear
#print axioms GlobalResolutions.Kernel.CE.Values.linear

#check GlobalResolutions.Kernel.CE.Values.signed
#print axioms GlobalResolutions.Kernel.CE.Values.signed

#check GlobalResolutions.Kernel.CE.Values.toHom
#print axioms GlobalResolutions.Kernel.CE.Values.toHom

#check GlobalResolutions.Kernel.CE.Values.toHom_coeff
#print axioms GlobalResolutions.Kernel.CE.Values.toHom_coeff

#check GlobalResolutions.Kernel.CE.Values.toHom_symbol
#print axioms GlobalResolutions.Kernel.CE.Values.toHom_symbol

#check GlobalResolutions.Kernel.CE.Values.preserves
#print axioms GlobalResolutions.Kernel.CE.Values.preserves

#check GlobalResolutions.Kernel.CE.Values.extend
#print axioms GlobalResolutions.Kernel.CE.Values.extend

#check GlobalResolutions.Kernel.CE.Values.extend_coeff
#print axioms GlobalResolutions.Kernel.CE.Values.extend_coeff

#check GlobalResolutions.Kernel.CE.Values.extend_symbol
#print axioms GlobalResolutions.Kernel.CE.Values.extend_symbol

#check GlobalResolutions.Kernel.CE.scalarMap_ext
#print axioms GlobalResolutions.Kernel.CE.scalarMap_ext

#check GlobalResolutions.Kernel.CE.ext
#print axioms GlobalResolutions.Kernel.CE.ext

#check GlobalResolutions.Kernel.CE.existsUnique
#print axioms GlobalResolutions.Kernel.CE.existsUnique

#check GlobalResolutions.Kernel.CE.restrict
#print axioms GlobalResolutions.Kernel.CE.restrict

#check GlobalResolutions.Kernel.CE.extend_restrict
#print axioms GlobalResolutions.Kernel.CE.extend_restrict

#check GlobalResolutions.Kernel.CE.data_ext
#print axioms GlobalResolutions.Kernel.CE.data_ext

#check GlobalResolutions.Kernel.CE.universal
#print axioms GlobalResolutions.Kernel.CE.universal

#check GlobalResolutions.Kernel.CE.Values.post
#print axioms GlobalResolutions.Kernel.CE.Values.post

#check GlobalResolutions.Kernel.CE.Values.natural
#print axioms GlobalResolutions.Kernel.CE.Values.natural

#check GlobalResolutions.Kernel.CE.Leibniz
#print axioms GlobalResolutions.Kernel.CE.Leibniz

#check GlobalResolutions.Kernel.CE.intertwines_iff
#print axioms GlobalResolutions.Kernel.CE.intertwines_iff

#check GlobalResolutions.Kernel.CE.Values.commutes_iff
#print axioms GlobalResolutions.Kernel.CE.Values.commutes_iff

#check GlobalResolutions.Kernel.CE.functionPart_exists
#print axioms GlobalResolutions.Kernel.CE.functionPart_exists

#check GlobalResolutions.Kernel.CE.functionPart
#print axioms GlobalResolutions.Kernel.CE.functionPart

#check GlobalResolutions.Kernel.CE.functionPart_spec
#print axioms GlobalResolutions.Kernel.CE.functionPart_spec

#check GlobalResolutions.Kernel.CE.symbol_functionPart
#print axioms GlobalResolutions.Kernel.CE.symbol_functionPart

#check GlobalResolutions.Kernel.CE.functionPart_add
#print axioms GlobalResolutions.Kernel.CE.functionPart_add

#check GlobalResolutions.Kernel.CE.functionPart_mul
#print axioms GlobalResolutions.Kernel.CE.functionPart_mul

#check GlobalResolutions.Kernel.CE.Values.commutes_iff_functionPart
#print axioms GlobalResolutions.Kernel.CE.Values.commutes_iff_functionPart

#check GlobalResolutions.Kernel.CE.signValues
#print axioms GlobalResolutions.Kernel.CE.signValues

#check GlobalResolutions.Kernel.CE.rephase
#print axioms GlobalResolutions.Kernel.CE.rephase

#check GlobalResolutions.Kernel.CE.rephase_coeff
#print axioms GlobalResolutions.Kernel.CE.rephase_coeff

#check GlobalResolutions.Kernel.CE.rephase_symbol
#print axioms GlobalResolutions.Kernel.CE.rephase_symbol

#check GlobalResolutions.Kernel.CE.rephase_involutive
#print axioms GlobalResolutions.Kernel.CE.rephase_involutive

#check GlobalResolutions.Kernel.CE.duals
#print axioms GlobalResolutions.Kernel.CE.duals

#check GlobalResolutions.Kernel.CE.unsigned
#print axioms GlobalResolutions.Kernel.CE.unsigned

#check GlobalResolutions.Kernel.CE.unsigned_xi
#print axioms GlobalResolutions.Kernel.CE.unsigned_xi

#check GlobalResolutions.Kernel.CE.rephase_dual
#print axioms GlobalResolutions.Kernel.CE.rephase_dual

#check GlobalResolutions.Kernel.CE.familyMap
#print axioms GlobalResolutions.Kernel.CE.familyMap

#check GlobalResolutions.Kernel.CE.familyMap_point
#print axioms GlobalResolutions.Kernel.CE.familyMap_point

#check GlobalResolutions.Kernel.CE.familyMap_commutes_iff
#print axioms GlobalResolutions.Kernel.CE.familyMap_commutes_iff

#check GlobalResolutions.Kernel.CE.globalMap
#print axioms GlobalResolutions.Kernel.CE.globalMap

#check GlobalResolutions.Kernel.CE.globalMap_point
#print axioms GlobalResolutions.Kernel.CE.globalMap_point

#check GlobalResolutions.Kernel.CE.globalMap_commutes_iff
#print axioms GlobalResolutions.Kernel.CE.globalMap_commutes_iff

#check GlobalResolutions.Kernel.CE.sectionDual
#print axioms GlobalResolutions.Kernel.CE.sectionDual

#check GlobalResolutions.Kernel.CE.functionPart_eq_sectionDual
#print axioms GlobalResolutions.Kernel.CE.functionPart_eq_sectionDual

#check GlobalResolutions.Kernel.CE.coefficient_symbol
#print axioms GlobalResolutions.Kernel.CE.coefficient_symbol

#check GlobalResolutions.Kernel.CE.familyMap_sections
#print axioms GlobalResolutions.Kernel.CE.familyMap_sections

#check GlobalResolutions.Kernel.CE.globalMap_sections
#print axioms GlobalResolutions.Kernel.CE.globalMap_sections

#check GlobalResolutions.Kernel.CE.Values.along
#print axioms GlobalResolutions.Kernel.CE.Values.along

#check GlobalResolutions.Kernel.CE.Values.along_value
#print axioms GlobalResolutions.Kernel.CE.Values.along_value

#check GlobalResolutions.Kernel.CE.Values.extend_along
#print axioms GlobalResolutions.Kernel.CE.Values.extend_along

#check GlobalResolutions.Kernel.CE.Values.commutes_along
#print axioms GlobalResolutions.Kernel.CE.Values.commutes_along

#check GlobalResolutions.Kernel.CE.familyMap_pullback
#print axioms GlobalResolutions.Kernel.CE.familyMap_pullback

#check GlobalResolutions.Kernel.CE.familyMap_pullback_commutes
#print axioms GlobalResolutions.Kernel.CE.familyMap_pullback_commutes

#check GlobalResolutions.Kernel.CE.familyMap_change
#print axioms GlobalResolutions.Kernel.CE.familyMap_change

#check GlobalResolutions.Kernel.CE.familyMap_change_commutes
#print axioms GlobalResolutions.Kernel.CE.familyMap_change_commutes

#check GlobalResolutions.Kernel.CE.globalMap_pullback
#print axioms GlobalResolutions.Kernel.CE.globalMap_pullback

#check GlobalResolutions.Kernel.CE.globalMap_pullback_commutes
#print axioms GlobalResolutions.Kernel.CE.globalMap_pullback_commutes

#check GlobalResolutions.Kernel.CE.globalMap_change
#print axioms GlobalResolutions.Kernel.CE.globalMap_change

#check GlobalResolutions.Kernel.CE.globalMap_change_commutes
#print axioms GlobalResolutions.Kernel.CE.globalMap_change_commutes

#check GlobalResolutions.Kernel.CE.component
#print axioms GlobalResolutions.Kernel.CE.component

#check GlobalResolutions.Kernel.CE.componentEquiv
#print axioms GlobalResolutions.Kernel.CE.componentEquiv

#check GlobalResolutions.Kernel.CE.component_smul
#print axioms GlobalResolutions.Kernel.CE.component_smul

#check GlobalResolutions.Kernel.CE.componentEquiv_apply
#print axioms GlobalResolutions.Kernel.CE.componentEquiv_apply

#check GlobalResolutions.Kernel.CE.componentMap
#print axioms GlobalResolutions.Kernel.CE.componentMap

#check GlobalResolutions.Kernel.CE.componentMap_apply
#print axioms GlobalResolutions.Kernel.CE.componentMap_apply

#check GlobalResolutions.Kernel.CE.componentEquiv_along
#print axioms GlobalResolutions.Kernel.CE.componentEquiv_along

#check GlobalResolutions.Kernel.CE.tensorPair
#print axioms GlobalResolutions.Kernel.CE.tensorPair

#check GlobalResolutions.Kernel.CE.tensorPair_tmul
#print axioms GlobalResolutions.Kernel.CE.tensorPair_tmul

#check GlobalResolutions.Kernel.CE.tensorPair_map
#print axioms GlobalResolutions.Kernel.CE.tensorPair_map

#check GlobalResolutions.Kernel.CE.tensorPair_map_left
#print axioms GlobalResolutions.Kernel.CE.tensorPair_map_left

#check GlobalResolutions.Kernel.CE.Tensors
#print axioms GlobalResolutions.Kernel.CE.Tensors

#check GlobalResolutions.Kernel.CE.normalizedPair
#print axioms GlobalResolutions.Kernel.CE.normalizedPair

#check GlobalResolutions.Kernel.CE.normalizedPair_apply
#print axioms GlobalResolutions.Kernel.CE.normalizedPair_apply

#check GlobalResolutions.Kernel.CE.tensorValues
#print axioms GlobalResolutions.Kernel.CE.tensorValues

#check GlobalResolutions.Kernel.CE.tensorValues_apply
#print axioms GlobalResolutions.Kernel.CE.tensorValues_apply

#check GlobalResolutions.Kernel.CE.tensorMap
#print axioms GlobalResolutions.Kernel.CE.tensorMap

#check GlobalResolutions.Kernel.CE.tensorMap_coeff
#print axioms GlobalResolutions.Kernel.CE.tensorMap_coeff

#check GlobalResolutions.Kernel.CE.tensorMap_symbol
#print axioms GlobalResolutions.Kernel.CE.tensorMap_symbol

#check GlobalResolutions.Kernel.CE.tensorMap_unsigned
#print axioms GlobalResolutions.Kernel.CE.tensorMap_unsigned

#check GlobalResolutions.Kernel.CE.tensorMap_tmul
#print axioms GlobalResolutions.Kernel.CE.tensorMap_tmul

#check GlobalResolutions.Kernel.CE.tensorMap_injective
#print axioms GlobalResolutions.Kernel.CE.tensorMap_injective

#check GlobalResolutions.Kernel.CE.unique_tensor
#print axioms GlobalResolutions.Kernel.CE.unique_tensor

#check GlobalResolutions.Kernel.CE.changeTensor
#print axioms GlobalResolutions.Kernel.CE.changeTensor

#check GlobalResolutions.Kernel.CE.tensorMap_change
#print axioms GlobalResolutions.Kernel.CE.tensorMap_change

#check GlobalResolutions.Kernel.CE.lift_centralizer
#print axioms GlobalResolutions.Kernel.CE.lift_centralizer

#check GlobalResolutions.Kernel.CE.parity_mul
#print axioms GlobalResolutions.Kernel.CE.parity_mul

#check GlobalResolutions.Kernel.CE.parity_twice
#print axioms GlobalResolutions.Kernel.CE.parity_twice

#check GlobalResolutions.Kernel.CE.leibniz_mixed
#print axioms GlobalResolutions.Kernel.CE.leibniz_mixed

#check GlobalResolutions.Kernel.CE.parity_anticommute
#print axioms GlobalResolutions.Kernel.CE.parity_anticommute

#check GlobalResolutions.Kernel.CE.square_leibniz
#print axioms GlobalResolutions.Kernel.CE.square_leibniz

#check GlobalResolutions.Kernel.CE.jet
#print axioms GlobalResolutions.Kernel.CE.jet

#check GlobalResolutions.Kernel.CE.jet_one
#print axioms GlobalResolutions.Kernel.CE.jet_one

#check GlobalResolutions.Kernel.CE.jet_mul
#print axioms GlobalResolutions.Kernel.CE.jet_mul

#check GlobalResolutions.Kernel.CE.jet_entry
#print axioms GlobalResolutions.Kernel.CE.jet_entry

#check GlobalResolutions.Kernel.CE.jet_comm
#print axioms GlobalResolutions.Kernel.CE.jet_comm

#check GlobalResolutions.Kernel.CE.Rules
#print axioms GlobalResolutions.Kernel.CE.Rules

#check GlobalResolutions.Kernel.CE.Rules.base_one
#print axioms GlobalResolutions.Kernel.CE.Rules.base_one

#check GlobalResolutions.Kernel.CE.Rules.jetBase
#print axioms GlobalResolutions.Kernel.CE.Rules.jetBase

#check GlobalResolutions.Kernel.CE.Rules.jetSymbol
#print axioms GlobalResolutions.Kernel.CE.Rules.jetSymbol

#check GlobalResolutions.Kernel.CE.Rules.jetBase_apply
#print axioms GlobalResolutions.Kernel.CE.Rules.jetBase_apply

#check GlobalResolutions.Kernel.CE.Rules.jetSymbol_apply
#print axioms GlobalResolutions.Kernel.CE.Rules.jetSymbol_apply

#check GlobalResolutions.Kernel.CE.Rules.jet_exists
#print axioms GlobalResolutions.Kernel.CE.Rules.jet_exists

#check GlobalResolutions.Kernel.CE.Rules.jet_existsUnique
#print axioms GlobalResolutions.Kernel.CE.Rules.jet_existsUnique

#check GlobalResolutions.Kernel.CE.Rules.jetMap
#print axioms GlobalResolutions.Kernel.CE.Rules.jetMap

#check GlobalResolutions.Kernel.CE.Rules.jetMap_spec
#print axioms GlobalResolutions.Kernel.CE.Rules.jetMap_spec

#check GlobalResolutions.Kernel.CE.Rules.derivation
#print axioms GlobalResolutions.Kernel.CE.Rules.derivation

#check GlobalResolutions.Kernel.CE.Rules.derivation_coeff
#print axioms GlobalResolutions.Kernel.CE.Rules.derivation_coeff

#check GlobalResolutions.Kernel.CE.Rules.derivation_symbol
#print axioms GlobalResolutions.Kernel.CE.Rules.derivation_symbol

#check GlobalResolutions.Kernel.CE.Rules.jetMap_apply
#print axioms GlobalResolutions.Kernel.CE.Rules.jetMap_apply

#check GlobalResolutions.Kernel.CE.Rules.derivation_leibniz
#print axioms GlobalResolutions.Kernel.CE.Rules.derivation_leibniz

#check GlobalResolutions.Kernel.CE.Rules.derivation_degree
#print axioms GlobalResolutions.Kernel.CE.Rules.derivation_degree

#check GlobalResolutions.Kernel.CE.Rules.derivation_unique
#print axioms GlobalResolutions.Kernel.CE.Rules.derivation_unique

#check GlobalResolutions.Kernel.CE.Rules.square_iff
#print axioms GlobalResolutions.Kernel.CE.Rules.square_iff

#check GlobalResolutions.Kernel.CE.Rules.differential
#print axioms GlobalResolutions.Kernel.CE.Rules.differential

#check GlobalResolutions.Kernel.CE.linearPart
#print axioms GlobalResolutions.Kernel.CE.linearPart

#check GlobalResolutions.Kernel.CE.linearPart_of
#print axioms GlobalResolutions.Kernel.CE.linearPart_of

#check GlobalResolutions.Kernel.CE.linearPart_injective
#print axioms GlobalResolutions.Kernel.CE.linearPart_injective

#check GlobalResolutions.Kernel.CE.empty_generators
#print axioms GlobalResolutions.Kernel.CE.empty_generators

#check GlobalResolutions.Kernel.CE.zero_base
#print axioms GlobalResolutions.Kernel.CE.zero_base

#check GlobalResolutions.Kernel.CE.formSign
#print axioms GlobalResolutions.Kernel.CE.formSign

#check GlobalResolutions.Kernel.CE.formSign_zero
#print axioms GlobalResolutions.Kernel.CE.formSign_zero

#check GlobalResolutions.Kernel.CE.formSign_degree
#print axioms GlobalResolutions.Kernel.CE.formSign_degree

#check GlobalResolutions.Kernel.CE.formSign_succ
#print axioms GlobalResolutions.Kernel.CE.formSign_succ

#check GlobalResolutions.Kernel.CE.formSign_add
#print axioms GlobalResolutions.Kernel.CE.formSign_add

#check GlobalResolutions.Kernel.CE.formSign_xi
#print axioms GlobalResolutions.Kernel.CE.formSign_xi

#check GlobalResolutions.Kernel.CE.conjugate
#print axioms GlobalResolutions.Kernel.CE.conjugate

#check GlobalResolutions.Kernel.CE.rephase_commutes
#print axioms GlobalResolutions.Kernel.CE.rephase_commutes

#check GlobalResolutions.Kernel.CE.conjugate_apply
#print axioms GlobalResolutions.Kernel.CE.conjugate_apply

#check GlobalResolutions.Kernel.CE.family_above
#print axioms GlobalResolutions.Kernel.CE.family_above

#check GlobalResolutions.Kernel.CE.familyMap_ext
#print axioms GlobalResolutions.Kernel.CE.familyMap_ext

#check GlobalResolutions.Kernel.CE.global_above
#print axioms GlobalResolutions.Kernel.CE.global_above

#check GlobalResolutions.Kernel.CE.globalMap_ext
#print axioms GlobalResolutions.Kernel.CE.globalMap_ext

#check GlobalResolutions.Kernel.CE.open_comparison
#print axioms GlobalResolutions.Kernel.CE.open_comparison

#check GlobalResolutions.Kernel.CE.open_commutes_iff
#print axioms GlobalResolutions.Kernel.CE.open_commutes_iff

#check GlobalResolutions.Kernel.CE.sample
#print axioms GlobalResolutions.Kernel.CE.sample

#check GlobalResolutions.Kernel.CE.sample_tmul
#print axioms GlobalResolutions.Kernel.CE.sample_tmul

#check GlobalResolutions.Kernel.CE.sample_pair
#print axioms GlobalResolutions.Kernel.CE.sample_pair

#check GlobalResolutions.Kernel.CE.direction
#print axioms GlobalResolutions.Kernel.CE.direction

#check GlobalResolutions.Kernel.CE.direction_apply
#print axioms GlobalResolutions.Kernel.CE.direction_apply

#check GlobalResolutions.Kernel.CE.firstTensor
#print axioms GlobalResolutions.Kernel.CE.firstTensor

#check GlobalResolutions.Kernel.CE.firstTensor_pair
#print axioms GlobalResolutions.Kernel.CE.firstTensor_pair

#check GlobalResolutions.Kernel.CE.familyDirection
#print axioms GlobalResolutions.Kernel.CE.familyDirection

#check GlobalResolutions.Kernel.CE.familyDirection_apply
#print axioms GlobalResolutions.Kernel.CE.familyDirection_apply

#check GlobalResolutions.Kernel.CE.familyDirection_coeff
#print axioms GlobalResolutions.Kernel.CE.familyDirection_coeff

#check GlobalResolutions.Kernel.CE.familyOne
#print axioms GlobalResolutions.Kernel.CE.familyOne

#check GlobalResolutions.Kernel.CE.familyOne_pair
#print axioms GlobalResolutions.Kernel.CE.familyOne_pair

#check GlobalResolutions.Kernel.CE.familyTensor_commutes_iff
#print axioms GlobalResolutions.Kernel.CE.familyTensor_commutes_iff

#check GlobalResolutions.Kernel.CE.globalDirection
#print axioms GlobalResolutions.Kernel.CE.globalDirection

#check GlobalResolutions.Kernel.CE.globalDirection_apply
#print axioms GlobalResolutions.Kernel.CE.globalDirection_apply

#check GlobalResolutions.Kernel.CE.globalDirection_coeff
#print axioms GlobalResolutions.Kernel.CE.globalDirection_coeff

#check GlobalResolutions.Kernel.CE.globalOne
#print axioms GlobalResolutions.Kernel.CE.globalOne

#check GlobalResolutions.Kernel.CE.globalOne_pair
#print axioms GlobalResolutions.Kernel.CE.globalOne_pair

#check GlobalResolutions.Kernel.CE.globalTensor_commutes_iff
#print axioms GlobalResolutions.Kernel.CE.globalTensor_commutes_iff

#check GlobalResolutions.Kernel.CE.existsUnique_tensorPair_iff
#print axioms GlobalResolutions.Kernel.CE.existsUnique_tensorPair_iff

#check GlobalResolutions.Kernel.CE.dual_eq_sum_proj
#print axioms GlobalResolutions.Kernel.CE.dual_eq_sum_proj

#check GlobalResolutions.Kernel.CE.dual_map_eq_sum_proj
#print axioms GlobalResolutions.Kernel.CE.dual_map_eq_sum_proj

#check GlobalResolutions.Kernel.CE.dual_range_iff
#print axioms GlobalResolutions.Kernel.CE.dual_range_iff

#check GlobalResolutions.Kernel.CE.Fiber
#print axioms GlobalResolutions.Kernel.CE.Fiber

#check GlobalResolutions.Kernel.CE.Fiber.instAddCommGroup
#print axioms GlobalResolutions.Kernel.CE.Fiber.instAddCommGroup

#check GlobalResolutions.Kernel.CE.Fiber.instModule
#print axioms GlobalResolutions.Kernel.CE.Fiber.instModule

#check GlobalResolutions.Kernel.CE.Fiber.instFinite
#print axioms GlobalResolutions.Kernel.CE.Fiber.instFinite

#check GlobalResolutions.Kernel.CE.Fiber.sectionValue
#print axioms GlobalResolutions.Kernel.CE.Fiber.sectionValue

#check GlobalResolutions.Kernel.CE.Fiber.sectionValue_smul
#print axioms GlobalResolutions.Kernel.CE.Fiber.sectionValue_smul

#check GlobalResolutions.Kernel.CE.Fiber.test
#print axioms GlobalResolutions.Kernel.CE.Fiber.test

#check GlobalResolutions.Kernel.CE.Fiber.test_sectionValue
#print axioms GlobalResolutions.Kernel.CE.Fiber.test_sectionValue

#check GlobalResolutions.Kernel.CE.Fiber.covector_ext
#print axioms GlobalResolutions.Kernel.CE.Fiber.covector_ext

#check GlobalResolutions.Kernel.CE.Fiber.test_add
#print axioms GlobalResolutions.Kernel.CE.Fiber.test_add

#check GlobalResolutions.Kernel.CE.Fiber.test_smul
#print axioms GlobalResolutions.Kernel.CE.Fiber.test_smul

#check GlobalResolutions.Kernel.CE.Fiber.test_surjective
#print axioms GlobalResolutions.Kernel.CE.Fiber.test_surjective

#check GlobalResolutions.Kernel.CE.Fiber.split
#print axioms GlobalResolutions.Kernel.CE.Fiber.split

#check GlobalResolutions.Kernel.CE.Fiber.test_eq_pair
#print axioms GlobalResolutions.Kernel.CE.Fiber.test_eq_pair

#check GlobalResolutions.Kernel.CE.Fiber.ext
#print axioms GlobalResolutions.Kernel.CE.Fiber.ext

#check GlobalResolutions.Kernel.CE.Fiber.sample
#print axioms GlobalResolutions.Kernel.CE.Fiber.sample

#check GlobalResolutions.Kernel.CE.Fiber.sample_tmul
#print axioms GlobalResolutions.Kernel.CE.Fiber.sample_tmul

#check GlobalResolutions.Kernel.CE.Fiber.sample_test
#print axioms GlobalResolutions.Kernel.CE.Fiber.sample_test

#check GlobalResolutions.Kernel.Bar.ScalarSlice.alternating
#print axioms GlobalResolutions.Kernel.Bar.ScalarSlice.alternating

#check GlobalResolutions.Kernel.Bar.ScalarSlice.value
#print axioms GlobalResolutions.Kernel.Bar.ScalarSlice.value

#check GlobalResolutions.Kernel.Bar.ScalarSlice.value_apply
#print axioms GlobalResolutions.Kernel.Bar.ScalarSlice.value_apply

#check GlobalResolutions.Kernel.Bar.ScalarSlice.alternating_ofForm
#print axioms GlobalResolutions.Kernel.Bar.ScalarSlice.alternating_ofForm

#check GlobalResolutions.Kernel.Bar.ScalarSlice.value_ofForm
#print axioms GlobalResolutions.Kernel.Bar.ScalarSlice.value_ofForm

#check GlobalResolutions.Kernel.Bar.ScalarSlice.ext_value
#print axioms GlobalResolutions.Kernel.Bar.ScalarSlice.ext_value

#check GlobalResolutions.Kernel.Bar.ScalarSlice.value_zero
#print axioms GlobalResolutions.Kernel.Bar.ScalarSlice.value_zero

#check GlobalResolutions.Kernel.Bar.ScalarSlice.value_one
#print axioms GlobalResolutions.Kernel.Bar.ScalarSlice.value_one

#check GlobalResolutions.Kernel.Bar.ScalarSlice.value_above
#print axioms GlobalResolutions.Kernel.Bar.ScalarSlice.value_above

#check GlobalResolutions.Kernel.Bar.ScalarSlice.value_mul
#print axioms GlobalResolutions.Kernel.Bar.ScalarSlice.value_mul

#check GlobalResolutions.Kernel.Bar.ScalarSlice.value_relabel
#print axioms GlobalResolutions.Kernel.Bar.ScalarSlice.value_relabel

#check GlobalResolutions.Kernel.Bar.ScalarSlice.alternating_pullback
#print axioms GlobalResolutions.Kernel.Bar.ScalarSlice.alternating_pullback

#check GlobalResolutions.Kernel.Bar.ScalarSlice.value_pullback
#print axioms GlobalResolutions.Kernel.Bar.ScalarSlice.value_pullback

#check GlobalResolutions.Kernel.Bar.ScalarFamily.alternating
#print axioms GlobalResolutions.Kernel.Bar.ScalarFamily.alternating

#check GlobalResolutions.Kernel.Bar.ScalarFamily.value
#print axioms GlobalResolutions.Kernel.Bar.ScalarFamily.value

#check GlobalResolutions.Kernel.Bar.ScalarFamily.value_apply
#print axioms GlobalResolutions.Kernel.Bar.ScalarFamily.value_apply

#check GlobalResolutions.Kernel.Bar.ScalarFamily.alternating_ofForm
#print axioms GlobalResolutions.Kernel.Bar.ScalarFamily.alternating_ofForm

#check GlobalResolutions.Kernel.Bar.ScalarFamily.value_ofForm
#print axioms GlobalResolutions.Kernel.Bar.ScalarFamily.value_ofForm

#check GlobalResolutions.Kernel.Bar.ScalarFamily.ext_value
#print axioms GlobalResolutions.Kernel.Bar.ScalarFamily.ext_value

#check GlobalResolutions.Kernel.Bar.ScalarFamily.value_zero
#print axioms GlobalResolutions.Kernel.Bar.ScalarFamily.value_zero

#check GlobalResolutions.Kernel.Bar.ScalarFamily.value_one
#print axioms GlobalResolutions.Kernel.Bar.ScalarFamily.value_one

#check GlobalResolutions.Kernel.Bar.ScalarFamily.value_above
#print axioms GlobalResolutions.Kernel.Bar.ScalarFamily.value_above

#check GlobalResolutions.Kernel.Bar.ScalarFamily.value_mul
#print axioms GlobalResolutions.Kernel.Bar.ScalarFamily.value_mul

#check GlobalResolutions.Kernel.Bar.ScalarFamily.value_pullback
#print axioms GlobalResolutions.Kernel.Bar.ScalarFamily.value_pullback

#check GlobalResolutions.Kernel.Bar.ScalarFamily.value_change
#print axioms GlobalResolutions.Kernel.Bar.ScalarFamily.value_change

#check GlobalResolutions.Kernel.Bar.ManifoldScalar.alternating
#print axioms GlobalResolutions.Kernel.Bar.ManifoldScalar.alternating

#check GlobalResolutions.Kernel.Bar.ManifoldScalar.value
#print axioms GlobalResolutions.Kernel.Bar.ManifoldScalar.value

#check GlobalResolutions.Kernel.Bar.ManifoldScalar.value_apply
#print axioms GlobalResolutions.Kernel.Bar.ManifoldScalar.value_apply

#check GlobalResolutions.Kernel.Bar.ManifoldScalar.alternating_ofForm
#print axioms GlobalResolutions.Kernel.Bar.ManifoldScalar.alternating_ofForm

#check GlobalResolutions.Kernel.Bar.ManifoldScalar.value_ofForm
#print axioms GlobalResolutions.Kernel.Bar.ManifoldScalar.value_ofForm

#check GlobalResolutions.Kernel.Bar.ManifoldScalar.ext_value
#print axioms GlobalResolutions.Kernel.Bar.ManifoldScalar.ext_value

#check GlobalResolutions.Kernel.Bar.ManifoldScalar.value_zero
#print axioms GlobalResolutions.Kernel.Bar.ManifoldScalar.value_zero

#check GlobalResolutions.Kernel.Bar.ManifoldScalar.value_one
#print axioms GlobalResolutions.Kernel.Bar.ManifoldScalar.value_one

#check GlobalResolutions.Kernel.Bar.ManifoldScalar.value_above
#print axioms GlobalResolutions.Kernel.Bar.ManifoldScalar.value_above

#check GlobalResolutions.Kernel.Bar.ManifoldScalar.value_mul
#print axioms GlobalResolutions.Kernel.Bar.ManifoldScalar.value_mul

#check GlobalResolutions.Kernel.Bar.ManifoldScalar.value_pullback
#print axioms GlobalResolutions.Kernel.Bar.ManifoldScalar.value_pullback

#check GlobalResolutions.Kernel.Bar.ManifoldScalar.value_change
#print axioms GlobalResolutions.Kernel.Bar.ManifoldScalar.value_change

#check GlobalResolutions.Kernel.Bar.ScalarFamily.exists_value_iff
#print axioms GlobalResolutions.Kernel.Bar.ScalarFamily.exists_value_iff

#check GlobalResolutions.Kernel.Bar.ManifoldScalar.exists_value_iff
#print axioms GlobalResolutions.Kernel.Bar.ManifoldScalar.exists_value_iff

#check GlobalResolutions.Kernel.Bar.MCFunctions.joint_pi_iff
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.joint_pi_iff

#check GlobalResolutions.Kernel.Bar.MCFunctions.chartJoint_pi_iff
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.chartJoint_pi_iff

#check GlobalResolutions.Kernel.Bar.MCFunctions.joint_alternating_pi_iff
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.joint_alternating_pi_iff

#check GlobalResolutions.Kernel.Bar.MCFunctions.chartJoint_alternating_pi_iff
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.chartJoint_alternating_pi_iff

#check GlobalResolutions.Kernel.CE.FiberForm
#print axioms GlobalResolutions.Kernel.CE.FiberForm

#check GlobalResolutions.Kernel.CE.FiberForm.contract
#print axioms GlobalResolutions.Kernel.CE.FiberForm.contract

#check GlobalResolutions.Kernel.CE.FiberForm.ext
#print axioms GlobalResolutions.Kernel.CE.FiberForm.ext

#check GlobalResolutions.Kernel.CE.FiberForm.evaluate
#print axioms GlobalResolutions.Kernel.CE.FiberForm.evaluate

#check GlobalResolutions.Kernel.CE.FiberForm.evaluate_tmul
#print axioms GlobalResolutions.Kernel.CE.FiberForm.evaluate_tmul

#check GlobalResolutions.Kernel.CE.FiberForm.evaluate_add
#print axioms GlobalResolutions.Kernel.CE.FiberForm.evaluate_add

#check GlobalResolutions.Kernel.CE.FiberForm.contract_evaluate
#print axioms GlobalResolutions.Kernel.CE.FiberForm.contract_evaluate

#check GlobalResolutions.Kernel.CE.FiberForm.existsUnique_iff
#print axioms GlobalResolutions.Kernel.CE.FiberForm.existsUnique_iff

#check GlobalResolutions.Kernel.CE.FiberForm.contractions_iff_coordinates
#print axioms GlobalResolutions.Kernel.CE.FiberForm.contractions_iff_coordinates

#check GlobalResolutions.Kernel.CE.FiberForm.pull
#print axioms GlobalResolutions.Kernel.CE.FiberForm.pull

#check GlobalResolutions.Kernel.CE.FiberForm.pull_apply
#print axioms GlobalResolutions.Kernel.CE.FiberForm.pull_apply

#check GlobalResolutions.Kernel.CE.FiberForm.pull_id
#print axioms GlobalResolutions.Kernel.CE.FiberForm.pull_id

#check GlobalResolutions.Kernel.CE.FiberForm.pull_comp
#print axioms GlobalResolutions.Kernel.CE.FiberForm.pull_comp

#check GlobalResolutions.Kernel.CE.FiberForm.evaluate_pull
#print axioms GlobalResolutions.Kernel.CE.FiberForm.evaluate_pull

#check GlobalResolutions.Kernel.CE.FiberForm.coordinates
#print axioms GlobalResolutions.Kernel.CE.FiberForm.coordinates

#check GlobalResolutions.Kernel.CE.FiberForm.coordinates_fixed
#print axioms GlobalResolutions.Kernel.CE.FiberForm.coordinates_fixed

#check GlobalResolutions.Kernel.CE.FiberForm.coordinates_injective
#print axioms GlobalResolutions.Kernel.CE.FiberForm.coordinates_injective

#check GlobalResolutions.Kernel.CE.FiberForm.existsUnique_coordinates_iff
#print axioms GlobalResolutions.Kernel.CE.FiberForm.existsUnique_coordinates_iff

#check GlobalResolutions.Kernel.CE.FiberForm.SmoothOn
#print axioms GlobalResolutions.Kernel.CE.FiberForm.SmoothOn

#check GlobalResolutions.Kernel.CE.FiberForm.SmoothIn
#print axioms GlobalResolutions.Kernel.CE.FiberForm.SmoothIn

#check GlobalResolutions.Kernel.CE.FiberForm.restrict
#print axioms GlobalResolutions.Kernel.CE.FiberForm.restrict

#check GlobalResolutions.Kernel.CE.FiberForm.SmoothOn.restrict
#print axioms GlobalResolutions.Kernel.CE.FiberForm.SmoothOn.restrict

#check GlobalResolutions.Kernel.CE.FiberForm.smoothOn_iff_restrict
#print axioms GlobalResolutions.Kernel.CE.FiberForm.smoothOn_iff_restrict

#check GlobalResolutions.Kernel.CE.FiberForm.gluing
#print axioms GlobalResolutions.Kernel.CE.FiberForm.gluing

#check GlobalResolutions.Kernel.CE.FiberForm.smoothIn_iff_chart
#print axioms GlobalResolutions.Kernel.CE.FiberForm.smoothIn_iff_chart

#check GlobalResolutions.Kernel.CE.FiberForm.smoothIn_of_chart
#print axioms GlobalResolutions.Kernel.CE.FiberForm.smoothIn_of_chart

#check GlobalResolutions.Kernel.CE.fiberPoint
#print axioms GlobalResolutions.Kernel.CE.fiberPoint

#check GlobalResolutions.Kernel.CE.fiberPoint_apply
#print axioms GlobalResolutions.Kernel.CE.fiberPoint_apply

#check GlobalResolutions.Kernel.CE.fiberPoint_surjective
#print axioms GlobalResolutions.Kernel.CE.fiberPoint_surjective

#check GlobalResolutions.Kernel.CE.point_test_surjective
#print axioms GlobalResolutions.Kernel.CE.point_test_surjective

#check GlobalResolutions.Kernel.CE.Along
#print axioms GlobalResolutions.Kernel.CE.Along

#check GlobalResolutions.Kernel.CE.familyPart
#print axioms GlobalResolutions.Kernel.CE.familyPart

#check GlobalResolutions.Kernel.CE.familyRead
#print axioms GlobalResolutions.Kernel.CE.familyRead

#check GlobalResolutions.Kernel.CE.familyRead_apply
#print axioms GlobalResolutions.Kernel.CE.familyRead_apply

#check GlobalResolutions.Kernel.CE.familyRead_smul
#print axioms GlobalResolutions.Kernel.CE.familyRead_smul

#check GlobalResolutions.Kernel.CE.familyRead_ext
#print axioms GlobalResolutions.Kernel.CE.familyRead_ext

#check GlobalResolutions.Kernel.CE.familyRead_iff
#print axioms GlobalResolutions.Kernel.CE.familyRead_iff

#check GlobalResolutions.Kernel.CE.globalPart
#print axioms GlobalResolutions.Kernel.CE.globalPart

#check GlobalResolutions.Kernel.CE.globalRead
#print axioms GlobalResolutions.Kernel.CE.globalRead

#check GlobalResolutions.Kernel.CE.globalRead_apply
#print axioms GlobalResolutions.Kernel.CE.globalRead_apply

#check GlobalResolutions.Kernel.CE.globalRead_smul
#print axioms GlobalResolutions.Kernel.CE.globalRead_smul

#check GlobalResolutions.Kernel.CE.globalRead_ext
#print axioms GlobalResolutions.Kernel.CE.globalRead_ext

#check GlobalResolutions.Kernel.CE.globalRead_iff
#print axioms GlobalResolutions.Kernel.CE.globalRead_iff

#check GlobalResolutions.Kernel.CE.Fiber.sectionValue_surjective
#print axioms GlobalResolutions.Kernel.CE.Fiber.sectionValue_surjective

#check GlobalResolutions.Kernel.CE.Fiber.dualEquiv
#print axioms GlobalResolutions.Kernel.CE.Fiber.dualEquiv

#check GlobalResolutions.Kernel.CE.Fiber.dualEquiv_sectionValue
#print axioms GlobalResolutions.Kernel.CE.Fiber.dualEquiv_sectionValue

#check GlobalResolutions.Kernel.CE.FiberForm.evaluate_injective
#print axioms GlobalResolutions.Kernel.CE.FiberForm.evaluate_injective

#check GlobalResolutions.Kernel.CE.FiberForm.smooth_evaluate
#print axioms GlobalResolutions.Kernel.CE.FiberForm.smooth_evaluate

#check GlobalResolutions.Kernel.CE.FiberForm.evaluateEquiv
#print axioms GlobalResolutions.Kernel.CE.FiberForm.evaluateEquiv

#check GlobalResolutions.Kernel.CE.familyForm
#print axioms GlobalResolutions.Kernel.CE.familyForm

#check GlobalResolutions.Kernel.CE.familyForm_tmul
#print axioms GlobalResolutions.Kernel.CE.familyForm_tmul

#check GlobalResolutions.Kernel.CE.familyForm_range
#print axioms GlobalResolutions.Kernel.CE.familyForm_range

#check GlobalResolutions.Kernel.CE.familyForm_contract
#print axioms GlobalResolutions.Kernel.CE.familyForm_contract

#check GlobalResolutions.Kernel.CE.familyForm_existsUnique_iff
#print axioms GlobalResolutions.Kernel.CE.familyForm_existsUnique_iff

#check GlobalResolutions.Kernel.CE.familyFormEquiv
#print axioms GlobalResolutions.Kernel.CE.familyFormEquiv

#check GlobalResolutions.Kernel.CE.familyFormEquiv_apply
#print axioms GlobalResolutions.Kernel.CE.familyFormEquiv_apply

#check GlobalResolutions.Kernel.CE.familyFormEquiv_symm
#print axioms GlobalResolutions.Kernel.CE.familyFormEquiv_symm

#check GlobalResolutions.Kernel.CE.globalForm
#print axioms GlobalResolutions.Kernel.CE.globalForm

#check GlobalResolutions.Kernel.CE.globalForm_tmul
#print axioms GlobalResolutions.Kernel.CE.globalForm_tmul

#check GlobalResolutions.Kernel.CE.globalForm_range
#print axioms GlobalResolutions.Kernel.CE.globalForm_range

#check GlobalResolutions.Kernel.CE.globalForm_contract
#print axioms GlobalResolutions.Kernel.CE.globalForm_contract

#check GlobalResolutions.Kernel.CE.globalForm_existsUnique_iff
#print axioms GlobalResolutions.Kernel.CE.globalForm_existsUnique_iff

#check GlobalResolutions.Kernel.CE.globalFormEquiv
#print axioms GlobalResolutions.Kernel.CE.globalFormEquiv

#check GlobalResolutions.Kernel.CE.globalFormEquiv_apply
#print axioms GlobalResolutions.Kernel.CE.globalFormEquiv_apply

#check GlobalResolutions.Kernel.CE.globalFormEquiv_symm
#print axioms GlobalResolutions.Kernel.CE.globalFormEquiv_symm

#check GlobalResolutions.Kernel.Bar.ManifoldParameter.openInclusion
#print axioms GlobalResolutions.Kernel.Bar.ManifoldParameter.openInclusion

#check GlobalResolutions.Kernel.CE.FiberForm.restrictOpen
#print axioms GlobalResolutions.Kernel.CE.FiberForm.restrictOpen

#check GlobalResolutions.Kernel.CE.FiberForm.SmoothIn.restrictOpen
#print axioms GlobalResolutions.Kernel.CE.FiberForm.SmoothIn.restrictOpen

#check GlobalResolutions.Kernel.CE.FiberForm.smoothIn_iff_restrictOpen
#print axioms GlobalResolutions.Kernel.CE.FiberForm.smoothIn_iff_restrictOpen

#check GlobalResolutions.Kernel.CE.FiberForm.gluingOpen
#print axioms GlobalResolutions.Kernel.CE.FiberForm.gluingOpen

#check GlobalResolutions.Kernel.CE.FiberForm.SmoothColumns
#print axioms GlobalResolutions.Kernel.CE.FiberForm.SmoothColumns

#check GlobalResolutions.Kernel.CE.FiberForm.smoothColumns_iff_entries
#print axioms GlobalResolutions.Kernel.CE.FiberForm.smoothColumns_iff_entries

#check GlobalResolutions.Kernel.CE.FiberForm.SmoothColumns.mulVec
#print axioms GlobalResolutions.Kernel.CE.FiberForm.SmoothColumns.mulVec

#check GlobalResolutions.Kernel.CE.FiberForm.joint_mulVec
#print axioms GlobalResolutions.Kernel.CE.FiberForm.joint_mulVec

#check GlobalResolutions.Kernel.CE.FiberForm.SmoothColumns.mulVec_of_extends
#print axioms GlobalResolutions.Kernel.CE.FiberForm.SmoothColumns.mulVec_of_extends

#check GlobalResolutions.Kernel.CE.FiberForm.smoothColumns_iff_frame
#print axioms GlobalResolutions.Kernel.CE.FiberForm.smoothColumns_iff_frame

#check GlobalResolutions.Kernel.CE.FiberForm.frame_apply
#print axioms GlobalResolutions.Kernel.CE.FiberForm.frame_apply

#check GlobalResolutions.Kernel.CE.FiberForm.exists_frameEquiv
#print axioms GlobalResolutions.Kernel.CE.FiberForm.exists_frameEquiv

#check GlobalResolutions.Kernel.CE.FiberForm.smoothColumns_iff_frameEquiv
#print axioms GlobalResolutions.Kernel.CE.FiberForm.smoothColumns_iff_frameEquiv

#check GlobalResolutions.Kernel.CE.exists_local_frame
#print axioms GlobalResolutions.Kernel.CE.exists_local_frame

#check GlobalResolutions.Kernel.CE.FiberForm.existsUnique_projected_iff
#print axioms GlobalResolutions.Kernel.CE.FiberForm.existsUnique_projected_iff

#check GlobalResolutions.Kernel.CE.FiberForm.ChartColumns
#print axioms GlobalResolutions.Kernel.CE.FiberForm.ChartColumns

#check GlobalResolutions.Kernel.CE.FiberForm.chartColumns_iff_entries
#print axioms GlobalResolutions.Kernel.CE.FiberForm.chartColumns_iff_entries

#check GlobalResolutions.Kernel.CE.FiberForm.ChartColumns.chart
#print axioms GlobalResolutions.Kernel.CE.FiberForm.ChartColumns.chart

#check GlobalResolutions.Kernel.CE.smoothOn_iff_coordinates
#print axioms GlobalResolutions.Kernel.CE.smoothOn_iff_coordinates

#check GlobalResolutions.Kernel.CE.familyForm_projected_iff
#print axioms GlobalResolutions.Kernel.CE.familyForm_projected_iff

#check GlobalResolutions.Kernel.CE.smoothIn_iff_coordinates
#print axioms GlobalResolutions.Kernel.CE.smoothIn_iff_coordinates

#check GlobalResolutions.Kernel.CE.globalForm_projected_iff
#print axioms GlobalResolutions.Kernel.CE.globalForm_projected_iff

#check GlobalResolutions.Kernel.Bar.MCFunctions.Joint.asManifold
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.Joint.asManifold

#check GlobalResolutions.Kernel.Bar.MCFunctions.value_asManifold
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.value_asManifold

#check GlobalResolutions.Kernel.CE.FiberForm.smoothOn_iff_smoothIn
#print axioms GlobalResolutions.Kernel.CE.FiberForm.smoothOn_iff_smoothIn

#check GlobalResolutions.Kernel.CE.globalRead_asManifold
#print axioms GlobalResolutions.Kernel.CE.globalRead_asManifold

#check GlobalResolutions.Kernel.CE.globalForm_asManifold
#print axioms GlobalResolutions.Kernel.CE.globalForm_asManifold

#check GlobalResolutions.Kernel.CE.smoothOn_iff_frame
#print axioms GlobalResolutions.Kernel.CE.smoothOn_iff_frame

#check GlobalResolutions.Kernel.CE.exists_family_frame
#print axioms GlobalResolutions.Kernel.CE.exists_family_frame

#check GlobalResolutions.Kernel.CE.smoothIn_iff_common_chart
#print axioms GlobalResolutions.Kernel.CE.smoothIn_iff_common_chart

#check GlobalResolutions.Kernel.CE.existsUnique_section_iff_coordinates
#print axioms GlobalResolutions.Kernel.CE.existsUnique_section_iff_coordinates

#check GlobalResolutions.Kernel.CE.existsUnique_section_iff
#print axioms GlobalResolutions.Kernel.CE.existsUnique_section_iff

#check GlobalResolutions.Kernel.CE.FiberForm.above
#print axioms GlobalResolutions.Kernel.CE.FiberForm.above

#check GlobalResolutions.Kernel.CE.familyTensor_above
#print axioms GlobalResolutions.Kernel.CE.familyTensor_above

#check GlobalResolutions.Kernel.CE.familyForm_tmul_zero
#print axioms GlobalResolutions.Kernel.CE.familyForm_tmul_zero

#check GlobalResolutions.Kernel.CE.globalTensor_above
#print axioms GlobalResolutions.Kernel.CE.globalTensor_above

#check GlobalResolutions.Kernel.CE.globalForm_tmul_zero
#print axioms GlobalResolutions.Kernel.CE.globalForm_tmul_zero

#check GlobalResolutions.Kernel.CE.familyPullback
#print axioms GlobalResolutions.Kernel.CE.familyPullback

#check GlobalResolutions.Kernel.CE.familyForm_pullback
#print axioms GlobalResolutions.Kernel.CE.familyForm_pullback

#check GlobalResolutions.Kernel.CE.familyChange
#print axioms GlobalResolutions.Kernel.CE.familyChange

#check GlobalResolutions.Kernel.CE.familyForm_change
#print axioms GlobalResolutions.Kernel.CE.familyForm_change

#check GlobalResolutions.Kernel.CE.familyFormEquiv_symm_pullback_iff
#print axioms GlobalResolutions.Kernel.CE.familyFormEquiv_symm_pullback_iff

#check GlobalResolutions.Kernel.CE.familyFormEquiv_symm_change_iff
#print axioms GlobalResolutions.Kernel.CE.familyFormEquiv_symm_change_iff

#check GlobalResolutions.Kernel.CE.globalPullback
#print axioms GlobalResolutions.Kernel.CE.globalPullback

#check GlobalResolutions.Kernel.CE.globalForm_pullback
#print axioms GlobalResolutions.Kernel.CE.globalForm_pullback

#check GlobalResolutions.Kernel.CE.globalChange
#print axioms GlobalResolutions.Kernel.CE.globalChange

#check GlobalResolutions.Kernel.CE.globalForm_change
#print axioms GlobalResolutions.Kernel.CE.globalForm_change

#check GlobalResolutions.Kernel.CE.globalFormEquiv_symm_pullback_iff
#print axioms GlobalResolutions.Kernel.CE.globalFormEquiv_symm_pullback_iff

#check GlobalResolutions.Kernel.CE.globalFormEquiv_symm_change_iff
#print axioms GlobalResolutions.Kernel.CE.globalFormEquiv_symm_change_iff

#check GlobalResolutions.Kernel.CE.Fiber.test_xi
#print axioms GlobalResolutions.Kernel.CE.Fiber.test_xi

#check GlobalResolutions.Kernel.CE.FiberForm.contract_xi
#print axioms GlobalResolutions.Kernel.CE.FiberForm.contract_xi

#check GlobalResolutions.Kernel.CE.FamilyFields
#print axioms GlobalResolutions.Kernel.CE.FamilyFields

#check GlobalResolutions.Kernel.CE.familyFieldsEquiv
#print axioms GlobalResolutions.Kernel.CE.familyFieldsEquiv

#check GlobalResolutions.Kernel.CE.familyFieldsEquiv_apply
#print axioms GlobalResolutions.Kernel.CE.familyFieldsEquiv_apply

#check GlobalResolutions.Kernel.CE.familyFieldsEquiv_symm
#print axioms GlobalResolutions.Kernel.CE.familyFieldsEquiv_symm

#check GlobalResolutions.Kernel.CE.familyFormMap
#print axioms GlobalResolutions.Kernel.CE.familyFormMap

#check GlobalResolutions.Kernel.CE.familyFormMap_coeff
#print axioms GlobalResolutions.Kernel.CE.familyFormMap_coeff

#check GlobalResolutions.Kernel.CE.familyFormMap_unsigned
#print axioms GlobalResolutions.Kernel.CE.familyFormMap_unsigned

#check GlobalResolutions.Kernel.CE.familyFormMap_symbol
#print axioms GlobalResolutions.Kernel.CE.familyFormMap_symbol

#check GlobalResolutions.Kernel.CE.unique_familyFormMap
#print axioms GlobalResolutions.Kernel.CE.unique_familyFormMap

#check GlobalResolutions.Kernel.CE.GlobalFields
#print axioms GlobalResolutions.Kernel.CE.GlobalFields

#check GlobalResolutions.Kernel.CE.globalFieldsEquiv
#print axioms GlobalResolutions.Kernel.CE.globalFieldsEquiv

#check GlobalResolutions.Kernel.CE.globalFieldsEquiv_apply
#print axioms GlobalResolutions.Kernel.CE.globalFieldsEquiv_apply

#check GlobalResolutions.Kernel.CE.globalFieldsEquiv_symm
#print axioms GlobalResolutions.Kernel.CE.globalFieldsEquiv_symm

#check GlobalResolutions.Kernel.CE.globalFormMap
#print axioms GlobalResolutions.Kernel.CE.globalFormMap

#check GlobalResolutions.Kernel.CE.globalFormMap_coeff
#print axioms GlobalResolutions.Kernel.CE.globalFormMap_coeff

#check GlobalResolutions.Kernel.CE.globalFormMap_unsigned
#print axioms GlobalResolutions.Kernel.CE.globalFormMap_unsigned

#check GlobalResolutions.Kernel.CE.globalFormMap_symbol
#print axioms GlobalResolutions.Kernel.CE.globalFormMap_symbol

#check GlobalResolutions.Kernel.CE.unique_globalFormMap
#print axioms GlobalResolutions.Kernel.CE.unique_globalFormMap

#check GlobalResolutions.Kernel.CE.componentMul
#print axioms GlobalResolutions.Kernel.CE.componentMul

#check GlobalResolutions.Kernel.CE.componentMul_apply
#print axioms GlobalResolutions.Kernel.CE.componentMul_apply

#check GlobalResolutions.Kernel.CE.Fiber.sample_smul
#print axioms GlobalResolutions.Kernel.CE.Fiber.sample_smul

#check GlobalResolutions.Kernel.CE.Fiber.sample_mul
#print axioms GlobalResolutions.Kernel.CE.Fiber.sample_mul

#check GlobalResolutions.Kernel.CE.familyMul
#print axioms GlobalResolutions.Kernel.CE.familyMul

#check GlobalResolutions.Kernel.CE.familyMul_apply
#print axioms GlobalResolutions.Kernel.CE.familyMul_apply

#check GlobalResolutions.Kernel.CE.familyForm_mul
#print axioms GlobalResolutions.Kernel.CE.familyForm_mul

#check GlobalResolutions.Kernel.CE.globalMul
#print axioms GlobalResolutions.Kernel.CE.globalMul

#check GlobalResolutions.Kernel.CE.globalMul_apply
#print axioms GlobalResolutions.Kernel.CE.globalMul_apply

#check GlobalResolutions.Kernel.CE.globalForm_mul
#print axioms GlobalResolutions.Kernel.CE.globalForm_mul

#check GlobalResolutions.Kernel.CE.familyForm_first
#print axioms GlobalResolutions.Kernel.CE.familyForm_first

#check GlobalResolutions.Kernel.CE.familyFormMap_commutes_iff
#print axioms GlobalResolutions.Kernel.CE.familyFormMap_commutes_iff

#check GlobalResolutions.Kernel.CE.globalForm_first
#print axioms GlobalResolutions.Kernel.CE.globalForm_first

#check GlobalResolutions.Kernel.CE.globalFormMap_commutes_iff
#print axioms GlobalResolutions.Kernel.CE.globalFormMap_commutes_iff

#check GlobalResolutions.Kernel.Bar.MCFunctions.joint_alternating_iff_apply
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.joint_alternating_iff_apply

#check GlobalResolutions.Kernel.Bar.MCFunctions.chartJoint_alternating_iff_apply
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.chartJoint_alternating_iff_apply

#check GlobalResolutions.Kernel.CE.FiberForm.smoothOn_iff_apply
#print axioms GlobalResolutions.Kernel.CE.FiberForm.smoothOn_iff_apply

#check GlobalResolutions.Kernel.CE.FiberForm.smoothIn_iff_apply
#print axioms GlobalResolutions.Kernel.CE.FiberForm.smoothIn_iff_apply

#check GlobalResolutions.Kernel.CE.FiberForm.SmoothOn.simplex
#print axioms GlobalResolutions.Kernel.CE.FiberForm.SmoothOn.simplex

#check GlobalResolutions.Kernel.CE.FiberForm.SmoothOn.change
#print axioms GlobalResolutions.Kernel.CE.FiberForm.SmoothOn.change

#check GlobalResolutions.Kernel.CE.FiberForm.SmoothIn.simplex
#print axioms GlobalResolutions.Kernel.CE.FiberForm.SmoothIn.simplex

#check GlobalResolutions.Kernel.CE.FiberForm.SmoothIn.change
#print axioms GlobalResolutions.Kernel.CE.FiberForm.SmoothIn.change

#check GlobalResolutions.Kernel.CE.familyFieldsPullback
#print axioms GlobalResolutions.Kernel.CE.familyFieldsPullback

#check GlobalResolutions.Kernel.CE.familyFieldsChange
#print axioms GlobalResolutions.Kernel.CE.familyFieldsChange

#check GlobalResolutions.Kernel.CE.familyFieldsEquiv_pullback
#print axioms GlobalResolutions.Kernel.CE.familyFieldsEquiv_pullback

#check GlobalResolutions.Kernel.CE.familyFormMap_pullback
#print axioms GlobalResolutions.Kernel.CE.familyFormMap_pullback

#check GlobalResolutions.Kernel.CE.familyFieldsEquiv_change
#print axioms GlobalResolutions.Kernel.CE.familyFieldsEquiv_change

#check GlobalResolutions.Kernel.CE.familyFormMap_change
#print axioms GlobalResolutions.Kernel.CE.familyFormMap_change

#check GlobalResolutions.Kernel.CE.globalFieldsPullback
#print axioms GlobalResolutions.Kernel.CE.globalFieldsPullback

#check GlobalResolutions.Kernel.CE.globalFieldsChange
#print axioms GlobalResolutions.Kernel.CE.globalFieldsChange

#check GlobalResolutions.Kernel.CE.globalFieldsEquiv_pullback
#print axioms GlobalResolutions.Kernel.CE.globalFieldsEquiv_pullback

#check GlobalResolutions.Kernel.CE.globalFormMap_pullback
#print axioms GlobalResolutions.Kernel.CE.globalFormMap_pullback

#check GlobalResolutions.Kernel.CE.globalFieldsEquiv_change
#print axioms GlobalResolutions.Kernel.CE.globalFieldsEquiv_change

#check GlobalResolutions.Kernel.CE.globalFormMap_change
#print axioms GlobalResolutions.Kernel.CE.globalFormMap_change

#check GlobalResolutions.Kernel.CE.specializeAnchor
#print axioms GlobalResolutions.Kernel.CE.specializeAnchor

#check GlobalResolutions.Kernel.CE.specializeAnchor_sectionValue
#print axioms GlobalResolutions.Kernel.CE.specializeAnchor_sectionValue

#check GlobalResolutions.Kernel.CE.specializeAnchor_unique
#print axioms GlobalResolutions.Kernel.CE.specializeAnchor_unique

#check GlobalResolutions.Kernel.CE.evaluatedAnchor
#print axioms GlobalResolutions.Kernel.CE.evaluatedAnchor

#check GlobalResolutions.Kernel.CE.evaluatedAnchor_smul
#print axioms GlobalResolutions.Kernel.CE.evaluatedAnchor_smul

#check GlobalResolutions.Kernel.CE.anchorOfSections
#print axioms GlobalResolutions.Kernel.CE.anchorOfSections

#check GlobalResolutions.Kernel.CE.anchorOfSections_sectionValue
#print axioms GlobalResolutions.Kernel.CE.anchorOfSections_sectionValue

#check GlobalResolutions.Kernel.CE.anchorOfSections_unique
#print axioms GlobalResolutions.Kernel.CE.anchorOfSections_unique

#check GlobalResolutions.Kernel.CE.anchorFunction_anchorOfSections
#print axioms GlobalResolutions.Kernel.CE.anchorFunction_anchorOfSections

#check GlobalResolutions.Kernel.CE.symbol_tests_iff_below
#print axioms GlobalResolutions.Kernel.CE.symbol_tests_iff_below

#check GlobalResolutions.Kernel.CE.commutes_iff_below
#print axioms GlobalResolutions.Kernel.CE.commutes_iff_below

#check GlobalResolutions.Kernel.CE.familyFormMap_commutes_below
#print axioms GlobalResolutions.Kernel.CE.familyFormMap_commutes_below

#check GlobalResolutions.Kernel.CE.familyFormMap_commutes_zero
#print axioms GlobalResolutions.Kernel.CE.familyFormMap_commutes_zero

#check GlobalResolutions.Kernel.CE.familyFormMap_commutes_iff_slice
#print axioms GlobalResolutions.Kernel.CE.familyFormMap_commutes_iff_slice

#check GlobalResolutions.Kernel.CE.familyFormMap_commutes_pullback
#print axioms GlobalResolutions.Kernel.CE.familyFormMap_commutes_pullback

#check GlobalResolutions.Kernel.CE.familyFormMap_commutes_change
#print axioms GlobalResolutions.Kernel.CE.familyFormMap_commutes_change

#check GlobalResolutions.Kernel.CE.globalFormMap_commutes_below
#print axioms GlobalResolutions.Kernel.CE.globalFormMap_commutes_below

#check GlobalResolutions.Kernel.CE.globalFormMap_commutes_zero
#print axioms GlobalResolutions.Kernel.CE.globalFormMap_commutes_zero

#check GlobalResolutions.Kernel.CE.globalFormMap_commutes_iff_slice
#print axioms GlobalResolutions.Kernel.CE.globalFormMap_commutes_iff_slice

#check GlobalResolutions.Kernel.CE.globalFormMap_commutes_pullback
#print axioms GlobalResolutions.Kernel.CE.globalFormMap_commutes_pullback

#check GlobalResolutions.Kernel.CE.globalFormMap_commutes_change
#print axioms GlobalResolutions.Kernel.CE.globalFormMap_commutes_change

#check GlobalResolutions.Kernel.CE.sectionScalars
#print axioms GlobalResolutions.Kernel.CE.sectionScalars

#check GlobalResolutions.Kernel.CE.sectionScalars_apply
#print axioms GlobalResolutions.Kernel.CE.sectionScalars_apply

#check GlobalResolutions.Kernel.CE.sectionModule
#print axioms GlobalResolutions.Kernel.CE.sectionModule

#check GlobalResolutions.Kernel.CE.SectionTensor
#print axioms GlobalResolutions.Kernel.CE.SectionTensor

#check GlobalResolutions.Kernel.CE.sectionTmul
#print axioms GlobalResolutions.Kernel.CE.sectionTmul

#check GlobalResolutions.Kernel.CE.sectionEval
#print axioms GlobalResolutions.Kernel.CE.sectionEval

#check GlobalResolutions.Kernel.CE.sectionEval_tmul
#print axioms GlobalResolutions.Kernel.CE.sectionEval_tmul

#check GlobalResolutions.Kernel.CE.sectionEval_test
#print axioms GlobalResolutions.Kernel.CE.sectionEval_test

#check GlobalResolutions.Kernel.CE.sectionEval_existsUnique_iff
#print axioms GlobalResolutions.Kernel.CE.sectionEval_existsUnique_iff

#check GlobalResolutions.Kernel.CE.sectionChange
#print axioms GlobalResolutions.Kernel.CE.sectionChange

#check GlobalResolutions.Kernel.CE.sectionEval_change
#print axioms GlobalResolutions.Kernel.CE.sectionEval_change

#check GlobalResolutions.Kernel.CE.familyFieldsChange_restrict
#print axioms GlobalResolutions.Kernel.CE.familyFieldsChange_restrict

#check GlobalResolutions.Kernel.CE.familyFields_gluing
#print axioms GlobalResolutions.Kernel.CE.familyFields_gluing

#check GlobalResolutions.Kernel.CE.familyFormMap_commutes_iff_cover
#print axioms GlobalResolutions.Kernel.CE.familyFormMap_commutes_iff_cover

#check GlobalResolutions.Kernel.CE.familyFields_gluing_commutes
#print axioms GlobalResolutions.Kernel.CE.familyFields_gluing_commutes

#check GlobalResolutions.Kernel.Bar.ManifoldScalar.ext_openCover
#print axioms GlobalResolutions.Kernel.Bar.ManifoldScalar.ext_openCover

#check GlobalResolutions.Kernel.CE.globalFieldsChange_open_val
#print axioms GlobalResolutions.Kernel.CE.globalFieldsChange_open_val

#check GlobalResolutions.Kernel.CE.globalFields_gluingOpen
#print axioms GlobalResolutions.Kernel.CE.globalFields_gluingOpen

#check GlobalResolutions.Kernel.CE.globalFormMap_commutes_iff_open
#print axioms GlobalResolutions.Kernel.CE.globalFormMap_commutes_iff_open

#check GlobalResolutions.Kernel.CE.globalFields_gluingOpen_commutes
#print axioms GlobalResolutions.Kernel.CE.globalFields_gluingOpen_commutes

#check GlobalResolutions.Kernel.CE.Fiber.dualEquiv_apply
#print axioms GlobalResolutions.Kernel.CE.Fiber.dualEquiv_apply

#check GlobalResolutions.Kernel.CE.sectionDualEval
#print axioms GlobalResolutions.Kernel.CE.sectionDualEval

#check GlobalResolutions.Kernel.CE.sectionDualEval_tmul
#print axioms GlobalResolutions.Kernel.CE.sectionDualEval_tmul

#check GlobalResolutions.Kernel.CE.sectionDualEval_existsUnique_iff
#print axioms GlobalResolutions.Kernel.CE.sectionDualEval_existsUnique_iff

#check GlobalResolutions.Kernel.CE.sectionDualEval_change
#print axioms GlobalResolutions.Kernel.CE.sectionDualEval_change

#check GlobalResolutions.Kernel.CE.familyFormMap_commutes_sections
#print axioms GlobalResolutions.Kernel.CE.familyFormMap_commutes_sections

#check GlobalResolutions.Kernel.CE.globalFormMap_commutes_sections
#print axioms GlobalResolutions.Kernel.CE.globalFormMap_commutes_sections

#check GlobalResolutions.Kernel.CE.sectionEval_injective
#print axioms GlobalResolutions.Kernel.CE.sectionEval_injective

#check GlobalResolutions.Kernel.CE.sectionTensor_gluing
#print axioms GlobalResolutions.Kernel.CE.sectionTensor_gluing

#check GlobalResolutions.Kernel.CE.openFields
#print axioms GlobalResolutions.Kernel.CE.openFields

#check GlobalResolutions.Kernel.CE.openFields_tensor
#print axioms GlobalResolutions.Kernel.CE.openFields_tensor

#check GlobalResolutions.Kernel.CE.openFields_formMap
#print axioms GlobalResolutions.Kernel.CE.openFields_formMap

#check GlobalResolutions.Kernel.CE.openFields_commutes_iff
#print axioms GlobalResolutions.Kernel.CE.openFields_commutes_iff

#check GlobalResolutions.Kernel.Bar.MCFunctions.Joint.of_cover
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.Joint.of_cover

#check GlobalResolutions.Kernel.Bar.MCFunctions.Joint.gluing
#print axioms GlobalResolutions.Kernel.Bar.MCFunctions.Joint.gluing

#check GlobalResolutions.Kernel.CE.SplitSimplex
#print axioms GlobalResolutions.Kernel.CE.SplitSimplex

#check GlobalResolutions.Kernel.CE.SplitSimplex.ext
#print axioms GlobalResolutions.Kernel.CE.SplitSimplex.ext

#check GlobalResolutions.Kernel.CE.SplitSimplex.coeff_iff
#print axioms GlobalResolutions.Kernel.CE.SplitSimplex.coeff_iff

#check GlobalResolutions.Kernel.CE.SplitSimplex.on_functions
#print axioms GlobalResolutions.Kernel.CE.SplitSimplex.on_functions

#check GlobalResolutions.Kernel.Bar.ScalarFamily.ext_of_restrict
#print axioms GlobalResolutions.Kernel.Bar.ScalarFamily.ext_of_restrict

#check GlobalResolutions.Kernel.Bar.ScalarFamily.scalarMap_ext_of_restrict
#print axioms GlobalResolutions.Kernel.Bar.ScalarFamily.scalarMap_ext_of_restrict

#check GlobalResolutions.Kernel.Bar.ScalarFamily.scalarMap_commutes_iff_cover
#print axioms GlobalResolutions.Kernel.Bar.ScalarFamily.scalarMap_commutes_iff_cover

#check GlobalResolutions.Kernel.Bar.ScalarFamily.scalarMap_gluing
#print axioms GlobalResolutions.Kernel.Bar.ScalarFamily.scalarMap_gluing

#check GlobalResolutions.Kernel.Bar.ScalarFamily.scalarMap_gluing_commutes
#print axioms GlobalResolutions.Kernel.Bar.ScalarFamily.scalarMap_gluing_commutes

#check GlobalResolutions.Kernel.CE.SplitSimplex.change
#print axioms GlobalResolutions.Kernel.CE.SplitSimplex.change

#check GlobalResolutions.Kernel.CE.SplitSimplex.change_congr
#print axioms GlobalResolutions.Kernel.CE.SplitSimplex.change_congr

#check GlobalResolutions.Kernel.CE.SplitSimplex.change_id
#print axioms GlobalResolutions.Kernel.CE.SplitSimplex.change_id

#check GlobalResolutions.Kernel.CE.SplitSimplex.change_comp
#print axioms GlobalResolutions.Kernel.CE.SplitSimplex.change_comp

#check GlobalResolutions.Kernel.CE.SplitSimplex.pullback
#print axioms GlobalResolutions.Kernel.CE.SplitSimplex.pullback

#check GlobalResolutions.Kernel.CE.SplitSimplex.pullback_top
#print axioms GlobalResolutions.Kernel.CE.SplitSimplex.pullback_top

#check GlobalResolutions.Kernel.CE.SplitSimplex.pullback_comp
#print axioms GlobalResolutions.Kernel.CE.SplitSimplex.pullback_comp

#check GlobalResolutions.Kernel.CE.SplitSimplex.change_pullback
#print axioms GlobalResolutions.Kernel.CE.SplitSimplex.change_pullback

#check GlobalResolutions.Kernel.CE.SplitSimplex.restrict
#print axioms GlobalResolutions.Kernel.CE.SplitSimplex.restrict

#check GlobalResolutions.Kernel.CE.SplitSimplex.restrict_trans
#print axioms GlobalResolutions.Kernel.CE.SplitSimplex.restrict_trans

#check GlobalResolutions.Kernel.CE.SplitSimplex.restrict_pullback
#print axioms GlobalResolutions.Kernel.CE.SplitSimplex.restrict_pullback

#check GlobalResolutions.Kernel.CE.SplitSimplex.ext_of_cover
#print axioms GlobalResolutions.Kernel.CE.SplitSimplex.ext_of_cover

#check GlobalResolutions.Kernel.CE.SplitSimplex.unique_of_restrict
#print axioms GlobalResolutions.Kernel.CE.SplitSimplex.unique_of_restrict

#check GlobalResolutions.Kernel.CE.SplitSimplex.gluing_of_slices
#print axioms GlobalResolutions.Kernel.CE.SplitSimplex.gluing_of_slices

#check GlobalResolutions.Kernel.CE.SplitSimplex.gluing
#print axioms GlobalResolutions.Kernel.CE.SplitSimplex.gluing

#check GlobalResolutions.Kernel.CE.SplitSimplex.empty
#print axioms GlobalResolutions.Kernel.CE.SplitSimplex.empty

#check GlobalResolutions.Kernel.Bar.SmoothParameter.congr
#print axioms GlobalResolutions.Kernel.Bar.SmoothParameter.congr

#check GlobalResolutions.Kernel.Bar.SmoothParameter.contDiffOn
#print axioms GlobalResolutions.Kernel.Bar.SmoothParameter.contDiffOn

#check GlobalResolutions.Kernel.Bar.SmoothParameter.of_contDiffOn
#print axioms GlobalResolutions.Kernel.Bar.SmoothParameter.of_contDiffOn

#check GlobalResolutions.Kernel.Bar.TestOpen
#print axioms GlobalResolutions.Kernel.Bar.TestOpen

#check GlobalResolutions.Kernel.Bar.TestOpen.extend
#print axioms GlobalResolutions.Kernel.Bar.TestOpen.extend

#check GlobalResolutions.Kernel.Bar.TestOpen.extend_apply
#print axioms GlobalResolutions.Kernel.Bar.TestOpen.extend_apply

#check GlobalResolutions.Kernel.Bar.TestOpen.extend_comp
#print axioms GlobalResolutions.Kernel.Bar.TestOpen.extend_comp

#check GlobalResolutions.Kernel.Bar.TestOpen.Hom
#print axioms GlobalResolutions.Kernel.Bar.TestOpen.Hom

#check GlobalResolutions.Kernel.Bar.TestOpen.instSmallCategory
#print axioms GlobalResolutions.Kernel.Bar.TestOpen.instSmallCategory

#check GlobalResolutions.Kernel.Bar.TestOpen.Hom.ambient
#print axioms GlobalResolutions.Kernel.Bar.TestOpen.Hom.ambient

#check GlobalResolutions.Kernel.Bar.TestOpen.Hom.smooth
#print axioms GlobalResolutions.Kernel.Bar.TestOpen.Hom.smooth

#check GlobalResolutions.Kernel.Bar.TestOpen.ambient_apply
#print axioms GlobalResolutions.Kernel.Bar.TestOpen.ambient_apply

#check GlobalResolutions.Kernel.Bar.TestOpen.hom_ext
#print axioms GlobalResolutions.Kernel.Bar.TestOpen.hom_ext

#check GlobalResolutions.Kernel.Bar.TestOpen.ambient_id
#print axioms GlobalResolutions.Kernel.Bar.TestOpen.ambient_id

#check GlobalResolutions.Kernel.Bar.TestOpen.ambient_comp
#print axioms GlobalResolutions.Kernel.Bar.TestOpen.ambient_comp

#check GlobalResolutions.Kernel.Bar.TestOpen.ofSmooth
#print axioms GlobalResolutions.Kernel.Bar.TestOpen.ofSmooth

#check GlobalResolutions.Kernel.Bar.TestOpen.ambient_ofSmooth
#print axioms GlobalResolutions.Kernel.Bar.TestOpen.ambient_ofSmooth

#check GlobalResolutions.Kernel.Bar.TestOpen.ofSmooth_eq_iff
#print axioms GlobalResolutions.Kernel.Bar.TestOpen.ofSmooth_eq_iff

#check GlobalResolutions.Kernel.Bar.TestOpen.ofContDiffOn
#print axioms GlobalResolutions.Kernel.Bar.TestOpen.ofContDiffOn

#check GlobalResolutions.Kernel.Bar.TestOpen.ambient_ofContDiffOn
#print axioms GlobalResolutions.Kernel.Bar.TestOpen.ambient_ofContDiffOn

#check GlobalResolutions.Kernel.Bar.TestOpen.cut
#print axioms GlobalResolutions.Kernel.Bar.TestOpen.cut

#check GlobalResolutions.Kernel.Bar.TestOpen.incl
#print axioms GlobalResolutions.Kernel.Bar.TestOpen.incl

#check GlobalResolutions.Kernel.Bar.TestOpen.ambient_incl
#print axioms GlobalResolutions.Kernel.Bar.TestOpen.ambient_incl

#check GlobalResolutions.Kernel.Bar.TestOpen.ambient_incl_comp
#print axioms GlobalResolutions.Kernel.Bar.TestOpen.ambient_incl_comp

#check GlobalResolutions.Kernel.Bar.TestOpen.lift
#print axioms GlobalResolutions.Kernel.Bar.TestOpen.lift

#check GlobalResolutions.Kernel.Bar.TestOpen.ambient_lift
#print axioms GlobalResolutions.Kernel.Bar.TestOpen.ambient_lift

#check GlobalResolutions.Kernel.Bar.TestOpen.lift_incl
#print axioms GlobalResolutions.Kernel.Bar.TestOpen.lift_incl

#check GlobalResolutions.Kernel.Bar.TestOpen.isOpen_preimage
#print axioms GlobalResolutions.Kernel.Bar.TestOpen.isOpen_preimage

#check GlobalResolutions.Kernel.Bar.TestOpen.pull
#print axioms GlobalResolutions.Kernel.Bar.TestOpen.pull

#check GlobalResolutions.Kernel.Bar.TestOpen.ambient_pull
#print axioms GlobalResolutions.Kernel.Bar.TestOpen.ambient_pull

#check GlobalResolutions.Kernel.Bar.TestOpen.pull_incl
#print axioms GlobalResolutions.Kernel.Bar.TestOpen.pull_incl

#check GlobalResolutions.Kernel.Bar.TestOpen.testTopology
#print axioms GlobalResolutions.Kernel.Bar.TestOpen.testTopology

#check GlobalResolutions.Kernel.Bar.TestOpen.mem_testTopology
#print axioms GlobalResolutions.Kernel.Bar.TestOpen.mem_testTopology

#check GlobalResolutions.Kernel.Bar.TestOpen.bot_mem_testTopology_iff
#print axioms GlobalResolutions.Kernel.Bar.TestOpen.bot_mem_testTopology_iff

#check GlobalResolutions.Kernel.Bar.TestOpen.interLeft
#print axioms GlobalResolutions.Kernel.Bar.TestOpen.interLeft

#check GlobalResolutions.Kernel.Bar.TestOpen.interRight
#print axioms GlobalResolutions.Kernel.Bar.TestOpen.interRight

#check GlobalResolutions.Kernel.Bar.TestOpen.ambient_interLeft
#print axioms GlobalResolutions.Kernel.Bar.TestOpen.ambient_interLeft

#check GlobalResolutions.Kernel.Bar.TestOpen.ambient_interRight
#print axioms GlobalResolutions.Kernel.Bar.TestOpen.ambient_interRight

#check GlobalResolutions.Kernel.Bar.TestOpen.compatible_on_inter
#print axioms GlobalResolutions.Kernel.Bar.TestOpen.compatible_on_inter

#check GlobalResolutions.Kernel.Bar.TestOpen.ofArrows_incl_mem
#print axioms GlobalResolutions.Kernel.Bar.TestOpen.ofArrows_incl_mem

#check GlobalResolutions.Kernel.Bar.TestOpen.isSheaf_iff_gluing
#print axioms GlobalResolutions.Kernel.Bar.TestOpen.isSheaf_iff_gluing

#check GlobalResolutions.Kernel.Bar.TestOpen.existsUnique_of_isEmpty
#print axioms GlobalResolutions.Kernel.Bar.TestOpen.existsUnique_of_isEmpty

#check GlobalResolutions.Kernel.Bar.SmoothParameter.preimage
#print axioms GlobalResolutions.Kernel.Bar.SmoothParameter.preimage

#check GlobalResolutions.Kernel.CE.SplitSimplex.restrict_change
#print axioms GlobalResolutions.Kernel.CE.SplitSimplex.restrict_change

#check GlobalResolutions.Kernel.CE.SplitSimplex.glued_change
#print axioms GlobalResolutions.Kernel.CE.SplitSimplex.glued_change

#check GlobalResolutions.Kernel.CE.SplitSimplex.glued_pullback
#print axioms GlobalResolutions.Kernel.CE.SplitSimplex.glued_pullback

#check GlobalResolutions.Kernel.CE.SplitSimplex.presheaf
#print axioms GlobalResolutions.Kernel.CE.SplitSimplex.presheaf

#check GlobalResolutions.Kernel.CE.SplitSimplex.presheaf_map
#print axioms GlobalResolutions.Kernel.CE.SplitSimplex.presheaf_map

#check GlobalResolutions.Kernel.CE.SplitSimplex.presheaf_map_incl
#print axioms GlobalResolutions.Kernel.CE.SplitSimplex.presheaf_map_incl

#check GlobalResolutions.Kernel.CE.SplitSimplex.isSheaf
#print axioms GlobalResolutions.Kernel.CE.SplitSimplex.isSheaf

#check GlobalResolutions.Kernel.CE.SplitSimplex.sheaf
#print axioms GlobalResolutions.Kernel.CE.SplitSimplex.sheaf

#check GlobalResolutions.Kernel.CE.SplitSimplex.pullbackHom
#print axioms GlobalResolutions.Kernel.CE.SplitSimplex.pullbackHom

#check GlobalResolutions.Kernel.CE.SplitSimplex.pullbackHom_top
#print axioms GlobalResolutions.Kernel.CE.SplitSimplex.pullbackHom_top

#check GlobalResolutions.Kernel.CE.SplitSimplex.pullbackHom_comp
#print axioms GlobalResolutions.Kernel.CE.SplitSimplex.pullbackHom_comp

#check GlobalResolutions.Kernel.CE.SplitSimplex.simplicialSheaf
#print axioms GlobalResolutions.Kernel.CE.SplitSimplex.simplicialSheaf

#check GlobalResolutions.Kernel.CE.SplitSimplex.sections
#print axioms GlobalResolutions.Kernel.CE.SplitSimplex.sections

#check GlobalResolutions.Kernel.CE.SplitSimplex.parameter_apply
#print axioms GlobalResolutions.Kernel.CE.SplitSimplex.parameter_apply

#check GlobalResolutions.Kernel.CE.SplitSimplex.simplex_apply
#print axioms GlobalResolutions.Kernel.CE.SplitSimplex.simplex_apply

#check GlobalResolutions.Kernel.CE.SplitSimplex.empty_sections
#print axioms GlobalResolutions.Kernel.CE.SplitSimplex.empty_sections

#check GlobalResolutions.Kernel.CE.FamilyEquations
#print axioms GlobalResolutions.Kernel.CE.FamilyEquations

#check GlobalResolutions.Kernel.CE.equations_iff_commutes
#print axioms GlobalResolutions.Kernel.CE.equations_iff_commutes

#check GlobalResolutions.Kernel.CE.equations_zero
#print axioms GlobalResolutions.Kernel.CE.equations_zero

#check GlobalResolutions.Kernel.CE.equations_iff_anchor
#print axioms GlobalResolutions.Kernel.CE.equations_iff_anchor

#check GlobalResolutions.Kernel.Bar.TestOpen.transportLevel
#print axioms GlobalResolutions.Kernel.Bar.TestOpen.transportLevel

#check GlobalResolutions.Kernel.Bar.TestOpen.transportLevelIso
#print axioms GlobalResolutions.Kernel.Bar.TestOpen.transportLevelIso

#check GlobalResolutions.Kernel.Bar.TestOpen.transport
#print axioms GlobalResolutions.Kernel.Bar.TestOpen.transport

#check GlobalResolutions.Kernel.Bar.TestOpen.transportIso
#print axioms GlobalResolutions.Kernel.Bar.TestOpen.transportIso

#check GlobalResolutions.Kernel.Bar.TestOpen.transport_obj
#print axioms GlobalResolutions.Kernel.Bar.TestOpen.transport_obj

#check GlobalResolutions.Kernel.Bar.TestOpen.transportIso_hom_apply
#print axioms GlobalResolutions.Kernel.Bar.TestOpen.transportIso_hom_apply

#check GlobalResolutions.Kernel.Bar.TestOpen.transportIso_inv_apply
#print axioms GlobalResolutions.Kernel.Bar.TestOpen.transportIso_inv_apply

#check GlobalResolutions.Kernel.Bar.TestOpen.transport_parameter_apply
#print axioms GlobalResolutions.Kernel.Bar.TestOpen.transport_parameter_apply

#check GlobalResolutions.Kernel.Bar.TestOpen.transport_simplex_apply
#print axioms GlobalResolutions.Kernel.Bar.TestOpen.transport_simplex_apply

#check GlobalResolutions.Kernel.Bar.TestOpen.transport_parameter_naturality
#print axioms GlobalResolutions.Kernel.Bar.TestOpen.transport_parameter_naturality

#check GlobalResolutions.Kernel.Bar.TestOpen.transport_simplex_naturality
#print axioms GlobalResolutions.Kernel.Bar.TestOpen.transport_simplex_naturality

#check GlobalResolutions.Kernel.CE.FieldSimplex
#print axioms GlobalResolutions.Kernel.CE.FieldSimplex

#check GlobalResolutions.Kernel.CE.FieldSimplex.toSplit
#print axioms GlobalResolutions.Kernel.CE.FieldSimplex.toSplit

#check GlobalResolutions.Kernel.CE.FieldSimplex.toSplit_injective
#print axioms GlobalResolutions.Kernel.CE.FieldSimplex.toSplit_injective

#check GlobalResolutions.Kernel.CE.FieldSimplex.toSplit_surjective
#print axioms GlobalResolutions.Kernel.CE.FieldSimplex.toSplit_surjective

#check GlobalResolutions.Kernel.CE.FieldSimplex.equiv
#print axioms GlobalResolutions.Kernel.CE.FieldSimplex.equiv

#check GlobalResolutions.Kernel.CE.FieldSimplex.equiv_apply
#print axioms GlobalResolutions.Kernel.CE.FieldSimplex.equiv_apply

#check GlobalResolutions.Kernel.CE.FieldSimplex.equiv_symm_base
#print axioms GlobalResolutions.Kernel.CE.FieldSimplex.equiv_symm_base

#check GlobalResolutions.Kernel.CE.FieldSimplex.equiv_symm_map
#print axioms GlobalResolutions.Kernel.CE.FieldSimplex.equiv_symm_map

#check GlobalResolutions.Kernel.CE.FieldSimplex.change
#print axioms GlobalResolutions.Kernel.CE.FieldSimplex.change

#check GlobalResolutions.Kernel.CE.FieldSimplex.toSplit_change
#print axioms GlobalResolutions.Kernel.CE.FieldSimplex.toSplit_change

#check GlobalResolutions.Kernel.CE.FieldSimplex.pullback
#print axioms GlobalResolutions.Kernel.CE.FieldSimplex.pullback

#check GlobalResolutions.Kernel.CE.FieldSimplex.toSplit_pullback
#print axioms GlobalResolutions.Kernel.CE.FieldSimplex.toSplit_pullback

#check GlobalResolutions.Kernel.CE.FieldSimplex.restrict
#print axioms GlobalResolutions.Kernel.CE.FieldSimplex.restrict

#check GlobalResolutions.Kernel.CE.FieldSimplex.toSplit_restrict
#print axioms GlobalResolutions.Kernel.CE.FieldSimplex.toSplit_restrict

#check GlobalResolutions.Kernel.CE.FieldSimplex.change_congr
#print axioms GlobalResolutions.Kernel.CE.FieldSimplex.change_congr

#check GlobalResolutions.Kernel.CE.FieldSimplex.change_id
#print axioms GlobalResolutions.Kernel.CE.FieldSimplex.change_id

#check GlobalResolutions.Kernel.CE.FieldSimplex.change_comp
#print axioms GlobalResolutions.Kernel.CE.FieldSimplex.change_comp

#check GlobalResolutions.Kernel.CE.FieldSimplex.pullback_top
#print axioms GlobalResolutions.Kernel.CE.FieldSimplex.pullback_top

#check GlobalResolutions.Kernel.CE.FieldSimplex.pullback_comp
#print axioms GlobalResolutions.Kernel.CE.FieldSimplex.pullback_comp

#check GlobalResolutions.Kernel.CE.FieldSimplex.change_pullback
#print axioms GlobalResolutions.Kernel.CE.FieldSimplex.change_pullback

#check GlobalResolutions.Kernel.CE.FieldSimplex.ext
#print axioms GlobalResolutions.Kernel.CE.FieldSimplex.ext

#check GlobalResolutions.Kernel.CE.FieldSimplex.gluing
#print axioms GlobalResolutions.Kernel.CE.FieldSimplex.gluing

#check GlobalResolutions.Kernel.CE.FieldSimplex.gluing_of_contractions
#print axioms GlobalResolutions.Kernel.CE.FieldSimplex.gluing_of_contractions

#check GlobalResolutions.Kernel.CE.FieldSimplex.simplicialSheaf
#print axioms GlobalResolutions.Kernel.CE.FieldSimplex.simplicialSheaf

#check GlobalResolutions.Kernel.CE.FieldSimplex.comparison
#print axioms GlobalResolutions.Kernel.CE.FieldSimplex.comparison

#check GlobalResolutions.Kernel.CE.FieldSimplex.sections
#print axioms GlobalResolutions.Kernel.CE.FieldSimplex.sections

#check GlobalResolutions.Kernel.CE.FieldSimplex.comparison_apply
#print axioms GlobalResolutions.Kernel.CE.FieldSimplex.comparison_apply

#check GlobalResolutions.Kernel.CE.FieldSimplex.inverse_apply
#print axioms GlobalResolutions.Kernel.CE.FieldSimplex.inverse_apply

#check GlobalResolutions.Kernel.CE.FieldSimplex.parameter_apply
#print axioms GlobalResolutions.Kernel.CE.FieldSimplex.parameter_apply

#check GlobalResolutions.Kernel.CE.FieldSimplex.simplex_apply
#print axioms GlobalResolutions.Kernel.CE.FieldSimplex.simplex_apply

#check GlobalResolutions.Kernel.CE.FieldSimplex.empty_sections
#print axioms GlobalResolutions.Kernel.CE.FieldSimplex.empty_sections

#check GlobalResolutions.Kernel.CE.FieldSimplex.toSplit_unsigned
#print axioms GlobalResolutions.Kernel.CE.FieldSimplex.toSplit_unsigned

#check GlobalResolutions.Kernel.CE.FieldSimplex.toSplit_symbol
#print axioms GlobalResolutions.Kernel.CE.FieldSimplex.toSplit_symbol

#check GlobalResolutions.Kernel.CE.FieldSimplex.anchor
#print axioms GlobalResolutions.Kernel.CE.FieldSimplex.anchor

#check GlobalResolutions.Kernel.CE.FieldSimplex.pullback_apply
#print axioms GlobalResolutions.Kernel.CE.FieldSimplex.pullback_apply

#check GlobalResolutions.Kernel.CE.FieldSimplex.change_apply
#print axioms GlobalResolutions.Kernel.CE.FieldSimplex.change_apply

#check GlobalResolutions.Kernel.CE.SplitSimplex.vertex_symbol
#print axioms GlobalResolutions.Kernel.CE.SplitSimplex.vertex_symbol

#check GlobalResolutions.Kernel.CE.SplitSimplex.vertex_ext
#print axioms GlobalResolutions.Kernel.CE.SplitSimplex.vertex_ext

#check GlobalResolutions.Kernel.CE.SplitSimplex.vertex_commutes
#print axioms GlobalResolutions.Kernel.CE.SplitSimplex.vertex_commutes

#check GlobalResolutions.Kernel.CE.SplitSimplex.vertexOfJoint
#print axioms GlobalResolutions.Kernel.CE.SplitSimplex.vertexOfJoint

#check GlobalResolutions.Kernel.CE.SplitSimplex.existsUnique_vertex
#print axioms GlobalResolutions.Kernel.CE.SplitSimplex.existsUnique_vertex

#check GlobalResolutions.Kernel.CE.SplitSimplex.vertexEquiv
#print axioms GlobalResolutions.Kernel.CE.SplitSimplex.vertexEquiv

#check GlobalResolutions.Kernel.CE.SplitSimplex.vertexEquiv_apply
#print axioms GlobalResolutions.Kernel.CE.SplitSimplex.vertexEquiv_apply

#check GlobalResolutions.Kernel.CE.SplitSimplex.vertexEquiv_symm_apply
#print axioms GlobalResolutions.Kernel.CE.SplitSimplex.vertexEquiv_symm_apply

#check GlobalResolutions.Kernel.CE.SplitSimplex.change_vertexOfJoint
#print axioms GlobalResolutions.Kernel.CE.SplitSimplex.change_vertexOfJoint

#check GlobalResolutions.Kernel.CE.SplitSimplex.vertexEquiv_change
#print axioms GlobalResolutions.Kernel.CE.SplitSimplex.vertexEquiv_change

#check GlobalResolutions.Kernel.CE.Homogeneous.smul
#print axioms GlobalResolutions.Kernel.CE.Homogeneous.smul

#check GlobalResolutions.Kernel.CE.homogeneous_one
#print axioms GlobalResolutions.Kernel.CE.homogeneous_one

#check GlobalResolutions.Kernel.CE.piece
#print axioms GlobalResolutions.Kernel.CE.piece

#check GlobalResolutions.Kernel.CE.mem_piece
#print axioms GlobalResolutions.Kernel.CE.mem_piece

#check GlobalResolutions.Kernel.CE.wordValue
#print axioms GlobalResolutions.Kernel.CE.wordValue

#check GlobalResolutions.Kernel.CE.wordValue_nil
#print axioms GlobalResolutions.Kernel.CE.wordValue_nil

#check GlobalResolutions.Kernel.CE.wordValue_cons
#print axioms GlobalResolutions.Kernel.CE.wordValue_cons

#check GlobalResolutions.Kernel.CE.wordValue_append
#print axioms GlobalResolutions.Kernel.CE.wordValue_append

#check GlobalResolutions.Kernel.CE.inputWeight
#print axioms GlobalResolutions.Kernel.CE.inputWeight

#check GlobalResolutions.Kernel.CE.wordValue_homogeneous
#print axioms GlobalResolutions.Kernel.CE.wordValue_homogeneous

#check GlobalResolutions.Kernel.CE.Homogeneous.snoc_induction
#print axioms GlobalResolutions.Kernel.CE.Homogeneous.snoc_induction

#check GlobalResolutions.Kernel.CE.Homogeneous.word_induction
#print axioms GlobalResolutions.Kernel.CE.Homogeneous.word_induction

#check GlobalResolutions.Kernel.CE.cons_induction
#print axioms GlobalResolutions.Kernel.CE.cons_induction

#check GlobalResolutions.Kernel.CE.word_induction
#print axioms GlobalResolutions.Kernel.CE.word_induction

#check GlobalResolutions.Kernel.CE.projectAdd
#print axioms GlobalResolutions.Kernel.CE.projectAdd

#check GlobalResolutions.Kernel.CE.projectPiece
#print axioms GlobalResolutions.Kernel.CE.projectPiece

#check GlobalResolutions.Kernel.CE.projectPiece_self
#print axioms GlobalResolutions.Kernel.CE.projectPiece_self

#check GlobalResolutions.Kernel.CE.projectPiece_other
#print axioms GlobalResolutions.Kernel.CE.projectPiece_other

#check GlobalResolutions.Kernel.CE.WordLaw
#print axioms GlobalResolutions.Kernel.CE.WordLaw

#check GlobalResolutions.Kernel.CE.wordForms
#print axioms GlobalResolutions.Kernel.CE.wordForms

#check GlobalResolutions.Kernel.CE.mem_wordForms
#print axioms GlobalResolutions.Kernel.CE.mem_wordForms

#check GlobalResolutions.Kernel.CE.wordLaw_of_linear
#print axioms GlobalResolutions.Kernel.CE.wordLaw_of_linear

#check GlobalResolutions.Kernel.CE.exists_dual_families
#print axioms GlobalResolutions.Kernel.CE.exists_dual_families

#check GlobalResolutions.Kernel.CE.wordWt
#print axioms GlobalResolutions.Kernel.CE.wordWt

#check GlobalResolutions.Kernel.CE.leftWt
#print axioms GlobalResolutions.Kernel.CE.leftWt

#check GlobalResolutions.Kernel.CE.rightWt
#print axioms GlobalResolutions.Kernel.CE.rightWt

#check GlobalResolutions.Kernel.CE.cross
#print axioms GlobalResolutions.Kernel.CE.cross

#check GlobalResolutions.Kernel.CE.leftWt_snoc
#print axioms GlobalResolutions.Kernel.CE.leftWt_snoc

#check GlobalResolutions.Kernel.CE.cross_snoc
#print axioms GlobalResolutions.Kernel.CE.cross_snoc

#check GlobalResolutions.Kernel.CE.wordSymbol
#print axioms GlobalResolutions.Kernel.CE.wordSymbol

#check GlobalResolutions.Kernel.CE.word
#print axioms GlobalResolutions.Kernel.CE.word

#check GlobalResolutions.Kernel.CE.leftWord
#print axioms GlobalResolutions.Kernel.CE.leftWord

#check GlobalResolutions.Kernel.CE.rightWord
#print axioms GlobalResolutions.Kernel.CE.rightWord

#check GlobalResolutions.Kernel.CE.word_snoc
#print axioms GlobalResolutions.Kernel.CE.word_snoc

#check GlobalResolutions.Kernel.CE.leftWord_snoc
#print axioms GlobalResolutions.Kernel.CE.leftWord_snoc

#check GlobalResolutions.Kernel.CE.rightWord_snoc
#print axioms GlobalResolutions.Kernel.CE.rightWord_snoc

#check GlobalResolutions.Kernel.CE.homogeneous_word
#print axioms GlobalResolutions.Kernel.CE.homogeneous_word

#check GlobalResolutions.Kernel.CE.homogeneous_leftWord
#print axioms GlobalResolutions.Kernel.CE.homogeneous_leftWord

#check GlobalResolutions.Kernel.CE.homogeneous_rightWord
#print axioms GlobalResolutions.Kernel.CE.homogeneous_rightWord

#check GlobalResolutions.Kernel.CE.pair_mul_word
#print axioms GlobalResolutions.Kernel.CE.pair_mul_word

#check GlobalResolutions.Kernel.CE.appendInput
#print axioms GlobalResolutions.Kernel.CE.appendInput

#check GlobalResolutions.Kernel.CE.appendInput_signed
#print axioms GlobalResolutions.Kernel.CE.appendInput_signed

#check GlobalResolutions.Kernel.CE.wordAction
#print axioms GlobalResolutions.Kernel.CE.wordAction

#check GlobalResolutions.Kernel.CE.wordAction_apply
#print axioms GlobalResolutions.Kernel.CE.wordAction_apply

#check GlobalResolutions.Kernel.CE.wordValue_ofFn
#print axioms GlobalResolutions.Kernel.CE.wordValue_ofFn

#check GlobalResolutions.Kernel.CE.word_get
#print axioms GlobalResolutions.Kernel.CE.word_get

#check GlobalResolutions.Kernel.CE.inputWeight_ofFn
#print axioms GlobalResolutions.Kernel.CE.inputWeight_ofFn

#check GlobalResolutions.Kernel.CE.wordWt_get
#print axioms GlobalResolutions.Kernel.CE.wordWt_get

#check GlobalResolutions.Kernel.CE.word_ext
#print axioms GlobalResolutions.Kernel.CE.word_ext

#check GlobalResolutions.Kernel.CE.readWords
#print axioms GlobalResolutions.Kernel.CE.readWords

#check GlobalResolutions.Kernel.CE.extendWords
#print axioms GlobalResolutions.Kernel.CE.extendWords

#check GlobalResolutions.Kernel.CE.extendWords_apply
#print axioms GlobalResolutions.Kernel.CE.extendWords_apply

#check GlobalResolutions.Kernel.CE.wordEquiv
#print axioms GlobalResolutions.Kernel.CE.wordEquiv

#check GlobalResolutions.Kernel.CE.wordEquiv_apply
#print axioms GlobalResolutions.Kernel.CE.wordEquiv_apply

#check GlobalResolutions.Kernel.CE.Contraction.atSlot
#print axioms GlobalResolutions.Kernel.CE.Contraction.atSlot

#check GlobalResolutions.Kernel.CE.Contraction.atSlot_same
#print axioms GlobalResolutions.Kernel.CE.Contraction.atSlot_same

#check GlobalResolutions.Kernel.CE.Contraction.atSlot_ne
#print axioms GlobalResolutions.Kernel.CE.Contraction.atSlot_ne

#check GlobalResolutions.Kernel.CE.Contraction.atSlot_sign
#print axioms GlobalResolutions.Kernel.CE.Contraction.atSlot_sign

#check GlobalResolutions.Kernel.CE.Contraction.interchange
#print axioms GlobalResolutions.Kernel.CE.Contraction.interchange

#check GlobalResolutions.Kernel.CE.Contraction.action
#print axioms GlobalResolutions.Kernel.CE.Contraction.action

#check GlobalResolutions.Kernel.CE.Contraction.action_signed
#print axioms GlobalResolutions.Kernel.CE.Contraction.action_signed

#check GlobalResolutions.Kernel.CE.Contraction.representation
#print axioms GlobalResolutions.Kernel.CE.Contraction.representation

#check GlobalResolutions.Kernel.CE.Contraction.derivative
#print axioms GlobalResolutions.Kernel.CE.Contraction.derivative

#check GlobalResolutions.Kernel.CE.Contraction.derivative_coeff
#print axioms GlobalResolutions.Kernel.CE.Contraction.derivative_coeff

#check GlobalResolutions.Kernel.CE.Contraction.derivative_symbol_mul
#print axioms GlobalResolutions.Kernel.CE.Contraction.derivative_symbol_mul

#check GlobalResolutions.Kernel.CE.Contraction.derivative_one
#print axioms GlobalResolutions.Kernel.CE.Contraction.derivative_one

#check GlobalResolutions.Kernel.CE.Contraction.derivative_symbol
#print axioms GlobalResolutions.Kernel.CE.Contraction.derivative_symbol

#check GlobalResolutions.Kernel.CE.contract
#print axioms GlobalResolutions.Kernel.CE.contract

#check GlobalResolutions.Kernel.CE.contract_coeff
#print axioms GlobalResolutions.Kernel.CE.contract_coeff

#check GlobalResolutions.Kernel.CE.contract_symbol
#print axioms GlobalResolutions.Kernel.CE.contract_symbol

#check GlobalResolutions.Kernel.CE.contract_symbol_ne
#print axioms GlobalResolutions.Kernel.CE.contract_symbol_ne

#check GlobalResolutions.Kernel.CE.contract_symbol_mul
#print axioms GlobalResolutions.Kernel.CE.contract_symbol_mul

#check GlobalResolutions.Kernel.CE.contract_mul
#print axioms GlobalResolutions.Kernel.CE.contract_mul

#check GlobalResolutions.Kernel.CE.contract_homogeneous
#print axioms GlobalResolutions.Kernel.CE.contract_homogeneous

#check GlobalResolutions.Kernel.CE.contract_comm
#print axioms GlobalResolutions.Kernel.CE.contract_comm

#check GlobalResolutions.Kernel.CE.inversionWeight
#print axioms GlobalResolutions.Kernel.CE.inversionWeight

#check GlobalResolutions.Kernel.CE.listInversionWeight
#print axioms GlobalResolutions.Kernel.CE.listInversionWeight

#check GlobalResolutions.Kernel.CE.listInversionWeight_ofFn
#print axioms GlobalResolutions.Kernel.CE.listInversionWeight_ofFn

#check GlobalResolutions.Kernel.CE.signed_prod_map_perm
#print axioms GlobalResolutions.Kernel.CE.signed_prod_map_perm

#check GlobalResolutions.Kernel.CE.prod_ofFn_perm
#print axioms GlobalResolutions.Kernel.CE.prod_ofFn_perm

#check GlobalResolutions.Kernel.CE.weighted_euler
#print axioms GlobalResolutions.Kernel.CE.weighted_euler

#check GlobalResolutions.Kernel.CE.Expansion
#print axioms GlobalResolutions.Kernel.CE.Expansion

#check GlobalResolutions.Kernel.CE.expansion_of_weighted_euler
#print axioms GlobalResolutions.Kernel.CE.expansion_of_weighted_euler

#check GlobalResolutions.Kernel.CE.suspendedEval
#print axioms GlobalResolutions.Kernel.CE.suspendedEval

#check GlobalResolutions.Kernel.CE.suspendedEval_apply
#print axioms GlobalResolutions.Kernel.CE.suspendedEval_apply

#check GlobalResolutions.Kernel.CE.insertInput
#print axioms GlobalResolutions.Kernel.CE.insertInput

#check GlobalResolutions.Kernel.CE.insertInput_apply
#print axioms GlobalResolutions.Kernel.CE.insertInput_apply

#check GlobalResolutions.Kernel.CE.insertInput_mul
#print axioms GlobalResolutions.Kernel.CE.insertInput_mul

#check GlobalResolutions.Kernel.CE.insertInput_degree
#print axioms GlobalResolutions.Kernel.CE.insertInput_degree

#check GlobalResolutions.Kernel.CE.insertInput_signed
#print axioms GlobalResolutions.Kernel.CE.insertInput_signed

#check GlobalResolutions.Kernel.CE.inputAction
#print axioms GlobalResolutions.Kernel.CE.inputAction

#check GlobalResolutions.Kernel.CE.inputAction_symbol
#print axioms GlobalResolutions.Kernel.CE.inputAction_symbol

#check GlobalResolutions.Kernel.CE.pairing
#print axioms GlobalResolutions.Kernel.CE.pairing

#check GlobalResolutions.Kernel.CE.pairing_apply
#print axioms GlobalResolutions.Kernel.CE.pairing_apply

#check GlobalResolutions.Kernel.CE.pairing_one
#print axioms GlobalResolutions.Kernel.CE.pairing_one

#check GlobalResolutions.Kernel.CE.pairing_coeff
#print axioms GlobalResolutions.Kernel.CE.pairing_coeff

#check GlobalResolutions.Kernel.CE.pairing_last
#print axioms GlobalResolutions.Kernel.CE.pairing_last

#check GlobalResolutions.Kernel.CE.pairing_symbol
#print axioms GlobalResolutions.Kernel.CE.pairing_symbol

#check GlobalResolutions.Kernel.CE.pairing_symbol_ne
#print axioms GlobalResolutions.Kernel.CE.pairing_symbol_ne

#check GlobalResolutions.Kernel.CE.pairing_unsigned
#print axioms GlobalResolutions.Kernel.CE.pairing_unsigned

#check GlobalResolutions.Kernel.CE.Homogeneous.constantTerm_eq_zero
#print axioms GlobalResolutions.Kernel.CE.Homogeneous.constantTerm_eq_zero

#check GlobalResolutions.Kernel.CE.inputAction_degree
#print axioms GlobalResolutions.Kernel.CE.inputAction_degree

#check GlobalResolutions.Kernel.CE.pairing_orthogonal
#print axioms GlobalResolutions.Kernel.CE.pairing_orthogonal

#check GlobalResolutions.Kernel.CE.inputAction_one
#print axioms GlobalResolutions.Kernel.CE.inputAction_one

#check GlobalResolutions.Kernel.CE.pairing_unit
#print axioms GlobalResolutions.Kernel.CE.pairing_unit

#check GlobalResolutions.Kernel.CE.weightForms
#print axioms GlobalResolutions.Kernel.CE.weightForms

#check GlobalResolutions.Kernel.CE.mem_weightForms
#print axioms GlobalResolutions.Kernel.CE.mem_weightForms

#check GlobalResolutions.Kernel.CE.readPiece
#print axioms GlobalResolutions.Kernel.CE.readPiece

#check GlobalResolutions.Kernel.CE.readPiece_apply
#print axioms GlobalResolutions.Kernel.CE.readPiece_apply

#check GlobalResolutions.Kernel.CE.weightEquiv
#print axioms GlobalResolutions.Kernel.CE.weightEquiv

#check GlobalResolutions.Kernel.CE.weightEquiv_apply
#print axioms GlobalResolutions.Kernel.CE.weightEquiv_apply

#check GlobalResolutions.Kernel.CE.indexed_word_ext
#print axioms GlobalResolutions.Kernel.CE.indexed_word_ext

#check GlobalResolutions.Kernel.CE.shuffleValue
#print axioms GlobalResolutions.Kernel.CE.shuffleValue

#check GlobalResolutions.Kernel.CE.shuffleValue_add_left
#print axioms GlobalResolutions.Kernel.CE.shuffleValue_add_left

#check GlobalResolutions.Kernel.CE.shuffleValue_add_right
#print axioms GlobalResolutions.Kernel.CE.shuffleValue_add_right

#check GlobalResolutions.Kernel.CE.pair_mul_mixed
#print axioms GlobalResolutions.Kernel.CE.pair_mul_mixed

#check GlobalResolutions.Kernel.CE.pairing_mul_word
#print axioms GlobalResolutions.Kernel.CE.pairing_mul_word

#check GlobalResolutions.Kernel.CE.pairing_mul
#print axioms GlobalResolutions.Kernel.CE.pairing_mul

#check GlobalResolutions.Kernel.CE.pairing_adjoint
#print axioms GlobalResolutions.Kernel.CE.pairing_adjoint

#check GlobalResolutions.Kernel.CE.pairing_adjoint_unsigned
#print axioms GlobalResolutions.Kernel.CE.pairing_adjoint_unsigned

#check GlobalResolutions.Kernel.CE.pairing_last_unsigned
#print axioms GlobalResolutions.Kernel.CE.pairing_last_unsigned

#check GlobalResolutions.Kernel.CE.onPieces
#print axioms GlobalResolutions.Kernel.CE.onPieces

#check GlobalResolutions.Kernel.CE.onPieces_apply
#print axioms GlobalResolutions.Kernel.CE.onPieces_apply

#check GlobalResolutions.Kernel.CE.finiteDual
#print axioms GlobalResolutions.Kernel.CE.finiteDual

#check GlobalResolutions.Kernel.CE.pair_mem_finiteDual
#print axioms GlobalResolutions.Kernel.CE.pair_mem_finiteDual

#check GlobalResolutions.Kernel.CE.onPieces_projectPiece
#print axioms GlobalResolutions.Kernel.CE.onPieces_projectPiece

#check GlobalResolutions.Kernel.CE.pair_finiteDual_bijective
#print axioms GlobalResolutions.Kernel.CE.pair_finiteDual_bijective

#check GlobalResolutions.Kernel.CE.finiteDualEquiv
#print axioms GlobalResolutions.Kernel.CE.finiteDualEquiv

#check GlobalResolutions.Kernel.CE.finiteDualEquiv_apply
#print axioms GlobalResolutions.Kernel.CE.finiteDualEquiv_apply

#check GlobalResolutions.Kernel.CE.contract_symbol_pow_succ
#print axioms GlobalResolutions.Kernel.CE.contract_symbol_pow_succ

#check GlobalResolutions.Kernel.CE.pairing_even_pow
#print axioms GlobalResolutions.Kernel.CE.pairing_even_pow

#check GlobalResolutions.Kernel.CE.pairing_even_pow_ne_zero
#print axioms GlobalResolutions.Kernel.CE.pairing_even_pow_ne_zero

#check GlobalResolutions.Kernel.CE.input_expansion
#print axioms GlobalResolutions.Kernel.CE.input_expansion

#check GlobalResolutions.Kernel.CE.cochain_expansion
#print axioms GlobalResolutions.Kernel.CE.cochain_expansion

#check GlobalResolutions.Kernel.CE.Expansion.pieces
#print axioms GlobalResolutions.Kernel.CE.Expansion.pieces

#check GlobalResolutions.Kernel.CE.Expansion.surjective
#print axioms GlobalResolutions.Kernel.CE.Expansion.surjective

#check GlobalResolutions.Kernel.CE.Expansion.separates
#print axioms GlobalResolutions.Kernel.CE.Expansion.separates

#check GlobalResolutions.Kernel.CE.Expansion.finite_projective
#print axioms GlobalResolutions.Kernel.CE.Expansion.finite_projective

#check GlobalResolutions.Kernel.CE.input_piece_finite_projective
#print axioms GlobalResolutions.Kernel.CE.input_piece_finite_projective

#check GlobalResolutions.Kernel.CE.cochain_piece_finite_projective
#print axioms GlobalResolutions.Kernel.CE.cochain_piece_finite_projective

#check GlobalResolutions.Kernel.CE.pairing_bijective
#print axioms GlobalResolutions.Kernel.CE.pairing_bijective

#check GlobalResolutions.Kernel.CE.flipped_pairing_bijective
#print axioms GlobalResolutions.Kernel.CE.flipped_pairing_bijective

#check GlobalResolutions.Kernel.CE.gradedPair
#print axioms GlobalResolutions.Kernel.CE.gradedPair

#check GlobalResolutions.Kernel.CE.gradedPair_apply
#print axioms GlobalResolutions.Kernel.CE.gradedPair_apply

#check GlobalResolutions.Kernel.CE.cochainWords
#print axioms GlobalResolutions.Kernel.CE.cochainWords

#check GlobalResolutions.Kernel.CE.cochainWords_apply
#print axioms GlobalResolutions.Kernel.CE.cochainWords_apply

#check GlobalResolutions.Kernel.CE.existsUnique_cochain
#print axioms GlobalResolutions.Kernel.CE.existsUnique_cochain

#check GlobalResolutions.Kernel.CE.normalizedDual
#print axioms GlobalResolutions.Kernel.CE.normalizedDual

#check GlobalResolutions.Kernel.CE.normalizedDual_apply
#print axioms GlobalResolutions.Kernel.CE.normalizedDual_apply

#check GlobalResolutions.Kernel.CE.inputMap
#print axioms GlobalResolutions.Kernel.CE.inputMap

#check GlobalResolutions.Kernel.CE.inputMap_coeff
#print axioms GlobalResolutions.Kernel.CE.inputMap_coeff

#check GlobalResolutions.Kernel.CE.inputMap_symbol
#print axioms GlobalResolutions.Kernel.CE.inputMap_symbol

#check GlobalResolutions.Kernel.CE.inputMap_wordValue
#print axioms GlobalResolutions.Kernel.CE.inputMap_wordValue

#check GlobalResolutions.Kernel.CE.inputMap_homogeneous
#print axioms GlobalResolutions.Kernel.CE.inputMap_homogeneous

#check GlobalResolutions.Kernel.CE.inputMap_surjective_pos
#print axioms GlobalResolutions.Kernel.CE.inputMap_surjective_pos

#check GlobalResolutions.Kernel.CE.geometric_lift_coeff
#print axioms GlobalResolutions.Kernel.CE.geometric_lift_coeff

#check GlobalResolutions.Kernel.CE.geometric_lift_iff
#print axioms GlobalResolutions.Kernel.CE.geometric_lift_iff

#check GlobalResolutions.Kernel.CE.word_perm
#print axioms GlobalResolutions.Kernel.CE.word_perm

#check GlobalResolutions.Kernel.CE.WordLaw.perm
#print axioms GlobalResolutions.Kernel.CE.WordLaw.perm

#check GlobalResolutions.Kernel.CE.convolutionMul
#print axioms GlobalResolutions.Kernel.CE.convolutionMul

#check GlobalResolutions.Kernel.CE.convolutionRing
#print axioms GlobalResolutions.Kernel.CE.convolutionRing

#check GlobalResolutions.Kernel.CE.convolutionAlgebra
#print axioms GlobalResolutions.Kernel.CE.convolutionAlgebra

#check GlobalResolutions.Kernel.CE.convolutionEquiv
#print axioms GlobalResolutions.Kernel.CE.convolutionEquiv

#check GlobalResolutions.Kernel.CE.convolutionEquiv_toLinearEquiv
#print axioms GlobalResolutions.Kernel.CE.convolutionEquiv_toLinearEquiv

#check GlobalResolutions.Kernel.CE.convolutionEquiv_apply
#print axioms GlobalResolutions.Kernel.CE.convolutionEquiv_apply

#check GlobalResolutions.Kernel.CE.convolution_one_apply
#print axioms GlobalResolutions.Kernel.CE.convolution_one_apply

#check GlobalResolutions.Kernel.CE.convolution_mul_word
#print axioms GlobalResolutions.Kernel.CE.convolution_mul_word

#check GlobalResolutions.Kernel.CE.existsUnique_convolution
#print axioms GlobalResolutions.Kernel.CE.existsUnique_convolution

#check GlobalResolutions.Kernel.CE.realPairing
#print axioms GlobalResolutions.Kernel.CE.realPairing

#check GlobalResolutions.Kernel.CE.realPairing_apply
#print axioms GlobalResolutions.Kernel.CE.realPairing_apply

#check GlobalResolutions.Kernel.CE.realPairing_one
#print axioms GlobalResolutions.Kernel.CE.realPairing_one

#check GlobalResolutions.Kernel.CE.realPairing_symbol
#print axioms GlobalResolutions.Kernel.CE.realPairing_symbol

#check GlobalResolutions.Kernel.CE.realPairing_injective
#print axioms GlobalResolutions.Kernel.CE.realPairing_injective

#check GlobalResolutions.Kernel.CE.realPairing_iff
#print axioms GlobalResolutions.Kernel.CE.realPairing_iff

#check GlobalResolutions.Kernel.CE.inputWeight_ge_length
#print axioms GlobalResolutions.Kernel.CE.inputWeight_ge_length

#check GlobalResolutions.Kernel.CE.piece_negative
#print axioms GlobalResolutions.Kernel.CE.piece_negative

#check GlobalResolutions.Kernel.CE.piece_zero
#print axioms GlobalResolutions.Kernel.CE.piece_zero

#check GlobalResolutions.Kernel.CE.pairing_scalar
#print axioms GlobalResolutions.Kernel.CE.pairing_scalar

#check GlobalResolutions.Kernel.CE.pairing_symbol_empty
#print axioms GlobalResolutions.Kernel.CE.pairing_symbol_empty

#check GlobalResolutions.Kernel.CE.pairing_arity_ne
#print axioms GlobalResolutions.Kernel.CE.pairing_arity_ne

#check GlobalResolutions.Kernel.CE.pairing_symbol_arity
#print axioms GlobalResolutions.Kernel.CE.pairing_symbol_arity

#check GlobalResolutions.Kernel.CE.pairing_length
#print axioms GlobalResolutions.Kernel.CE.pairing_length

#check GlobalResolutions.Kernel.CE.pairing_degree_one
#print axioms GlobalResolutions.Kernel.CE.pairing_degree_one

#check GlobalResolutions.Kernel.CE.inputExtension
#print axioms GlobalResolutions.Kernel.CE.inputExtension

#check GlobalResolutions.Kernel.CE.inputExtension_tmul
#print axioms GlobalResolutions.Kernel.CE.inputExtension_tmul

#check GlobalResolutions.Kernel.CE.inputExtension_surjective
#print axioms GlobalResolutions.Kernel.CE.inputExtension_surjective

#check GlobalResolutions.Kernel.CE.slotRelations
#print axioms GlobalResolutions.Kernel.CE.slotRelations

#check GlobalResolutions.Kernel.CE.inputExtension_ker
#print axioms GlobalResolutions.Kernel.CE.inputExtension_ker

#check GlobalResolutions.Kernel.CE.inputQuotientEquiv
#print axioms GlobalResolutions.Kernel.CE.inputQuotientEquiv

#check GlobalResolutions.Kernel.CE.inputQuotientEquiv_tmul
#print axioms GlobalResolutions.Kernel.CE.inputQuotientEquiv_tmul

#check GlobalResolutions.Kernel.CE.InWeight
#print axioms GlobalResolutions.Kernel.CE.InWeight

#check GlobalResolutions.Kernel.CE.convolutionEquiv_weight
#print axioms GlobalResolutions.Kernel.CE.convolutionEquiv_weight

#check GlobalResolutions.Kernel.CE.convolution_weight
#print axioms GlobalResolutions.Kernel.CE.convolution_weight

#check GlobalResolutions.Kernel.CE.convolution_weight_formula
#print axioms GlobalResolutions.Kernel.CE.convolution_weight_formula

#check GlobalResolutions.Kernel.CE.inputMap_word
#print axioms GlobalResolutions.Kernel.CE.inputMap_word

#check GlobalResolutions.Kernel.CE.inputMap_left
#print axioms GlobalResolutions.Kernel.CE.inputMap_left

#check GlobalResolutions.Kernel.CE.inputMap_right
#print axioms GlobalResolutions.Kernel.CE.inputMap_right

#check GlobalResolutions.Kernel.CE.realPairing_mul_word
#print axioms GlobalResolutions.Kernel.CE.realPairing_mul_word

#check GlobalResolutions.Kernel.CE.realPairing_mul
#print axioms GlobalResolutions.Kernel.CE.realPairing_mul

#check GlobalResolutions.Kernel.CE.realPairing_weight
#print axioms GlobalResolutions.Kernel.CE.realPairing_weight

#check GlobalResolutions.Kernel.CE.geometric_cochain_iff
#print axioms GlobalResolutions.Kernel.CE.geometric_cochain_iff

#check GlobalResolutions.Kernel.CE.tensorEvaluation
#print axioms GlobalResolutions.Kernel.CE.tensorEvaluation

#check GlobalResolutions.Kernel.CE.tensorEvaluation_apply
#print axioms GlobalResolutions.Kernel.CE.tensorEvaluation_apply

#check GlobalResolutions.Kernel.CE.tensorEvaluation_weight
#print axioms GlobalResolutions.Kernel.CE.tensorEvaluation_weight

#check GlobalResolutions.Kernel.CE.tensorEvaluation_tmul
#print axioms GlobalResolutions.Kernel.CE.tensorEvaluation_tmul

#check GlobalResolutions.Kernel.CE.mixedWord
#print axioms GlobalResolutions.Kernel.CE.mixedWord

#check GlobalResolutions.Kernel.CE.mixedWord_cons
#print axioms GlobalResolutions.Kernel.CE.mixedWord_cons

#check GlobalResolutions.Kernel.CE.mixedWord_append
#print axioms GlobalResolutions.Kernel.CE.mixedWord_append

#check GlobalResolutions.Kernel.CE.mixedWord_map_of
#print axioms GlobalResolutions.Kernel.CE.mixedWord_map_of

#check GlobalResolutions.Kernel.CE.MixedWordLaw
#print axioms GlobalResolutions.Kernel.CE.MixedWordLaw

#check GlobalResolutions.Kernel.CE.mixedWordLaw_of_linear
#print axioms GlobalResolutions.Kernel.CE.mixedWordLaw_of_linear

#check GlobalResolutions.Kernel.CE.mixedWord_lift_iff
#print axioms GlobalResolutions.Kernel.CE.mixedWord_lift_iff

#check GlobalResolutions.Kernel.CE.arity_wordLaw
#print axioms GlobalResolutions.Kernel.CE.arity_wordLaw

#check GlobalResolutions.Kernel.CE.arityProjection
#print axioms GlobalResolutions.Kernel.CE.arityProjection

#check GlobalResolutions.Kernel.CE.arityProjection_word
#print axioms GlobalResolutions.Kernel.CE.arityProjection_word

#check GlobalResolutions.Kernel.CE.arityProjection_homogeneous
#print axioms GlobalResolutions.Kernel.CE.arityProjection_homogeneous

#check GlobalResolutions.Kernel.CE.arityProjection_idempotent
#print axioms GlobalResolutions.Kernel.CE.arityProjection_idempotent

#check GlobalResolutions.Kernel.CE.arityProjection_orthogonal
#print axioms GlobalResolutions.Kernel.CE.arityProjection_orthogonal

#check GlobalResolutions.Kernel.CE.sum_arityProjection
#print axioms GlobalResolutions.Kernel.CE.sum_arityProjection

#check GlobalResolutions.Kernel.CE.arityPart
#print axioms GlobalResolutions.Kernel.CE.arityPart

#check GlobalResolutions.Kernel.CE.arityPart_apply
#print axioms GlobalResolutions.Kernel.CE.arityPart_apply

#check GlobalResolutions.Kernel.CE.sum_arityPart
#print axioms GlobalResolutions.Kernel.CE.sum_arityPart

#check GlobalResolutions.Kernel.CE.aritySpace
#print axioms GlobalResolutions.Kernel.CE.aritySpace

#check GlobalResolutions.Kernel.CE.mem_aritySpace
#print axioms GlobalResolutions.Kernel.CE.mem_aritySpace

#check GlobalResolutions.Kernel.CE.arityPart_on_space
#print axioms GlobalResolutions.Kernel.CE.arityPart_on_space

#check GlobalResolutions.Kernel.CE.aritySpace_eq_bot
#print axioms GlobalResolutions.Kernel.CE.aritySpace_eq_bot

#check GlobalResolutions.Kernel.CE.arityDecomposition
#print axioms GlobalResolutions.Kernel.CE.arityDecomposition

#check GlobalResolutions.Kernel.CE.arityDecomposition_apply
#print axioms GlobalResolutions.Kernel.CE.arityDecomposition_apply

#check GlobalResolutions.Kernel.CE.arityDecomposition_symm_apply
#print axioms GlobalResolutions.Kernel.CE.arityDecomposition_symm_apply

#check GlobalResolutions.Kernel.CE.aritySpace_finite_projective
#print axioms GlobalResolutions.Kernel.CE.aritySpace_finite_projective

#check GlobalResolutions.Kernel.CE.input_aritySpace_finite_projective
#print axioms GlobalResolutions.Kernel.CE.input_aritySpace_finite_projective

#check GlobalResolutions.Kernel.CE.cochain_aritySpace_finite_projective
#print axioms GlobalResolutions.Kernel.CE.cochain_aritySpace_finite_projective

#check GlobalResolutions.Kernel.CE.pairing_arityProjection
#print axioms GlobalResolutions.Kernel.CE.pairing_arityProjection

#check GlobalResolutions.Kernel.CE.gradedPair_arityPart
#print axioms GlobalResolutions.Kernel.CE.gradedPair_arityPart

#check GlobalResolutions.Kernel.CE.arityPair
#print axioms GlobalResolutions.Kernel.CE.arityPair

#check GlobalResolutions.Kernel.CE.arityPair_apply
#print axioms GlobalResolutions.Kernel.CE.arityPair_apply

#check GlobalResolutions.Kernel.CE.weightSign
#print axioms GlobalResolutions.Kernel.CE.weightSign

#check GlobalResolutions.Kernel.CE.weightSign_apply
#print axioms GlobalResolutions.Kernel.CE.weightSign_apply

#check GlobalResolutions.Kernel.CE.weightSign_one
#print axioms GlobalResolutions.Kernel.CE.weightSign_one

#check GlobalResolutions.Kernel.CE.weightSign_mul
#print axioms GlobalResolutions.Kernel.CE.weightSign_mul

#check GlobalResolutions.Kernel.CE.weightSign_comm
#print axioms GlobalResolutions.Kernel.CE.weightSign_comm

#check GlobalResolutions.Kernel.CE.weightSign_symbol
#print axioms GlobalResolutions.Kernel.CE.weightSign_symbol

#check GlobalResolutions.Kernel.CE.symbol_mul_weightSign
#print axioms GlobalResolutions.Kernel.CE.symbol_mul_weightSign

#check GlobalResolutions.Kernel.CE.orbit
#print axioms GlobalResolutions.Kernel.CE.orbit

#check GlobalResolutions.Kernel.CE.orbit_one
#print axioms GlobalResolutions.Kernel.CE.orbit_one

#check GlobalResolutions.Kernel.CE.orbit_cons
#print axioms GlobalResolutions.Kernel.CE.orbit_cons

#check GlobalResolutions.Kernel.CE.cutAction
#print axioms GlobalResolutions.Kernel.CE.cutAction

#check GlobalResolutions.Kernel.CE.cutAction_tmul
#print axioms GlobalResolutions.Kernel.CE.cutAction_tmul

#check GlobalResolutions.Kernel.CE.zsmul_left_tensor
#print axioms GlobalResolutions.Kernel.CE.zsmul_left_tensor

#check GlobalResolutions.Kernel.CE.zsmul_right_tensor
#print axioms GlobalResolutions.Kernel.CE.zsmul_right_tensor

#check GlobalResolutions.Kernel.CE.zsmul_tensor_add
#print axioms GlobalResolutions.Kernel.CE.zsmul_tensor_add

#check GlobalResolutions.Kernel.CE.koszul_tensor_twice
#print axioms GlobalResolutions.Kernel.CE.koszul_tensor_twice

#check GlobalResolutions.Kernel.CE.cutAction_signed
#print axioms GlobalResolutions.Kernel.CE.cutAction_signed

#check GlobalResolutions.Kernel.CE.cutAction_signed_real
#print axioms GlobalResolutions.Kernel.CE.cutAction_signed_real

#check GlobalResolutions.Kernel.CE.coproduct
#print axioms GlobalResolutions.Kernel.CE.coproduct

#check GlobalResolutions.Kernel.CE.coproduct_one
#print axioms GlobalResolutions.Kernel.CE.coproduct_one

#check GlobalResolutions.Kernel.CE.coproduct_cons
#print axioms GlobalResolutions.Kernel.CE.coproduct_cons

#check GlobalResolutions.Kernel.CE.coproduct_symbol
#print axioms GlobalResolutions.Kernel.CE.coproduct_symbol

#check GlobalResolutions.Kernel.CE.cutAppend
#print axioms GlobalResolutions.Kernel.CE.cutAppend

#check GlobalResolutions.Kernel.CE.cutAppend_tmul
#print axioms GlobalResolutions.Kernel.CE.cutAppend_tmul

#check GlobalResolutions.Kernel.CE.cutAppend_comm
#print axioms GlobalResolutions.Kernel.CE.cutAppend_comm

#check GlobalResolutions.Kernel.CE.coproduct_snoc
#print axioms GlobalResolutions.Kernel.CE.coproduct_snoc

#check GlobalResolutions.Kernel.CE.coproduct_word
#print axioms GlobalResolutions.Kernel.CE.coproduct_word

#check GlobalResolutions.Kernel.CE.gradedTensor_induction
#print axioms GlobalResolutions.Kernel.CE.gradedTensor_induction

#check GlobalResolutions.Kernel.CE.tensorPart
#print axioms GlobalResolutions.Kernel.CE.tensorPart

#check GlobalResolutions.Kernel.CE.tmul_mem_tensorPart
#print axioms GlobalResolutions.Kernel.CE.tmul_mem_tensorPart

#check GlobalResolutions.Kernel.CE.tensorPart_induction
#print axioms GlobalResolutions.Kernel.CE.tensorPart_induction

#check GlobalResolutions.Kernel.CE.tensorPart_internal
#print axioms GlobalResolutions.Kernel.CE.tensorPart_internal

#check GlobalResolutions.Kernel.CE.leftWt_add_rightWt
#print axioms GlobalResolutions.Kernel.CE.leftWt_add_rightWt

#check GlobalResolutions.Kernel.CE.coproduct_mem_tensorPart
#print axioms GlobalResolutions.Kernel.CE.coproduct_mem_tensorPart

#check GlobalResolutions.Kernel.CE.augmentationProjection
#print axioms GlobalResolutions.Kernel.CE.augmentationProjection

#check GlobalResolutions.Kernel.CE.augmentationProjection_eq_zero
#print axioms GlobalResolutions.Kernel.CE.augmentationProjection_eq_zero

#check GlobalResolutions.Kernel.CE.tensorOutputs
#print axioms GlobalResolutions.Kernel.CE.tensorOutputs

#check GlobalResolutions.Kernel.CE.projectedIterate
#print axioms GlobalResolutions.Kernel.CE.projectedIterate

#check GlobalResolutions.Kernel.CE.projectedIterate_eq_zero_of_lt
#print axioms GlobalResolutions.Kernel.CE.projectedIterate_eq_zero_of_lt

#check GlobalResolutions.Kernel.CE.coproduct_conilpotent
#print axioms GlobalResolutions.Kernel.CE.coproduct_conilpotent

#check GlobalResolutions.Kernel.CE.exists_sum_arityProjection
#print axioms GlobalResolutions.Kernel.CE.exists_sum_arityProjection

#check GlobalResolutions.Kernel.CE.eq_iff_arityProjection
#print axioms GlobalResolutions.Kernel.CE.eq_iff_arityProjection

#check GlobalResolutions.Kernel.CE.arityProjection_one_linearPart
#print axioms GlobalResolutions.Kernel.CE.arityProjection_one_linearPart

#check GlobalResolutions.Kernel.CE.arityProjection_one_mem_range_linearPart
#print axioms GlobalResolutions.Kernel.CE.arityProjection_one_mem_range_linearPart

#check GlobalResolutions.Kernel.CE.cogeneratorProjection
#print axioms GlobalResolutions.Kernel.CE.cogeneratorProjection

#check GlobalResolutions.Kernel.CE.linearPart_cogeneratorProjection
#print axioms GlobalResolutions.Kernel.CE.linearPart_cogeneratorProjection

#check GlobalResolutions.Kernel.CE.cogeneratorProjection_linearPart
#print axioms GlobalResolutions.Kernel.CE.cogeneratorProjection_linearPart

#check GlobalResolutions.Kernel.CE.arityProjection_one_eq_iff_existsUnique_linearPart
#print axioms GlobalResolutions.Kernel.CE.arityProjection_one_eq_iff_existsUnique_linearPart

#check GlobalResolutions.Kernel.CE.signTensorOfGrading
#print axioms GlobalResolutions.Kernel.CE.signTensorOfGrading

#check GlobalResolutions.Kernel.CE.signTensorOfGrading_tmul
#print axioms GlobalResolutions.Kernel.CE.signTensorOfGrading_tmul

#check GlobalResolutions.Kernel.CE.signTensor
#print axioms GlobalResolutions.Kernel.CE.signTensor

#check GlobalResolutions.Kernel.CE.signTensor_tmul
#print axioms GlobalResolutions.Kernel.CE.signTensor_tmul

#check GlobalResolutions.Kernel.CE.gradedSwap
#print axioms GlobalResolutions.Kernel.CE.gradedSwap

#check GlobalResolutions.Kernel.CE.gradedSwap_tmul
#print axioms GlobalResolutions.Kernel.CE.gradedSwap_tmul

#check GlobalResolutions.Kernel.CE.gradedSwap_involutive
#print axioms GlobalResolutions.Kernel.CE.gradedSwap_involutive

#check GlobalResolutions.Kernel.CE.signedEval
#print axioms GlobalResolutions.Kernel.CE.signedEval

#check GlobalResolutions.Kernel.CE.signedEval_tmul
#print axioms GlobalResolutions.Kernel.CE.signedEval_tmul

#check GlobalResolutions.Kernel.CE.signedEval_weight_right
#print axioms GlobalResolutions.Kernel.CE.signedEval_weight_right

#check GlobalResolutions.Kernel.CE.signedConvolution
#print axioms GlobalResolutions.Kernel.CE.signedConvolution

#check GlobalResolutions.Kernel.CE.signedConvolution_weight
#print axioms GlobalResolutions.Kernel.CE.signedConvolution_weight

#check GlobalResolutions.Kernel.CE.constantTerm_weightSign
#print axioms GlobalResolutions.Kernel.CE.constantTerm_weightSign

#check GlobalResolutions.Kernel.CE.rTensor_constantTerm_coproduct
#print axioms GlobalResolutions.Kernel.CE.rTensor_constantTerm_coproduct

#check GlobalResolutions.Kernel.CE.lTensor_constantTerm_coproduct
#print axioms GlobalResolutions.Kernel.CE.lTensor_constantTerm_coproduct

#check GlobalResolutions.Kernel.CE.mul_cutAction
#print axioms GlobalResolutions.Kernel.CE.mul_cutAction

#check GlobalResolutions.Kernel.CE.mul_coproduct_wordValue
#print axioms GlobalResolutions.Kernel.CE.mul_coproduct_wordValue

#check GlobalResolutions.Kernel.CE.gradedSwap_cutAction
#print axioms GlobalResolutions.Kernel.CE.gradedSwap_cutAction

#check GlobalResolutions.Kernel.CE.gradedSwap_coproduct
#print axioms GlobalResolutions.Kernel.CE.gradedSwap_coproduct

#check GlobalResolutions.Kernel.CE.tensor_weightSign
#print axioms GlobalResolutions.Kernel.CE.tensor_weightSign

#check GlobalResolutions.Kernel.CE.coproduct_weightSign
#print axioms GlobalResolutions.Kernel.CE.coproduct_weightSign

#check GlobalResolutions.Kernel.CE.tripleAction
#print axioms GlobalResolutions.Kernel.CE.tripleAction

#check GlobalResolutions.Kernel.CE.tripleAction_tmul
#print axioms GlobalResolutions.Kernel.CE.tripleAction_tmul

#check GlobalResolutions.Kernel.CE.tripleAction_assoc
#print axioms GlobalResolutions.Kernel.CE.tripleAction_assoc

#check GlobalResolutions.Kernel.CE.coproduct_coassoc
#print axioms GlobalResolutions.Kernel.CE.coproduct_coassoc

#check GlobalResolutions.Kernel.CE.mul_coproduct_iff_arityProjection
#print axioms GlobalResolutions.Kernel.CE.mul_coproduct_iff_arityProjection

#check GlobalResolutions.Kernel.CE.coproduct_linearPart
#print axioms GlobalResolutions.Kernel.CE.coproduct_linearPart

#check GlobalResolutions.Kernel.CE.coproduct_primitive_iff
#print axioms GlobalResolutions.Kernel.CE.coproduct_primitive_iff

#check GlobalResolutions.Kernel.CE.primitive_eq_of_projection_eq
#print axioms GlobalResolutions.Kernel.CE.primitive_eq_of_projection_eq

#check GlobalResolutions.Kernel.CE.suspendedCoalgebra
#print axioms GlobalResolutions.Kernel.CE.suspendedCoalgebra

#check GlobalResolutions.Kernel.CE.coaugmentation_counit
#print axioms GlobalResolutions.Kernel.CE.coaugmentation_counit

#check GlobalResolutions.Kernel.CE.coproduct_coaugmentation
#print axioms GlobalResolutions.Kernel.CE.coproduct_coaugmentation

#check GlobalResolutions.Kernel.CE.signedEval_realPairing_word
#print axioms GlobalResolutions.Kernel.CE.signedEval_realPairing_word

#check GlobalResolutions.Kernel.CE.realPairing_mul_coproduct
#print axioms GlobalResolutions.Kernel.CE.realPairing_mul_coproduct

#check GlobalResolutions.Kernel.CE.realPairing_mul_weight
#print axioms GlobalResolutions.Kernel.CE.realPairing_mul_weight

#check GlobalResolutions.Kernel.CE.HasWeightShift
#print axioms GlobalResolutions.Kernel.CE.HasWeightShift

#check GlobalResolutions.Kernel.CE.coderivationTensor
#print axioms GlobalResolutions.Kernel.CE.coderivationTensor

#check GlobalResolutions.Kernel.CE.coderivationTensor_tmul
#print axioms GlobalResolutions.Kernel.CE.coderivationTensor_tmul

#check GlobalResolutions.Kernel.CE.CoderivationLaw
#print axioms GlobalResolutions.Kernel.CE.CoderivationLaw

#check GlobalResolutions.Kernel.CE.insertComponent
#print axioms GlobalResolutions.Kernel.CE.insertComponent

#check GlobalResolutions.Kernel.CE.insertComponent_tmul
#print axioms GlobalResolutions.Kernel.CE.insertComponent_tmul

#check GlobalResolutions.Kernel.CE.coderivationLift
#print axioms GlobalResolutions.Kernel.CE.coderivationLift

#check GlobalResolutions.Kernel.CE.coderivationLift_one
#print axioms GlobalResolutions.Kernel.CE.coderivationLift_one

#check GlobalResolutions.Kernel.CE.gradedSwap_rTensor
#print axioms GlobalResolutions.Kernel.CE.gradedSwap_rTensor

#check GlobalResolutions.Kernel.CE.coderivationTensor_coproduct
#print axioms GlobalResolutions.Kernel.CE.coderivationTensor_coproduct

#check GlobalResolutions.Kernel.CE.coproduct_linearPart_mul
#print axioms GlobalResolutions.Kernel.CE.coproduct_linearPart_mul

#check GlobalResolutions.Kernel.CE.coproduct_coderivationLift
#print axioms GlobalResolutions.Kernel.CE.coproduct_coderivationLift

#check GlobalResolutions.Kernel.CE.coderivationLift_word
#print axioms GlobalResolutions.Kernel.CE.coderivationLift_word

#check GlobalResolutions.Kernel.CE.coderivationLift_symbol
#print axioms GlobalResolutions.Kernel.CE.coderivationLift_symbol

#check GlobalResolutions.Kernel.CE.coderivationLift_mul_symbol
#print axioms GlobalResolutions.Kernel.CE.coderivationLift_mul_symbol

#check GlobalResolutions.Kernel.CE.hasWeightShift_iff_wordValue
#print axioms GlobalResolutions.Kernel.CE.hasWeightShift_iff_wordValue

#check GlobalResolutions.Kernel.CE.HasWeightShift.cogenerators
#print axioms GlobalResolutions.Kernel.CE.HasWeightShift.cogenerators

#check GlobalResolutions.Kernel.CE.HasWeightShift.map_one_of_neg
#print axioms GlobalResolutions.Kernel.CE.HasWeightShift.map_one_of_neg

#check GlobalResolutions.Kernel.CE.cogeneratorProjection_linearPart_mul
#print axioms GlobalResolutions.Kernel.CE.cogeneratorProjection_linearPart_mul

#check GlobalResolutions.Kernel.CE.cogeneratorProjection_coderivationLift
#print axioms GlobalResolutions.Kernel.CE.cogeneratorProjection_coderivationLift

#check GlobalResolutions.Kernel.CE.hasWeightShift_coderivationLift
#print axioms GlobalResolutions.Kernel.CE.hasWeightShift_coderivationLift

#check GlobalResolutions.Kernel.CE.coderivationLaw_coderivationLift
#print axioms GlobalResolutions.Kernel.CE.coderivationLaw_coderivationLift

#check GlobalResolutions.Kernel.CE.coderivationLift_one_eq_zero_iff
#print axioms GlobalResolutions.Kernel.CE.coderivationLift_one_eq_zero_iff

#check GlobalResolutions.Kernel.CE.hasWeightShift_coderivationLift_iff
#print axioms GlobalResolutions.Kernel.CE.hasWeightShift_coderivationLift_iff

#check GlobalResolutions.Kernel.CE.weightSign_add
#print axioms GlobalResolutions.Kernel.CE.weightSign_add

#check GlobalResolutions.Kernel.CE.HasWeightShift.square
#print axioms GlobalResolutions.Kernel.CE.HasWeightShift.square

#check GlobalResolutions.Kernel.CE.HasWeightShift.weightSign_odd
#print axioms GlobalResolutions.Kernel.CE.HasWeightShift.weightSign_odd

#check GlobalResolutions.Kernel.CE.coderivationTensor_square
#print axioms GlobalResolutions.Kernel.CE.coderivationTensor_square

#check GlobalResolutions.Kernel.CE.CoderivationLaw.square
#print axioms GlobalResolutions.Kernel.CE.CoderivationLaw.square

#check GlobalResolutions.Kernel.CE.cogeneratorProjection_coderivationLift_sq
#print axioms GlobalResolutions.Kernel.CE.cogeneratorProjection_coderivationLift_sq

#check GlobalResolutions.Kernel.CE.cogeneratorProjection_coderivationLift_sq_word
#print axioms GlobalResolutions.Kernel.CE.cogeneratorProjection_coderivationLift_sq_word

#check GlobalResolutions.Kernel.CE.cogeneratorProjection_coderivationLift_sq_positive
#print axioms GlobalResolutions.Kernel.CE.cogeneratorProjection_coderivationLift_sq_positive

#check GlobalResolutions.Kernel.CE.projectPiece_linearPart
#print axioms GlobalResolutions.Kernel.CE.projectPiece_linearPart

#check GlobalResolutions.Kernel.CE.homogeneous_linearPart_iff
#print axioms GlobalResolutions.Kernel.CE.homogeneous_linearPart_iff

#check GlobalResolutions.Kernel.CE.CoderivationLaw.ext
#print axioms GlobalResolutions.Kernel.CE.CoderivationLaw.ext

#check GlobalResolutions.Kernel.CE.coderivationLaw_zero
#print axioms GlobalResolutions.Kernel.CE.coderivationLaw_zero

#check GlobalResolutions.Kernel.CE.existsUnique_coderivation
#print axioms GlobalResolutions.Kernel.CE.existsUnique_coderivation

#check GlobalResolutions.Kernel.CE.CoderivationLaw.eq_lift
#print axioms GlobalResolutions.Kernel.CE.CoderivationLaw.eq_lift

#check GlobalResolutions.Kernel.CE.CoderivationLaw.eq_zero_iff
#print axioms GlobalResolutions.Kernel.CE.CoderivationLaw.eq_zero_iff

#check GlobalResolutions.Kernel.CE.CoderivationLaw.sq_eq_zero_iff
#print axioms GlobalResolutions.Kernel.CE.CoderivationLaw.sq_eq_zero_iff

#check GlobalResolutions.Kernel.CE.CoderivationLaw.sq_eq_zero_iff_word
#print axioms GlobalResolutions.Kernel.CE.CoderivationLaw.sq_eq_zero_iff_word

#check GlobalResolutions.Kernel.CE.coderivationLift_sq_eq_zero_iff
#print axioms GlobalResolutions.Kernel.CE.coderivationLift_sq_eq_zero_iff

#check GlobalResolutions.Kernel.CE.component_degree_iff
#print axioms GlobalResolutions.Kernel.CE.component_degree_iff

#check GlobalResolutions.Kernel.CE.existsUnique_coderivation_iff
#print axioms GlobalResolutions.Kernel.CE.existsUnique_coderivation_iff

#check GlobalResolutions.Kernel.CE.minus_one_coderivation
#print axioms GlobalResolutions.Kernel.CE.minus_one_coderivation

#check GlobalResolutions.Kernel.CE.decalage
#print axioms GlobalResolutions.Kernel.CE.decalage

#check GlobalResolutions.Kernel.CE.decalage_ofFn
#print axioms GlobalResolutions.Kernel.CE.decalage_ofFn

#check GlobalResolutions.Kernel.CE.decalage_append
#print axioms GlobalResolutions.Kernel.CE.decalage_append

#check GlobalResolutions.Kernel.CE.decalage_insertion
#print axioms GlobalResolutions.Kernel.CE.decalage_insertion

#check GlobalResolutions.Kernel.CE.slotDegrees
#print axioms GlobalResolutions.Kernel.CE.slotDegrees

#check GlobalResolutions.Kernel.CE.slotInputs
#print axioms GlobalResolutions.Kernel.CE.slotInputs

#check GlobalResolutions.Kernel.CE.inputWeight_slots
#print axioms GlobalResolutions.Kernel.CE.inputWeight_slots

#check GlobalResolutions.Kernel.CE.MultilinearLaw
#print axioms GlobalResolutions.Kernel.CE.MultilinearLaw

#check GlobalResolutions.Kernel.CE.BracketLaw
#print axioms GlobalResolutions.Kernel.CE.BracketLaw

#check GlobalResolutions.Kernel.CE.MultilinearLaw.zsmul
#print axioms GlobalResolutions.Kernel.CE.MultilinearLaw.zsmul

#check GlobalResolutions.Kernel.CE.MultilinearLaw.zero
#print axioms GlobalResolutions.Kernel.CE.MultilinearLaw.zero

#check GlobalResolutions.Kernel.CE.multilinearLaw_iff
#print axioms GlobalResolutions.Kernel.CE.multilinearLaw_iff

#check GlobalResolutions.Kernel.CE.multilinearFamily_ofFn
#print axioms GlobalResolutions.Kernel.CE.multilinearFamily_ofFn

#check GlobalResolutions.Kernel.CE.multilinearLaw_of_family
#print axioms GlobalResolutions.Kernel.CE.multilinearLaw_of_family

#check GlobalResolutions.Kernel.CE.MultilinearLaw.bracketLaw_of_slots
#print axioms GlobalResolutions.Kernel.CE.MultilinearLaw.bracketLaw_of_slots

#check GlobalResolutions.Kernel.CE.slotSign
#print axioms GlobalResolutions.Kernel.CE.slotSign

#check GlobalResolutions.Kernel.CE.slotSign_of
#print axioms GlobalResolutions.Kernel.CE.slotSign_of

#check GlobalResolutions.Kernel.CE.slotSign_involutive
#print axioms GlobalResolutions.Kernel.CE.slotSign_involutive

#check GlobalResolutions.Kernel.CE.slotSign_of_support
#print axioms GlobalResolutions.Kernel.CE.slotSign_of_support

#check GlobalResolutions.Kernel.CE.decalageInputs
#print axioms GlobalResolutions.Kernel.CE.decalageInputs

#check GlobalResolutions.Kernel.CE.length_decalageInputs
#print axioms GlobalResolutions.Kernel.CE.length_decalageInputs

#check GlobalResolutions.Kernel.CE.decalageInputs_append
#print axioms GlobalResolutions.Kernel.CE.decalageInputs_append

#check GlobalResolutions.Kernel.CE.decalageInputs_involutive
#print axioms GlobalResolutions.Kernel.CE.decalageInputs_involutive

#check GlobalResolutions.Kernel.CE.applyDecalage
#print axioms GlobalResolutions.Kernel.CE.applyDecalage

#check GlobalResolutions.Kernel.CE.applyDecalage_involutive
#print axioms GlobalResolutions.Kernel.CE.applyDecalage_involutive

#check GlobalResolutions.Kernel.CE.MultilinearLaw.applyDecalage
#print axioms GlobalResolutions.Kernel.CE.MultilinearLaw.applyDecalage

#check GlobalResolutions.Kernel.CE.MultilinearLaw.decalage_suffix
#print axioms GlobalResolutions.Kernel.CE.MultilinearLaw.decalage_suffix

#check GlobalResolutions.Kernel.CE.MultilinearLaw.applyDecalage_slots
#print axioms GlobalResolutions.Kernel.CE.MultilinearLaw.applyDecalage_slots

#check GlobalResolutions.Kernel.CE.MultilinearLaw.applyDecalage_cons
#print axioms GlobalResolutions.Kernel.CE.MultilinearLaw.applyDecalage_cons

#check GlobalResolutions.Kernel.CE.BracketLaw.suspend
#print axioms GlobalResolutions.Kernel.CE.BracketLaw.suspend

#check GlobalResolutions.Kernel.CE.bracketLaw_of_suspended
#print axioms GlobalResolutions.Kernel.CE.bracketLaw_of_suspended

#check GlobalResolutions.Kernel.CE.BracketLaw.component
#print axioms GlobalResolutions.Kernel.CE.BracketLaw.component

#check GlobalResolutions.Kernel.CE.BracketLaw.component_mixed
#print axioms GlobalResolutions.Kernel.CE.BracketLaw.component_mixed

#check GlobalResolutions.Kernel.CE.BracketLaw.component_unique
#print axioms GlobalResolutions.Kernel.CE.BracketLaw.component_unique

#check GlobalResolutions.Kernel.CE.BracketLaw.component_slots
#print axioms GlobalResolutions.Kernel.CE.BracketLaw.component_slots

#check GlobalResolutions.Kernel.CE.BracketLaw.component_slot
#print axioms GlobalResolutions.Kernel.CE.BracketLaw.component_slot

#check GlobalResolutions.Kernel.CE.BracketLaw.component_degree
#print axioms GlobalResolutions.Kernel.CE.BracketLaw.component_degree

#check GlobalResolutions.Kernel.CE.BracketLaw.component_one
#print axioms GlobalResolutions.Kernel.CE.BracketLaw.component_one

#check GlobalResolutions.Kernel.CE.BracketLaw.coderivation
#print axioms GlobalResolutions.Kernel.CE.BracketLaw.coderivation

#check GlobalResolutions.Kernel.CE.BracketLaw.coderivation_degree
#print axioms GlobalResolutions.Kernel.CE.BracketLaw.coderivation_degree

#check GlobalResolutions.Kernel.CE.BracketLaw.coderivation_law
#print axioms GlobalResolutions.Kernel.CE.BracketLaw.coderivation_law

#check GlobalResolutions.Kernel.CE.BracketLaw.coderivation_one
#print axioms GlobalResolutions.Kernel.CE.BracketLaw.coderivation_one

#check GlobalResolutions.Kernel.CE.BracketLaw.coderivation_projection
#print axioms GlobalResolutions.Kernel.CE.BracketLaw.coderivation_projection

#check GlobalResolutions.Kernel.CE.BracketLaw.component_letter
#print axioms GlobalResolutions.Kernel.CE.BracketLaw.component_letter

#check GlobalResolutions.Kernel.CE.BracketLaw.coderivation_unary
#print axioms GlobalResolutions.Kernel.CE.BracketLaw.coderivation_unary

#check GlobalResolutions.Kernel.CE.BracketLaw.differential
#print axioms GlobalResolutions.Kernel.CE.BracketLaw.differential

#check GlobalResolutions.Kernel.CE.BracketLaw.unary
#print axioms GlobalResolutions.Kernel.CE.BracketLaw.unary

#check GlobalResolutions.Kernel.CE.BracketLaw.differential_eq
#print axioms GlobalResolutions.Kernel.CE.BracketLaw.differential_eq

#check GlobalResolutions.Kernel.CE.BracketLaw.differential_slot
#print axioms GlobalResolutions.Kernel.CE.BracketLaw.differential_slot

#check GlobalResolutions.Kernel.CE.bracketsOf
#print axioms GlobalResolutions.Kernel.CE.bracketsOf

#check GlobalResolutions.Kernel.CE.HasWeightShift.bracketsOf
#print axioms GlobalResolutions.Kernel.CE.HasWeightShift.bracketsOf

#check GlobalResolutions.Kernel.CE.HasWeightShift.component_bracketsOf
#print axioms GlobalResolutions.Kernel.CE.HasWeightShift.component_bracketsOf

#check GlobalResolutions.Kernel.CE.CoderivationLaw.coderivation_bracketsOf
#print axioms GlobalResolutions.Kernel.CE.CoderivationLaw.coderivation_bracketsOf

#check GlobalResolutions.Kernel.CE.BracketLaw.bracketsOf_coderivation
#print axioms GlobalResolutions.Kernel.CE.BracketLaw.bracketsOf_coderivation

#check GlobalResolutions.Kernel.CE.bracketCoderivationEquiv
#print axioms GlobalResolutions.Kernel.CE.bracketCoderivationEquiv

#check GlobalResolutions.Kernel.CE.koszul_inversionWeight_one
#print axioms GlobalResolutions.Kernel.CE.koszul_inversionWeight_one

#check GlobalResolutions.Kernel.CE.decalage_perm
#print axioms GlobalResolutions.Kernel.CE.decalage_perm

#check GlobalResolutions.Kernel.CE.decalage_slots_perm
#print axioms GlobalResolutions.Kernel.CE.decalage_slots_perm

#check GlobalResolutions.Kernel.CE.BracketLaw.perm
#print axioms GlobalResolutions.Kernel.CE.BracketLaw.perm

#check GlobalResolutions.Kernel.CE.IsUnshuffle
#print axioms GlobalResolutions.Kernel.CE.IsUnshuffle

#check GlobalResolutions.Kernel.CE.decidableIsUnshuffle
#print axioms GlobalResolutions.Kernel.CE.decidableIsUnshuffle

#check GlobalResolutions.Kernel.CE.Unshuffle
#print axioms GlobalResolutions.Kernel.CE.Unshuffle

#check GlobalResolutions.Kernel.CE.Unshuffle.cut
#print axioms GlobalResolutions.Kernel.CE.Unshuffle.cut

#check GlobalResolutions.Kernel.CE.Unshuffle.cut_bijective
#print axioms GlobalResolutions.Kernel.CE.Unshuffle.cut_bijective

#check GlobalResolutions.Kernel.CE.unshuffleEquiv
#print axioms GlobalResolutions.Kernel.CE.unshuffleEquiv

#check GlobalResolutions.Kernel.CE.unshuffleEquiv_cut
#print axioms GlobalResolutions.Kernel.CE.unshuffleEquiv_cut

#check GlobalResolutions.Kernel.CE.unshuffleEquiv_take
#print axioms GlobalResolutions.Kernel.CE.unshuffleEquiv_take

#check GlobalResolutions.Kernel.CE.unshuffleEquiv_drop
#print axioms GlobalResolutions.Kernel.CE.unshuffleEquiv_drop

#check GlobalResolutions.Kernel.CE.unshuffleEquiv_size
#print axioms GlobalResolutions.Kernel.CE.unshuffleEquiv_size

#check GlobalResolutions.Kernel.CE.cross_eq_inversionWeight
#print axioms GlobalResolutions.Kernel.CE.cross_eq_inversionWeight

#check GlobalResolutions.Kernel.CE.leftWord_eq_wordValue_filter
#print axioms GlobalResolutions.Kernel.CE.leftWord_eq_wordValue_filter

#check GlobalResolutions.Kernel.CE.rightWord_eq_wordValue_filter
#print axioms GlobalResolutions.Kernel.CE.rightWord_eq_wordValue_filter

#check GlobalResolutions.Kernel.CE.unshuffleEquiv_pos_iff
#print axioms GlobalResolutions.Kernel.CE.unshuffleEquiv_pos_iff

#check GlobalResolutions.Kernel.CE.sum_pos_unshuffles
#print axioms GlobalResolutions.Kernel.CE.sum_pos_unshuffles

#check GlobalResolutions.Kernel.CE.jacobiTerm
#print axioms GlobalResolutions.Kernel.CE.jacobiTerm

#check GlobalResolutions.Kernel.CE.jacobiator
#print axioms GlobalResolutions.Kernel.CE.jacobiator

#check GlobalResolutions.Kernel.CE.JacobiIdentities
#print axioms GlobalResolutions.Kernel.CE.JacobiIdentities

#check GlobalResolutions.Kernel.CE.jacobiator_zero
#print axioms GlobalResolutions.Kernel.CE.jacobiator_zero

#check GlobalResolutions.Kernel.CE.jacobiator_one
#print axioms GlobalResolutions.Kernel.CE.jacobiator_one

#check GlobalResolutions.Kernel.CE.jacobiator_eq_zero_iff
#print axioms GlobalResolutions.Kernel.CE.jacobiator_eq_zero_iff

#check GlobalResolutions.Kernel.CE.BracketLaw.component_insert
#print axioms GlobalResolutions.Kernel.CE.BracketLaw.component_insert

#check GlobalResolutions.Kernel.CE.BracketLaw.jacobi_cut
#print axioms GlobalResolutions.Kernel.CE.BracketLaw.jacobi_cut

#check GlobalResolutions.Kernel.CE.BracketLaw.project_square
#print axioms GlobalResolutions.Kernel.CE.BracketLaw.project_square

#check GlobalResolutions.Kernel.CE.BracketLaw.square_iff
#print axioms GlobalResolutions.Kernel.CE.BracketLaw.square_iff

#check GlobalResolutions.Kernel.CE.decalage_jacobi
#print axioms GlobalResolutions.Kernel.CE.decalage_jacobi

#check GlobalResolutions.Kernel.CE.CoderivationLaw.jacobi_iff
#print axioms GlobalResolutions.Kernel.CE.CoderivationLaw.jacobi_iff

#check GlobalResolutions.Kernel.CE.CochainDegree
#print axioms GlobalResolutions.Kernel.CE.CochainDegree

#check GlobalResolutions.Kernel.CE.CochainDegree.add
#print axioms GlobalResolutions.Kernel.CE.CochainDegree.add

#check GlobalResolutions.Kernel.CE.CochainDegree.sign
#print axioms GlobalResolutions.Kernel.CE.CochainDegree.sign

#check GlobalResolutions.Kernel.CE.weightSign_neg_one_twice
#print axioms GlobalResolutions.Kernel.CE.weightSign_neg_one_twice

#check GlobalResolutions.Kernel.CE.signedCup
#print axioms GlobalResolutions.Kernel.CE.signedCup

#check GlobalResolutions.Kernel.CE.reversedEval
#print axioms GlobalResolutions.Kernel.CE.reversedEval

#check GlobalResolutions.Kernel.CE.reversedEval_tmul
#print axioms GlobalResolutions.Kernel.CE.reversedEval_tmul

#check GlobalResolutions.Kernel.CE.signedCup_apply
#print axioms GlobalResolutions.Kernel.CE.signedCup_apply

#check GlobalResolutions.Kernel.CE.signedCup_mul
#print axioms GlobalResolutions.Kernel.CE.signedCup_mul

#check GlobalResolutions.Kernel.CE.preDifferential
#print axioms GlobalResolutions.Kernel.CE.preDifferential

#check GlobalResolutions.Kernel.CE.preDifferential_apply
#print axioms GlobalResolutions.Kernel.CE.preDifferential_apply

#check GlobalResolutions.Kernel.CE.CochainDegree.preDifferential
#print axioms GlobalResolutions.Kernel.CE.CochainDegree.preDifferential

#check GlobalResolutions.Kernel.CE.CochainDegree.preDifferential_eq
#print axioms GlobalResolutions.Kernel.CE.CochainDegree.preDifferential_eq

#check GlobalResolutions.Kernel.CE.HasWeightShift.preDifferential_sq
#print axioms GlobalResolutions.Kernel.CE.HasWeightShift.preDifferential_sq

#check GlobalResolutions.Kernel.CE.CochainDegree.cup
#print axioms GlobalResolutions.Kernel.CE.CochainDegree.cup

#check GlobalResolutions.Kernel.CE.CochainDegree.signedCup_eq
#print axioms GlobalResolutions.Kernel.CE.CochainDegree.signedCup_eq

#check GlobalResolutions.Kernel.CE.CoderivationLaw.preDifferential_cup
#print axioms GlobalResolutions.Kernel.CE.CoderivationLaw.preDifferential_cup

#check GlobalResolutions.Kernel.CE.cupBilinear
#print axioms GlobalResolutions.Kernel.CE.cupBilinear

#check GlobalResolutions.Kernel.CE.cupBilinear_apply
#print axioms GlobalResolutions.Kernel.CE.cupBilinear_apply

#check GlobalResolutions.Kernel.CE.signedCup_right_nested
#print axioms GlobalResolutions.Kernel.CE.signedCup_right_nested

#check GlobalResolutions.Kernel.CE.signedCup_left_nested
#print axioms GlobalResolutions.Kernel.CE.signedCup_left_nested

#check GlobalResolutions.Kernel.CE.cochainAction
#print axioms GlobalResolutions.Kernel.CE.cochainAction

#check GlobalResolutions.Kernel.CE.cochainAction_eq
#print axioms GlobalResolutions.Kernel.CE.cochainAction_eq

#check GlobalResolutions.Kernel.CE.cochainAction_comp
#print axioms GlobalResolutions.Kernel.CE.cochainAction_comp

#check GlobalResolutions.Kernel.CE.CochainDegree.action
#print axioms GlobalResolutions.Kernel.CE.CochainDegree.action

#check GlobalResolutions.Kernel.CE.CochainDegree.action_leibniz
#print axioms GlobalResolutions.Kernel.CE.CochainDegree.action_leibniz

#check GlobalResolutions.Kernel.CE.anchorEnd
#print axioms GlobalResolutions.Kernel.CE.anchorEnd

#check GlobalResolutions.Kernel.CE.anchorCochain
#print axioms GlobalResolutions.Kernel.CE.anchorCochain

#check GlobalResolutions.Kernel.CE.anchorCochain_leibniz
#print axioms GlobalResolutions.Kernel.CE.anchorCochain_leibniz

#check GlobalResolutions.Kernel.CE.anchorCochain_degree
#print axioms GlobalResolutions.Kernel.CE.anchorCochain_degree

#check GlobalResolutions.Kernel.CE.anchorCochain_one
#print axioms GlobalResolutions.Kernel.CE.anchorCochain_one

#check GlobalResolutions.Kernel.CE.anchorCochain_linearPart
#print axioms GlobalResolutions.Kernel.CE.anchorCochain_linearPart

#check GlobalResolutions.Kernel.CE.anchorCochain_symbol
#print axioms GlobalResolutions.Kernel.CE.anchorCochain_symbol

#check GlobalResolutions.Kernel.CE.anchorCochain_mul
#print axioms GlobalResolutions.Kernel.CE.anchorCochain_mul

#check GlobalResolutions.Kernel.CE.ceOperator
#print axioms GlobalResolutions.Kernel.CE.ceOperator

#check GlobalResolutions.Kernel.CE.ceOperator_apply
#print axioms GlobalResolutions.Kernel.CE.ceOperator_apply

#check GlobalResolutions.Kernel.CE.cochainCurvature
#print axioms GlobalResolutions.Kernel.CE.cochainCurvature

#check GlobalResolutions.Kernel.CE.CochainDegree.ceOperator
#print axioms GlobalResolutions.Kernel.CE.CochainDegree.ceOperator

#check GlobalResolutions.Kernel.CE.CochainDegree.ceOperator_eq
#print axioms GlobalResolutions.Kernel.CE.CochainDegree.ceOperator_eq

#check GlobalResolutions.Kernel.CE.CochainDegree.curvature
#print axioms GlobalResolutions.Kernel.CE.CochainDegree.curvature

#check GlobalResolutions.Kernel.CE.CochainDegree.curvature_eq
#print axioms GlobalResolutions.Kernel.CE.CochainDegree.curvature_eq

#check GlobalResolutions.Kernel.CE.CoderivationLaw.preDifferential_action
#print axioms GlobalResolutions.Kernel.CE.CoderivationLaw.preDifferential_action

#check GlobalResolutions.Kernel.CE.CoderivationLaw.ceOperator_sq
#print axioms GlobalResolutions.Kernel.CE.CoderivationLaw.ceOperator_sq

#check GlobalResolutions.Kernel.CE.functionCochain
#print axioms GlobalResolutions.Kernel.CE.functionCochain

#check GlobalResolutions.Kernel.CE.functionCochain_apply
#print axioms GlobalResolutions.Kernel.CE.functionCochain_apply

#check GlobalResolutions.Kernel.CE.functionCochain_degree
#print axioms GlobalResolutions.Kernel.CE.functionCochain_degree

#check GlobalResolutions.Kernel.CE.signedCup_function
#print axioms GlobalResolutions.Kernel.CE.signedCup_function

#check GlobalResolutions.Kernel.CE.CoderivationLaw.constantTerm_eq_zero
#print axioms GlobalResolutions.Kernel.CE.CoderivationLaw.constantTerm_eq_zero

#check GlobalResolutions.Kernel.CE.CoderivationLaw.ceOperator_function
#print axioms GlobalResolutions.Kernel.CE.CoderivationLaw.ceOperator_function

#check GlobalResolutions.Kernel.CE.CoderivationLaw.ceOperator_sq_function
#print axioms GlobalResolutions.Kernel.CE.CoderivationLaw.ceOperator_sq_function

#check GlobalResolutions.Kernel.CE.CoderivationLaw.sq_functions_iff
#print axioms GlobalResolutions.Kernel.CE.CoderivationLaw.sq_functions_iff

#check GlobalResolutions.Kernel.CE.CoderivationLaw.ceOperator_leibniz
#print axioms GlobalResolutions.Kernel.CE.CoderivationLaw.ceOperator_leibniz

#check GlobalResolutions.Kernel.CE.CoderivationLaw.ceOperator_leibniz_degree
#print axioms GlobalResolutions.Kernel.CE.CoderivationLaw.ceOperator_leibniz_degree

#check GlobalResolutions.Kernel.CE.CochainDegree.two_eq_zero
#print axioms GlobalResolutions.Kernel.CE.CochainDegree.two_eq_zero

#check GlobalResolutions.Kernel.CE.anchorCochain_other
#print axioms GlobalResolutions.Kernel.CE.anchorCochain_other

#check GlobalResolutions.Kernel.CE.anchor_square_linearPart
#print axioms GlobalResolutions.Kernel.CE.anchor_square_linearPart

#check GlobalResolutions.Kernel.CE.anchor_square_pair
#print axioms GlobalResolutions.Kernel.CE.anchor_square_pair

#check GlobalResolutions.Kernel.CE.BracketLaw.curvature_unary
#print axioms GlobalResolutions.Kernel.CE.BracketLaw.curvature_unary

#check GlobalResolutions.Kernel.CE.BracketLaw.curvature_binary
#print axioms GlobalResolutions.Kernel.CE.BracketLaw.curvature_binary

#check GlobalResolutions.Kernel.CE.BracketLaw.curvature_eq_zero_iff
#print axioms GlobalResolutions.Kernel.CE.BracketLaw.curvature_eq_zero_iff

#check GlobalResolutions.Kernel.CE.anchorEnd_of_zero
#print axioms GlobalResolutions.Kernel.CE.anchorEnd_of_zero

#check GlobalResolutions.Kernel.CE.anchorEnd_of_pos
#print axioms GlobalResolutions.Kernel.CE.anchorEnd_of_pos

#check GlobalResolutions.Kernel.CE.BracketLaw.anchor_bracket_iff
#print axioms GlobalResolutions.Kernel.CE.BracketLaw.anchor_bracket_iff

#check GlobalResolutions.Kernel.CE.BracketLaw.anchor_higher
#print axioms GlobalResolutions.Kernel.CE.BracketLaw.anchor_higher

#check GlobalResolutions.Kernel.CE.AnchorIdentities
#print axioms GlobalResolutions.Kernel.CE.AnchorIdentities

#check GlobalResolutions.Kernel.CE.BracketLaw.anchor_curvature_iff
#print axioms GlobalResolutions.Kernel.CE.BracketLaw.anchor_curvature_iff

#check GlobalResolutions.Kernel.CE.BracketLaw.anchor_functions_iff
#print axioms GlobalResolutions.Kernel.CE.BracketLaw.anchor_functions_iff

#check GlobalResolutions.Kernel.CE.BracketLaw.ceOperator_square
#print axioms GlobalResolutions.Kernel.CE.BracketLaw.ceOperator_square

#check GlobalResolutions.Kernel.CE.BracketLaw.ceOperator_coeff
#print axioms GlobalResolutions.Kernel.CE.BracketLaw.ceOperator_coeff

#check GlobalResolutions.Kernel.CE.BracketLaw.ceOperator_derivation
#print axioms GlobalResolutions.Kernel.CE.BracketLaw.ceOperator_derivation

#check GlobalResolutions.Kernel.CE.BracketLaw.ceOperator_sq_zero
#print axioms GlobalResolutions.Kernel.CE.BracketLaw.ceOperator_sq_zero

#check GlobalResolutions.Kernel.CE.CochainDegree.eq_function
#print axioms GlobalResolutions.Kernel.CE.CochainDegree.eq_function

#check GlobalResolutions.Kernel.CE.realPairing_coeff
#print axioms GlobalResolutions.Kernel.CE.realPairing_coeff

#check GlobalResolutions.Kernel.CE.BracketLaw.anchor_coeff_iff
#print axioms GlobalResolutions.Kernel.CE.BracketLaw.anchor_coeff_iff

#check GlobalResolutions.Kernel.Bar.ChartSmooth.edge_family
#print axioms GlobalResolutions.Kernel.Bar.ChartSmooth.edge_family

#check GlobalResolutions.HigherCoherence.Prisms.coherence
#print axioms GlobalResolutions.HigherCoherence.Prisms.coherence

#check HolFol.LInfAlgebroidCat.IsWeakEquiv.exists_homotopyInverse
#print axioms HolFol.LInfAlgebroidCat.IsWeakEquiv.exists_homotopyInverse

#check HolFol.LInfAlgebroidCat.WeaklyEquivalent.exists_homotopyEquiv
#print axioms HolFol.LInfAlgebroidCat.WeaklyEquivalent.exists_homotopyEquiv

#check GlobalResolutions.isQuasiEquivalence_cePull
#print axioms GlobalResolutions.isQuasiEquivalence_cePull

#check GlobalResolutions.isQuasiEquivalence_cePull_isRegular
#print axioms GlobalResolutions.isQuasiEquivalence_cePull_isRegular

#check GlobalResolutions.isQuasiEquivalence_of_isResolution
#print axioms GlobalResolutions.isQuasiEquivalence_of_isResolution

#check GlobalResolutions.SheafRep.isQuasiEquivalence_pullback
#print axioms GlobalResolutions.SheafRep.isQuasiEquivalence_pullback

#check GlobalResolutions.SheafRep.isQuasiEquivalence_pullback_regular
#print axioms GlobalResolutions.SheafRep.isQuasiEquivalence_pullback_regular

#check GlobalResolutions.SheafRep.homotopyEquivalences_pullback
#print axioms GlobalResolutions.SheafRep.homotopyEquivalences_pullback

#check GlobalResolutions.RepSh.homComplexIso
#print axioms GlobalResolutions.RepSh.homComplexIso

#check GlobalResolutions.RepSh.isQuasiEquivalence_pullback
#print axioms GlobalResolutions.RepSh.isQuasiEquivalence_pullback

#check GlobalResolutions.RepSh.isQuasiEquivalence_pullback_regular
#print axioms GlobalResolutions.RepSh.isQuasiEquivalence_pullback_regular

#check GlobalResolutions.integrationFunctor
#print axioms GlobalResolutions.integrationFunctor

#check GlobalResolutions.integration_isSheaf
#print axioms GlobalResolutions.integration_isSheaf

#check GlobalResolutions.integrationIso
#print axioms GlobalResolutions.integrationIso

#check GlobalResolutions.simplicialIntegration
#print axioms GlobalResolutions.simplicialIntegration

#check GlobalResolutions.geometricIntegration
#print axioms GlobalResolutions.geometricIntegration

#check GlobalResolutions.geometricIntegration_value_map
#print axioms GlobalResolutions.geometricIntegration_value_map

#check GlobalResolutions.geometricIntegration_sheafMappingEquiv
#print axioms GlobalResolutions.geometricIntegration_sheafMappingEquiv

#check GlobalResolutions.geometricIntegration_value_constant
#print axioms GlobalResolutions.geometricIntegration_value_constant

#check GlobalResolutions.SimplicialPresheaf.sheafMappingIso
#print axioms GlobalResolutions.SimplicialPresheaf.sheafMappingIso

#check GlobalResolutions.SimplicialPresheaf.sheafMappingEquiv_compose
#print axioms GlobalResolutions.SimplicialPresheaf.sheafMappingEquiv_compose

#check GlobalResolutions.exists_homotopyInverse_integrationMap
#print axioms GlobalResolutions.exists_homotopyInverse_integrationMap

#check GlobalResolutions.isHomotopyEquivOver_integrationMap_of_isGeometricResolution
#print axioms GlobalResolutions.isHomotopyEquivOver_integrationMap_of_isGeometricResolution

#check GlobalResolutions.isQuasiEquivalence_pullback_integrationMap
#print axioms GlobalResolutions.isQuasiEquivalence_pullback_integrationMap

#check GlobalResolutions.isQuasiEquivalence_pullback_integrationMap_of_isGeometricResolution
#print axioms GlobalResolutions.isQuasiEquivalence_pullback_integrationMap_of_isGeometricResolution

#check GlobalResolutions.SingularFoliation.isQuasiEquivalence_pullback_integrationMap
#print axioms GlobalResolutions.SingularFoliation.isQuasiEquivalence_pullback_integrationMap

#check GlobalResolutions.exists_separatesTangents
#print axioms GlobalResolutions.exists_separatesTangents

#check GlobalResolutions.integrationTangentIso
#print axioms GlobalResolutions.integrationTangentIso

#check GlobalResolutions.integrationConstantIso
#print axioms GlobalResolutions.integrationConstantIso

#check GlobalResolutions.exists_strict_not_fibration
#print axioms GlobalResolutions.exists_strict_not_fibration

#check GlobalResolutions.RealLine.bijective_smul_ddx
#print axioms GlobalResolutions.RealLine.bijective_smul_ddx

#check GlobalResolutions.RealLine.exists_unpointedCylinder
#print axioms GlobalResolutions.RealLine.exists_unpointedCylinder

#check GlobalResolutions.RealLine.exists_joinedByUnpointedCylinder_and_not_homotopic
#print axioms GlobalResolutions.RealLine.exists_joinedByUnpointedCylinder_and_not_homotopic

#check GlobalResolutions.SimplicialPresheaf.isLocalFibration_iff_fibration_stalk
#print axioms GlobalResolutions.SimplicialPresheaf.isLocalFibration_iff_fibration_stalk

#check GlobalResolutions.SimplicialPresheaf.isLocalFibration_iff_isLocallySurjective
#print axioms GlobalResolutions.SimplicialPresheaf.isLocalFibration_iff_isLocallySurjective

#check GlobalResolutions.not_isLocalFibration_replacement
#print axioms GlobalResolutions.not_isLocalFibration_replacement

#check GlobalResolutions.exists_isConnectiveFibration_not_isLocalFibration
#print axioms GlobalResolutions.exists_isConnectiveFibration_not_isLocalFibration

#check GlobalResolutions.Kernel.Bar.TestOpen.isConservativeFamilyOfPoints_germPoint
#print axioms GlobalResolutions.Kernel.Bar.TestOpen.isConservativeFamilyOfPoints_germPoint

#check GlobalResolutions.Kernel.Bar.TestOpen.epi_iff_exists_local_lift
#print axioms GlobalResolutions.Kernel.Bar.TestOpen.epi_iff_exists_local_lift

#check GlobalResolutions.SimplicialSheaf.isColimitStalkCocone
#print axioms GlobalResolutions.SimplicialSheaf.isColimitStalkCocone

#check GlobalResolutions.SimplicialSheaf.isLimitMatchingCone
#print axioms GlobalResolutions.SimplicialSheaf.isLimitMatchingCone

#check GlobalResolutions.SimplicialSheaf.exists_finCategory_matching_iso_lim
#print axioms GlobalResolutions.SimplicialSheaf.exists_finCategory_matching_iso_lim

#check GlobalResolutions.SimplicialSheaf.bijective_matchingFiber
#print axioms GlobalResolutions.SimplicialSheaf.bijective_matchingFiber

#check GlobalResolutions.SimplicialSheaf.cotensorStalkIso
#print axioms GlobalResolutions.SimplicialSheaf.cotensorStalkIso

#check GlobalResolutions.SimplicialSheaf.exStalkIso
#print axioms GlobalResolutions.SimplicialSheaf.exStalkIso

#check GlobalResolutions.SimplicialSheaf.local_lifting_tfae
#print axioms GlobalResolutions.SimplicialSheaf.local_lifting_tfae

#check GlobalResolutions.SimplicialSheaf.isLocalFibration_iff_epi_relativeHornMap
#print axioms GlobalResolutions.SimplicialSheaf.isLocalFibration_iff_epi_relativeHornMap

#check GlobalResolutions.SimplicialSheaf.isLocallyKan_iff_epi_hornMap
#print axioms GlobalResolutions.SimplicialSheaf.isLocallyKan_iff_epi_hornMap

#check GlobalResolutions.SimplicialSheaf.isLocalFibration_iff_sections
#print axioms GlobalResolutions.SimplicialSheaf.isLocalFibration_iff_sections

#check GlobalResolutions.SimplicialSheaf.isPullback_iff_stalk
#print axioms GlobalResolutions.SimplicialSheaf.isPullback_iff_stalk

#check GlobalResolutions.SimplicialSheaf.isLocalFibration_pullbackObjObj_π
#print axioms GlobalResolutions.SimplicialSheaf.isLocalFibration_pullbackObjObj_π

#check GlobalResolutions.SimplicialSheaf.sectionwiseStalkIso
#print axioms GlobalResolutions.SimplicialSheaf.sectionwiseStalkIso

#check GlobalResolutions.SimplicialSheaf.productHomEquiv_apply
#print axioms GlobalResolutions.SimplicialSheaf.productHomEquiv_apply

#check GlobalResolutions.SimplicialSheaf.nonempty_homotopy_stalk
#print axioms GlobalResolutions.SimplicialSheaf.nonempty_homotopy_stalk

#check GlobalResolutions.SimplicialPresheaf.nonempty_homotopy_stalk
#print axioms GlobalResolutions.SimplicialPresheaf.nonempty_homotopy_stalk

#check GlobalResolutions.SimplicialPresheaf.bijective_toSheafProduct_comp
#print axioms GlobalResolutions.SimplicialPresheaf.bijective_toSheafProduct_comp

#check GlobalResolutions.SimplicialPresheaf.mappingIsoSheafProduct
#print axioms GlobalResolutions.SimplicialPresheaf.mappingIsoSheafProduct

#check GlobalResolutions.SimplicialPresheaf.sheafMappingIsoProduct
#print axioms GlobalResolutions.SimplicialPresheaf.sheafMappingIsoProduct

#check GlobalResolutions.CategoryOfFibrantObjects.exists_factorization
#print axioms GlobalResolutions.CategoryOfFibrantObjects.exists_factorization

#check GlobalResolutions.CategoryOfFibrantObjects.of_functors
#print axioms GlobalResolutions.CategoryOfFibrantObjects.of_functors

#check GlobalResolutions.CategoryOfFibrantObjects.weakEquivalence_of_isPullback
#print axioms GlobalResolutions.CategoryOfFibrantObjects.weakEquivalence_of_isPullback

#check GlobalResolutions.FibrantSlice.categoryOfFibrantObjects
#print axioms GlobalResolutions.FibrantSlice.categoryOfFibrantObjects

#check GlobalResolutions.PathMap.isGood_verticalPathObject
#print axioms GlobalResolutions.PathMap.isGood_verticalPathObject

#check GlobalResolutions.mappingPathFunctor.weakEquivalence_map_iff
#print axioms GlobalResolutions.mappingPathFunctor.weakEquivalence_map_iff

#check GlobalResolutions.mappingPathFunctor.le_inverseImage_comp
#print axioms GlobalResolutions.mappingPathFunctor.le_inverseImage_comp

#check GlobalResolutions.FibrantSlice.isLocalizedEquivalence
#print axioms GlobalResolutions.FibrantSlice.isLocalizedEquivalence

#check GlobalResolutions.FibrantSlice.isInfinityLocalization_comp_iff
#print axioms GlobalResolutions.FibrantSlice.isInfinityLocalization_comp_iff

#check GlobalResolutions.FibrantSlice.exists_isMarkedHomotopyEquivalence
#print axioms GlobalResolutions.FibrantSlice.exists_isMarkedHomotopyEquivalence

#check GlobalResolutions.WeakHomotopy.isWeakHomotopyEquivalence_iff_isHomotopyEquivalence
#print axioms GlobalResolutions.WeakHomotopy.isWeakHomotopyEquivalence_iff_isHomotopyEquivalence

#check GlobalResolutions.WeakHomotopy.rlp_monomorphisms_iff_of_kanComplex
#print axioms GlobalResolutions.WeakHomotopy.rlp_monomorphisms_iff_of_kanComplex

#check GlobalResolutions.WeakHomotopy.relative_cotensor_rule
#print axioms GlobalResolutions.WeakHomotopy.relative_cotensor_rule

#check GlobalResolutions.WeakHomotopy.categoryOfFibrantObjects
#print axioms GlobalResolutions.WeakHomotopy.categoryOfFibrantObjects

#check GlobalResolutions.WeakHomotopy.isGood_verticalPathObject
#print axioms GlobalResolutions.WeakHomotopy.isGood_verticalPathObject

#check GlobalResolutions.WeakHomotopy.exists_isEmpty_mappingPathFunctor_iso
#print axioms GlobalResolutions.WeakHomotopy.exists_isEmpty_mappingPathFunctor_iso

#check GlobalResolutions.WeakHomotopy.IsDetectedBy.categoryOfFibrantObjects
#print axioms GlobalResolutions.WeakHomotopy.IsDetectedBy.categoryOfFibrantObjects

#check GlobalResolutions.WeakHomotopy.IsDetectedBy.isGood_verticalPathObject
#print axioms GlobalResolutions.WeakHomotopy.IsDetectedBy.isGood_verticalPathObject

#check GlobalResolutions.KanEx.exists_horn_filler
#print axioms GlobalResolutions.KanEx.exists_horn_filler

#check GlobalResolutions.KanEx.strongAnodyneExtensions_toEx
#print axioms GlobalResolutions.KanEx.strongAnodyneExtensions_toEx

#check GlobalResolutions.KanEx.kanComplex_exInfty
#print axioms GlobalResolutions.KanEx.kanComplex_exInfty

#check GlobalResolutions.KanEx.anodyneExtensions_toExInfty
#print axioms GlobalResolutions.KanEx.anodyneExtensions_toExInfty

#check GlobalResolutions.KanEx.preservesFiniteLimits_exInfty
#print axioms GlobalResolutions.KanEx.preservesFiniteLimits_exInfty

#check GlobalResolutions.KanEx.preservesFilteredColimits_exInfty
#print axioms GlobalResolutions.KanEx.preservesFilteredColimits_exInfty

#check GlobalResolutions.KanEx.toExInfty_app_zero_bijective
#print axioms GlobalResolutions.KanEx.toExInfty_app_zero_bijective

#check GlobalResolutions.KanEx.isIso_toExInfty_of_isConstant
#print axioms GlobalResolutions.KanEx.isIso_toExInfty_of_isConstant

#check GlobalResolutions.KanEx.exInftyHomotopy
#print axioms GlobalResolutions.KanEx.exInftyHomotopy

#check GlobalResolutions.KanEx.isHomotopyEquivalence_exInfty_map
#print axioms GlobalResolutions.KanEx.isHomotopyEquivalence_exInfty_map

#check GlobalResolutions.KanEx.isWeakHomotopyEquivalence_toExInfty
#print axioms GlobalResolutions.KanEx.isWeakHomotopyEquivalence_toExInfty

#check GlobalResolutions.KanEx.isWeakHomotopyEquivalence_exInfty_map_iff
#print axioms GlobalResolutions.KanEx.isWeakHomotopyEquivalence_exInfty_map_iff

#check GlobalResolutions.KanEx.isWeakHomotopyEquivalence_iff_isHomotopyEquivalence_exInfty_map
#print axioms GlobalResolutions.KanEx.isWeakHomotopyEquivalence_iff_isHomotopyEquivalence_exInfty_map

#check GlobalResolutions.SimplicialAction.functor
#print axioms GlobalResolutions.SimplicialAction.functor

#check GlobalResolutions.SimplicialAction.isQuasiEquivalence_pullback
#print axioms GlobalResolutions.SimplicialAction.isQuasiEquivalence_pullback

#check GlobalResolutions.SimplicialAction.isQuasiEquivalence_pullback_regular
#print axioms GlobalResolutions.SimplicialAction.isQuasiEquivalence_pullback_regular

#check GlobalResolutions.Raw.higherPrisms
#print axioms GlobalResolutions.Raw.higherPrisms

#check GlobalResolutions.HigherNaturality.coherence
#print axioms GlobalResolutions.HigherNaturality.coherence

#check GlobalResolutions.HigherNaturality.edge_inverse
#print axioms GlobalResolutions.HigherNaturality.edge_inverse

#check GlobalResolutions.HigherNaturality.edge_inverse_closed
#print axioms GlobalResolutions.HigherNaturality.edge_inverse_closed
#check GlobalResolutions.Kernel.CE.existsUnique_homologicalBrackets_partAnchor
#print axioms GlobalResolutions.Kernel.CE.existsUnique_homologicalBrackets_partAnchor
#check GlobalResolutions.Kernel.CE.existsUnique_taylorMaps_eq
#print axioms GlobalResolutions.Kernel.CE.existsUnique_taylorMaps_eq
#check GlobalResolutions.Kernel.CE.strictHomLawEquiv
#print axioms GlobalResolutions.Kernel.CE.strictHomLawEquiv
#check GlobalResolutions.Kernel.CE.HomologicalAlgebroid.connectiveEquivalence
#print axioms GlobalResolutions.Kernel.CE.HomologicalAlgebroid.connectiveEquivalence
#check GlobalResolutions.Kernel.CE.StrictHomologicalAlgebroid.strictEquivalence
#print axioms GlobalResolutions.Kernel.CE.StrictHomologicalAlgebroid.strictEquivalence
#check GlobalResolutions.Kernel.CE.algebroidLaw_signedBrackets
#print axioms GlobalResolutions.Kernel.CE.algebroidLaw_signedBrackets
#check GlobalResolutions.Kernel.CE.suspension_signedBrackets
#print axioms GlobalResolutions.Kernel.CE.suspension_signedBrackets
#check GlobalResolutions.Kernel.CE.suspension_differential_signedBrackets
#print axioms GlobalResolutions.Kernel.CE.suspension_differential_signedBrackets
#check GlobalResolutions.Kernel.CE.algebroidHomLaw_signedTaylorMaps
#print axioms GlobalResolutions.Kernel.CE.algebroidHomLaw_signedTaylorMaps
#check GlobalResolutions.Kernel.CE.suspension_signedTaylorMaps
#print axioms GlobalResolutions.Kernel.CE.suspension_signedTaylorMaps
#check GlobalResolutions.Kernel.CE.coalgebraMap_signedTaylorMaps
#print axioms GlobalResolutions.Kernel.CE.coalgebraMap_signedTaylorMaps
#check GlobalResolutions.Kernel.CE.signedTaylorMaps_eq_zero_iff
#print axioms GlobalResolutions.Kernel.CE.signedTaylorMaps_eq_zero_iff
