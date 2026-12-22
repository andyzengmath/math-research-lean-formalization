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

#check GlobalResolutions.Kernel.Bar.ChartSmooth.edge_family
#print axioms GlobalResolutions.Kernel.Bar.ChartSmooth.edge_family

#check GlobalResolutions.HigherCoherence.Prisms.coherence
#print axioms GlobalResolutions.HigherCoherence.Prisms.coherence

#check GlobalResolutions.HigherCoherence.Prisms.edge_inverse
#print axioms GlobalResolutions.HigherCoherence.Prisms.edge_inverse
