# Normal models and resolutions in Lean 4

This package proves the results of Qingyun Zeng's paper *Normal models and geometric resolutions of
smooth singular foliations* over a chart of the parameter manifold: Euler homogenization, the
realization of homogeneous normal models, their Lie ∞-algebroids, the resolution of quadratic-orbit
families with its dg Lie algebroid, and the examples. For vector bundles over finite-dimensional
σ-compact Hausdorff manifolds the package also constructs the dg Lie algebroid of a quadratic-orbit
family and proves its uniqueness. If the forms have rank at least `n - 1` at every parameter, where
`n` is the rank of the bundle, it proves the exactness and the universal property of this dg Lie
algebroid, and it determines the groups Tor and the projective dimension of the foliation. The
package uses Lean 4.37.1 and mathlib v4.37.1. Run the following commands in this directory.

```sh
lake exe cache get
lake build
```

[Resolution.lean](Resolution.lean) imports the library. It uses two other packages of this
repository. [submersion](../submersion/README.md) supplies the relative Borel lemma, the
division by flat functions and a lemma on smooth dependence on parameters.
[holFol](../hol-fol/README.md) supplies `L∞`-algebroids, the transfer of their structures
and the spaces of their morphisms.

## Main theorem index

The declarations are in the `Resolution` namespace. The numbers are those of the paper. The first
table lists its theorems, propositions and corollaries, and the definitions, lemmas and remarks that
are stated in Lean; the second one lists the examples. Theorems I, II and III of the introduction
have no rows of their own. Theorem I is contained in Theorems 4.3, 6.4, 6.8 and 7.2 and Corollary
6.5, and Theorem II is Theorem 3.1. Theorem III is contained in Theorem 9.1 and Proposition 9.3 over
a vector bundle. Theorem A.1 is proved over every finite-dimensional smooth manifold without
boundary, and the second part of Lemma 2.3 for graded locally free modules over a finite-dimensional
σ-compact Hausdorff manifold. The first question in Remark 8.2 has a positive answer for two
resolutions over one chart, on one tube and with the same normal coordinates. The comparison across
different Euler tubes is open.

| Manuscript | Lean |
| --- | --- |
| Definition 2.1, geometric resolutions by vector bundles, for modules of vector fields on an open subset of a normed space | [IsGeometricResolution](Resolution/Perfection/Bundles.lean) |
| Definition 2.1, local perfection, for the smooth image of a polynomial matrix | [LocallyPerfect](Resolution/Perfection/Basic.lean) |
| Lemma 2.2, change of the generators in a finite resolution | [exists_resolution_kernel, exists_resolution_kernel_smooth](Resolution/Stalks/SheafOfModules.lean), [IsLocallyFreeResolution.exists_kernel, IsFreeResolution.exists_kernel, IsFreeResolution.exists_extension](Resolution/Stalks/Presentation.lean), [Resolvable.exists_kernel, Resolvable.of_mul_eq](Resolution/Perfection/Syzygies.lean), [isFiniteFree_hasFiniteResolutionOfLength_ker](Resolution/Algebra/Schanuel.lean) |
| Lemma 2.3, the normal Taylor map | [taylor_surjective, taylorEquivTube, taylorSlotsEquiv, GradedComplex.SheafExact.exact_completion, GradedComplex.exact_completion_of_summands](Resolution/Analysis/Taylor.lean) |
| Lemma 2.3, completed complexes of graded locally free modules | [GradedSheaf.exact_completion_of_complex, GradedBundle.exact_onSeries_of_complex, GradedBundle.isLocallyFree](Resolution/Analysis/GradedBundles.lean), [SectionSheaf.SheafExact.exact](Resolution/Analysis/SectionSheaf.lean), [GradedBundle.sheafExact_ofMatrix_iff, GradedBundle.exact_onSeries_ofMatrix_iff](Resolution/Analysis/GradedFree.lean) |
| Theorem 3.1, Euler homogenization | [euler_homogenization](Resolution/Euler/Homogenization.lean), [exists_polynomial_coefficients](Resolution/Euler/Polynomial.lean), [exists_homogeneous_anchor](Resolution/Euler/Anchor.lean) |
| Lemma 3.2, flat gauge transformations and uniqueness of flat solutions | [exists_flat_gauge, exists_flat_gauge_tube, exists_flat_gauge_of_isCompact, exists_flat_gauge_of_starConvex, eq_zero_of_fderiv_euler_eq_mulVec_tube, eq_zero_of_fderiv_euler_eq_mulVec, eq_zero_of_smul_derivWithin_eq_mulVec](Resolution/Euler/FlatGauge.lean), [exists_flat_solution](Resolution/Euler/FlatSolutions.lean) |
| Lemma 3.3, coarse normal form of the Euler equation | [exists_coarse_normal_form](Resolution/Euler/NormalForm.lean), [exists_normal_form_of_residue_blocks](Resolution/Euler/BlockForm.lean), [exists_residue_blocks](Resolution/Euler/ResidueBlocks.lean) |
| Corollary 3.4, spectrum of the Euler field | [euler_residue_spectrum](Resolution/Euler/Spectrum.lean) |
| Corollary 3.5, prescribed weights | [prescribed_euler_weights](Resolution/Euler/Spectrum.lean) |
| Corollary 3.5 for equal weights, the Taylor parts | [eventually_sum_smul_eq_taylorPart, eventually_sum_smul_eq_sum_smul, prescribed_equal_euler_weights, taylorPart_fst, taylorPart_snd](Resolution/Euler/TaylorParts.lean) |
| Section 4.1, the sheaf `𝒫` of polynomials in the normal variables and its stalks | [polySheafStalkIso, GradedComplex.polynomialExact_iff_exact_polySheafStalkMap](Resolution/Stalks/Sheaf.lean), [existsUnique_polyGerm_lift, mem_polyImageAt_iff, toPolyGerm_mem_polyImageAt_iff, GradedComplex.polynomialExact_iff_stalkExact](Resolution/Stalks/Basic.lean) |
| Definition 4.1, the hypothesis (H-real) | [HReal](Resolution/Basic.lean), [hreal_iff](Resolution/Algebra/Families.lean) |
| Proposition 4.2, uniform degree bound for kernels | [exists_kernel_weight_le](Resolution/Algebra/FiniteTest.lean) |
| Theorem 4.3, relative graded resolution | [relative_graded_resolution](Resolution/Main.lean), [GradedComplex.hreal](Resolution/Relative.lean) |
| Corollary 4.4, finite test for (H-real) | [exists_hreal_of_forall_le](Resolution/Algebra/FiniteTest.lean) |
| Lemma 5.1, homogeneous generators of modules with weights | [weighted_euler_homogenization, exists_homogeneous_matrix](Resolution/Euler/Weighted.lean) |
| Proposition 5.2, homogeneous smooth resolutions | [exists_homogeneous_resolution](Resolution/Perfection/Homogeneous.lean) |
| Theorem 5.3, perfection and realization | [GradedComplex.locallyPerfect_tfae, GradedComplex.torIndependent_of_smoothExact](Resolution/Perfection/Main.lean), [GradedComplex.stalk_torIndependent_of_locallyPerfect, GradedComplex.locallyPerfect_iff_stalk, GradedComplex.locallyPerfect_iff_stalk_ball](Resolution/Stalks/Main.lean) |
| Lemma 6.1, values of smooth cycles at a point | [FreeComplex.FibreExact.germEval_mem_range, FreeComplex.eq_zero_of_last_mulVec_eq_zero](Resolution/Analysis/PointValues.lean) |
| Lemma 6.2, radial generalized inverse | [exists_isRadialInverse, isRadialInverse_radialInverse, eq_zero_and_isRadialInverse_zero](Resolution/Analysis/RadialInverse.lean) |
| Lemma 6.3, normally flat right-hand sides | [IsRadialInverse.exists_normallyFlat_solution](Resolution/Analysis/RadialInverse.lean) |
| Theorem 6.4, constant internal ranks | [GradedComplex.smoothExact_of_rank, GradedComplex.smoothExact_term](Resolution/Realization.lean) |
| Corollary 6.5, local freeness off the zero section | [GradedComplex.smoothExact_of_puncturedFree](Resolution/Freeness.lean) |
| Corollary 6.6, constant rank of the anchor | [GradedComplex.smoothExact_of_anchor](Resolution/Freeness.lean) |
| Proposition 6.7, the upper resolving degrees | [GradedComplex.smoothExact_upper](Resolution/Freeness.lean), [GradedComplex.constantSphereRank_upper, GradedComplex.isZero_tor_upper, isZero_tor_of_hreal](Resolution/Perfection/Upper.lean), [stalk_isZero_tor_of_hreal](Resolution/Stalks/Main.lean) |
| Remark after Proposition 6.7, the kernel of the realization map | [kerStalkComparisonEquiv, stalkComparison_injective_iff](Resolution/Stalks/Main.lean) |
| Theorem 6.8, normal codimension at most two | [puncturedFree_of_le_two](Resolution/Freeness.lean), [normal_model_realization](Resolution/Main.lean) |
| Corollary 6.11, resolution of Euler-invariant modules | [euler_realization, euler_projectiveDimensionLE](Resolution/Euler/Anchor.lean), [InvolutiveAt.eulerInvariantAt](Resolution/Euler/Basic.lean), [GradedComplex.StartsWith.exists_homogeneous_structure](Resolution/Higher/Main.lean) |
| Corollary 6.12, Euler-invariant modules at a point | [euler_point_resolution](Resolution/Euler/Point.lean) |
| Lemma 6.13, lifting neighborhoods | [exists_seminorm_lift](Resolution/Analysis/OpenMapping.lean) |
| Theorem 6.14, realization from an annulus | [annular_realization](Resolution/Analysis/Annular.lean) |
| Lemma 7.1, a regular pair of maximal minors | [mem_range_of_regular_minors, mem_range_smoothOn_of_regular_minors, mem_range_contMDiffMap_of_regular_minors](Resolution/Monics/RegularPair.lean) |
| Theorem 7.2, normal codimension at most three | [GradedComplex.smoothExact](Resolution/Realization.lean), [normal_model_realization](Resolution/Main.lean), [stalk_realization_of_hreal](Resolution/Stalks/Main.lean) |
| The text after Theorem 7.2, higher structures on the short resolution | [GradedComplex.StartsWith.exists_homogeneous_structure](Resolution/Higher/Main.lean), [FreeComplex.q_eq_zero_of_length_lt](Resolution/Higher/Complex.lean) |
| Proposition 8.1, homogeneous higher structure | [GradedComplex.exists_homogeneous_structure, GradedComplex.universal_structure](Resolution/Higher/Main.lean) |
| The proof of Proposition 8.1, obstructions | [jacobi_iff_commutator_eq_obstruction, obstruction_closed, hasWeight_obstructionOperation, FreeComplex.commutator_weightProj_eq_obstruction](Resolution/Higher/Obstructions.lean) |
| Section 8, projections of operations to the weights | [weightProj_weightProj_self, weightProj_weightProj_of_ne](Resolution/Higher/Projection.lean), [FreeComplex.coeff_weightProj_nary, FreeComplex.finsum_weightProj, FreeComplex.commutator_coder_weightProj, FreeComplex.weightProj_root](Resolution/Higher/Slots.lean), [GradedComplex.nary_weightProjOn, GradedComplex.finsum_weightProjOn, GradedComplex.weightProjOn_differential, GradedComplex.root_nary_weightProjOn](Resolution/Higher/SmoothProjection.lean) |
| Section 8, Taylor identities | [taylorComponent_mul, taylorComponent_directional_normal, taylorComponent_directional_parameter](Resolution/Higher/TaylorParts.lean) |
| Section 8, total Euler field | [FreeComplex.totalEulerField_nary, FreeComplex.hasWeight_iff_totalEulerField, GradedComplex.hasWeight_iff_commute, GradedComplex.isWeightZero_iff_totalEulerField](Resolution/Higher/EulerField.lean), [GradedComplex.totalEulerFieldOn_nary, GradedComplex.hasWeight_on_iff_totalEulerFieldOn, GradedComplex.hasWeight_on_iff_commute, GradedComplex.isWeightZeroOn_iff_totalEulerFieldOn](Resolution/Higher/SmoothEulerField.lean) |
| Remark 8.2, comparisons of weight zero on one tube | [GradedComplex.exists_weightZero_hom, GradedComplex.weightZeroHomotopic_of_isWeightZero, GradedComplex.isContractibleKan_weightZeroMaps, GradedComplex.exists_weightZero_equivalence, GradedComplex.exists_isWeightZero_homotopic](Resolution/Higher/Comparison.lean) |
| Remark 8.2 over the smooth functions on an open set | [GradedComplex.IsHomogeneousStructureOn.exists_weightZero_hom, GradedComplex.IsHomogeneousStructureOn.weightZeroHomotopic_of_isWeightZeroOn, GradedComplex.IsHomogeneousStructureOn.isContractibleKan_weightZeroMaps, GradedComplex.IsHomogeneousStructureOn.exists_weightZero_equivalence, GradedComplex.IsHomogeneousStructureOn.exists_isWeightZeroOn_homotopic](Resolution/Higher/SmoothComparison.lean) |
| Corollary 8.3, linear weights | [GradedComplex.exists_strictDGLieAlgebroid](Resolution/Higher/Main.lean) |
| Theorem 9.1, quadratic-orbit families | [quadratic_orbit_resolution, quadratic_tor, quadratic_projectiveDimension](Resolution/Quadratic/Main.lean), [quadratic_isGeometricResolution](Resolution/Quadratic/Geometric.lean) |
| Theorem 9.1, the Hilbert series in the proof | [quadraticComplex_hilbertSeries, quadraticComplex_hilbert_eq](Resolution/Quadratic/Hilbert.lean) |
| Theorem 9.1 over a vector bundle | [FibreForm.exact_on, FibreForm.hreal, FibreForm.exists_mem_foliation](Resolution/Bundle/Sheaf.lean), [FibreForm.foliation_eq_span, FibreForm.finite_foliation, FibreForm.lie_mem_foliation, FibreForm.tor_foliation, FibreForm.isZero_tor_foliation, FibreForm.projectiveDimension_foliation](Resolution/Bundle/Tor.lean), [FibreForm.projectiveDimension_foliationStalk_zero](Resolution/Bundle/Stalk.lean), [FibreForm.tor_foliationStalk, FibreForm.isZero_tor_foliationStalk](Resolution/Bundle/StalkTor.lean) |
| Remark 9.2, the module of all tangent fields | [quadraticHomologyEquiv, mem_quadraticModule_iff, quadraticModule_eq_quadraticTangentModule_tfae](Resolution/Quadratic/Kernel.lean) |
| Remark 9.2, the quotient by the foliation and the Schur complement | [quadraticSchurEquiv, quadraticSchurFrameEquiv, exists_frame_det_ne_zero, quadraticModule_eq_and_subsingleton, isSMulRegular_schurComplement_iff, quadraticDegenerateFrameEquiv](Resolution/Quadratic/Schur.lean) |
| Proposition 9.3, exterior dg model | [existsUnique_isQuadraticModel, IsQuadraticModel.exact](Resolution/Quadratic/Calculus.lean), [QuadraticData.algebroid](Resolution/Quadratic/Identities.lean), [QuadraticData.changeFrame_bracket](Resolution/Quadratic/Frames.lean), [IsQuadraticModel.mem_range_anchor, IsQuadraticModel.universal](Resolution/Quadratic/Universal.lean) |
| Proposition 9.3 over an open subset of the tube | [existsUnique_isQuadraticModelOn, IsQuadraticModelOn.exact, IsQuadraticModelOn.mem_range_anchor, IsQuadraticModelOn.universal](Resolution/Quadratic/Sections.lean), [IsQuadraticModelOn.isMap_germ](Resolution/Quadratic/Germs.lean) |
| Proposition 9.3 over a vector bundle | [existsUnique_isBundleModel](Resolution/Bundle/Unique.lean), [IsBundleModel.exact, IsBundleModel.exact_near, IsBundleModel.mem_range_anchor](Resolution/Bundle/Exact.lean), [IsBundleModel.universal](Resolution/Bundle/Universal.lean) |
| The example after Proposition 9.3, brackets of higher syzygies | [IsQuadraticModel.bracket_diagonal, IsQuadraticModel.bracket_diagonal_mem_vanishingIdeal_iff, IsQuadraticModel.exists_bracket_notMem](Resolution/Quadratic/Bracket.lean) |
| Proposition 9.5, a twisted syzygy | [twisted_quadratic_resolution](Resolution/Quadratic/Twisted.lean) |
| The proof of Proposition 9.5, the class in the real K-theory of the circle | [twisted_virtual_class, sum_koClass_of_homology, IsTwistedResolution.sum_koClass, IsTwistedResolution.exists_nontrivial](Resolution/Quadratic/TwistedClass.lean), [koCircleEquiv](Resolution/Quadratic/CircleKTheory.lean), [exists_isHolonomy, bundleIso_iff](Resolution/Quadratic/CircleHolonomy.lean), [vectorBundleClass_eq_iff](Resolution/Quadratic/CircleVectorBundle.lean) |
| Proposition 9.6, a family of corank two | [degenerateForm_not_finitePresentation](Resolution/Quadratic/Corank.lean), [degenerateForm_not_isGeometricResolution](Resolution/Quadratic/Obstruction.lean), [degenerateForm_isWhitneyStratification](Resolution/Quadratic/Whitney.lean), [degenerateForm_semialgebraic_controlData](Resolution/Examples/ControlData.lean) |
| Theorem A.1, separated smooth monics | [separated_smooth_monics, existsUnique_quotient_of_monicFst, monicFst_koszul_exact, span_monicFst_inf_span_monicSnd](Resolution/Monics/Manifold.lean), [exists_quotient_of_monicFamily, exists_quotient_mul_of_monicFamily, eq_zero_of_monicFamily_mul](Resolution/Monics/Separated.lean) |
| Lemma A.2, division by a smooth monic family | [exists_division_operators, exists_division_operators_of_passive](Resolution/Monics/Division.lean), [eq_mul_monicQuotient_add, contDiffOn_monicQuotient, contDiffOn_monicRemainder](Resolution/Monics/Operators.lean) |
| Lemma A.3, division by the product of two monic families | [exists_quotient_mul_of_bidegree_lt, exists_contMDiffMap_mul_of_bidegree_lt](Resolution/Monics/Division.lean) |
| Lemma B.1, analytic coordinate annihilators | [analyticGerm_coordinate_monics, exists_analytic_monicFamily, exists_smooth_monicFamily](Resolution/Monics/AnalyticMain.lean), [analyticGermEquiv](Resolution/Monics/AnalyticGerms.lean), [analytic_coordinate_monics](Resolution/Monics/Analytic.lean) |

| Example | Lean |
| --- | --- |
| Example 3.6, a resonance in the matrix of the Euler weights | [resonance_resolution, resonanceDefect_identities, eulerDerivative_resonanceDefect, resonance_no_gauge, resonanceShear_gauge, resonance_not_constantSphereRank](Resolution/Examples/Resonance.lean), [existsUnique_resonance_algebroid, resonanceData_weight, resonanceData_exact, resonanceData_homotopy_derivation](Resolution/Examples/ResonanceAlgebroid.lean), [existsUnique_resonance_algebroidOn, resonanceDataOn_weight, resonanceDataOn_exact, resonanceData_universal, resonanceDataOn_universal](Resolution/Examples/ResonanceSections.lean) |
| The text after Example 3.6, nonhomogeneous presentations and nonunique homogeneous lists | [resonanceGauge_presentation, resonanceGauge_inverse, resonanceGauge_no_gauge, resonanceGaugeField_not_homogeneous, resonanceShear_homogeneousList, resonanceShearField_eventuallyEq_iff, resonance_exists_gauge](Resolution/Examples/ResonanceGauge.lean), [lieBracket_euler_gauge](Resolution/Euler/Derivative.lean) |
| Example 5.4, a coefficient ring not given by normal coordinates | [curve_koszul, nonempty_curveImage_equiv, isZero_tor_curveIdeal, nonempty_ker_curveRealization_equiv](Resolution/Examples/ExponentialCurve.lean) |
| Example 6.9, an anchor whose rank drops | [anchorDrop_resolution, anchorDrop_tor, anchorDrop_values_of_relations](Resolution/Examples/AnchorDrop.lean) |
| Example 6.10, an image that is not closed | [flatForm_free, flatForm_image_not_closed_near](Resolution/Examples/Nonclosed.lean) |
| Example 7.3, the bound in codimension three is sharp | [coordinate_resolution, coordinate_tor, coordinate_projectiveDimension](Resolution/Examples/SharpBound.lean) |
| Example 7.4, independent monic radial families | [monicPair_resolution, monicPair_hilbertSeries, cubicPair_relation](Resolution/Examples/MonicPairs.lean) |
| Example 9.4, a Lie–Poisson contraction | [liePoisson_resolution, liePoisson_tor, hasIsotropy_liePoisson_of_pos, hasIsotropy_liePoisson_of_neg, hasIsotropy_liePoisson_of_zero, not_hasIsotropy_liePoisson, killingForm_liePoisson](Resolution/Examples/LiePoisson.lean), [exists_liePoisson_cantor, liePoisson_no_stratification, mem_liePoisson_iff](Resolution/Examples/CantorLocus.lean), [poissonBracket_jacobi, quadraticModule_eq_span_hamiltonianField](Resolution/Examples/Poisson.lean) |
| Example 9.4, the leaves | [liePoisson_leaf, liePoisson_leaf_eq_connectedComponentIn, liePoisson_exists_onTrajectory](Resolution/Examples/Leaves.lean), [eq_of_mem_leaf_quadraticModule, leaf_quadraticModule_eq_singleton, mem_span_quadraticField_iff, leaf_quadraticModule_eq_connectedComponentIn](Resolution/Quadratic/Leaves.lean) |
| Example 9.4, comparison with analytic foliations | [not_isAnalyticallyGeneratedNear_liePoisson_of_preperfect, exists_liePoisson_not_analytic, exists_liePoisson_cantor_not_analytic, not_isAnalyticallyGeneratedNear_liePoisson, isAnalyticallyGeneratedNear_liePoisson](Resolution/Examples/AnalyticComparison.lean) |
| Example 9.4, the cotangent Lie algebroid | [quadraticBivector_liePoissonForm, mem_quadraticModule_iff_exists_form, liePoisson_cotangentIsotropy, liePoisson_cotangentIsotropy_cases, liePoisson_cotangentIsotropy_germs, liePoisson_fibre_cotangentIsotropy](Resolution/Examples/CotangentAlgebroid.lean), [PoissonBivector.cotangentAlgebroid, PoissonBivector.evalIsotropy_surjective, PoissonBivector.eq_lie_of_leibniz](Resolution/Analysis/CotangentAlgebroid.lean), [PoissonBivector.exists_cotangentIsotropy_lieEquiv](Resolution/Analysis/PoissonGerms.lean) |
| Remarks after Proposition 9.6, Thom–Mather control data | [degenerateStratum_isControlData, controlProj_apply](Resolution/Examples/ControlData.lean), [degenerateStratum_isTube](Resolution/Examples/ControlTubes.lean) |
| Remarks after Proposition 9.6, isotropy of the degenerate family | [hasIsotropy_degenerateForm, hasIsotropy_degenerateForm_of_neg, hasIsotropy_degenerateForm_zero](Resolution/Examples/HeisenbergIsotropy.lean), [quadraticBivector_degenerateForm, degenerateForm_fibre_cotangentIsotropy, degenerateForm_cotangentIsotropy](Resolution/Examples/CotangentAlgebroid.lean) |

To inspect the statement and the axioms of a result, use a Lean file inside this package.

```lean
import Resolution

#check Resolution.normal_model_realization
#print axioms Resolution.normal_model_realization
```

Every result depends only on the standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Verification

| Check | Result |
| --- | --- |
| Build | The 235 modules of this package (65,774 lines) build with Lean 4.37.1 and mathlib v4.37.1, without warnings. |
| Axiom audit | The 7,732 compiled declarations, private ones included, use only the three standard axioms. |
| Kernel replay | Lean's kernel accepts the declarations of all modules a second time, with the command `lake env lean --run ../hol-fol/Replay.lean .lake/replay.log Resolution Resolution`. It does not check two helper definitions that Lean generates to run recursive functions. |
| Source scan | There is no `sorry` or `admit`, and no new axiom. |

Claude Opus 5.6 wrote the Lean code and this README in Claude Code. GPT-6.3 Astra translated the
main definitions and statements back into mathematics, and separate Claude agents compared the
statements in the index with the paper. An independent review by a human expert has not taken place.

The Lean files are those of revision `b784113a` of the private source repository, which also
contains the paper.

## How the statements are expressed

[Basic.lean](Resolution/Basic.lean) contains the definitions for the homogeneous models,
[Euler/Basic.lean](Resolution/Euler/Basic.lean) those for modules of vector fields, and
[Perfection/Basic.lean](Resolution/Perfection/Basic.lean) the definition of local perfection.

* **The tube.** The theorems are local on the parameter manifold. It is represented by an open set
  `V` of a finite-dimensional real normed space `E`, and the normal space by `Coord c`, the
  functions `Fin c → ℝ`. The conclusions about a polynomial matrix hold at every point `(s, y)`
  with `s` in a smaller open set `V'` and `y` arbitrary, not only near the zero section.
* **Matrices.** `Poly V c` is the polynomial ring in `c` normal variables over the smooth
  functions on `V`. `Homogeneous w₀ w₁ A` says that the entry `A a b` is homogeneous of degree
  `w₁ b - w₀ a`, and so zero if this number is negative. The weights are arbitrary integers.
* **(H-real), Definition 4.1.** `HReal w₁ A` says that in each total weight the image of the real
  matrix `A(s)` has the same dimension for all `s` in `V`.
* **Resolutions.** A `GradedComplex` is a finite sequence `F₀ ← F₁ ← ⋯` of graded free modules with
  homogeneous matrices, and `length` is the number of terms after `F₀`. The definition does not
  require that the products of consecutive matrices vanish; this follows from exactness.
  `FibreExact`, `PolynomialExact` and `SmoothExact` are exactness at all terms after `F₀`, over the
  real polynomials at one parameter, over `Poly V' c` for every open `V' ⊆ V`, and over the smooth
  germs at one point, always with the same matrices. If the first differential is `A`, exactness
  means that `F₁, F₂, …` resolve the image of `A`.
* **Smooth modules.** Sheaves on the tube are expressed by their stalks. `SmoothGerm p` is the ring
  of germs of smooth functions at `p`, and `imageAt A s y` is the stalk of the smooth image of `A`.
  A `FieldModule` gives a module of germs of vector fields at each point of the tube;
  `LocallyFinitelyGenerated` says that finitely many smooth fields generate it at all points near a
  given one.
* **The sheaf of polynomials.** `PolyGerm s c` is the ring of the polynomials in `c` variables whose
  coefficients are germs of smooth functions at `s`. It is the stalk at `s` of the sheaf `𝒫` of the
  paper (`polySheafStalkIso`), and `polyImageAt A s` is the stalk of the polynomial image of `A`
  (`mem_range_polySheafStalkMap_iff`). The smooth germs at `(s, y)` are an algebra over
  `PolyGerm s c`. The tensor products and the groups Tor over `𝒫` are expressed by their stalks, the
  tensor products and the groups Tor over `PolyGerm s c`, and `stalkComparison A s y` is the
  realization map on the stalks, as a map to the free module over the smooth germs.
  `GradedComplex.torIndependent_of_smoothExact`, `GradedComplex.isZero_tor_upper`,
  `isZero_tor_of_hreal` and the last assertion of `normal_model_realization` are the corresponding
  statements over the rings `Poly V' c` for all sufficiently small open sets `V'` that contain the
  parameter.

### Preliminaries

Lemma 2.2 is `exists_resolution_kernel`. The given sequence and the surjection `φ` are morphisms in
mathlib's abelian category of sheaves of modules over a sheaf `𝓡` of commutative rings on a
topological space, which is the neighborhood `V` of the paper. `IsFiniteLocallyFree` says that every
point has a neighborhood on which the module has a finite basis. The new modules are free on a
neighborhood of the point. They are given by sections and by matrices of sections of `𝓡`, and the
new sequence is exact on the stalks. For sheaves of modules this is the same as exactness
(`exact_iff_stalkLinearMap`). `exists_resolution_kernel_smooth` is the lemma for the sheaf of smooth
functions on a manifold, whose stalks are local rings by an instance of mathlib.
`IsLocallyFreeResolution.exists_kernel` is the same statement for presheaves of modules, with
exactness on the stalks. `IsFreeResolution.exists_kernel` and `IsFreeResolution.exists_extension`
are the two assertions for free modules, in which all maps are given by sections and matrices. Two
other forms do not use sheaves. `isFiniteFree_hasFiniteResolutionOfLength_ker` is about modules over
a local ring, such as the stalks at the point of the lemma. `Resolvable.exists_kernel` is about
matrices of smooth functions: `Resolvable k M p` says that the relations between the columns of `M`
have a free resolution near `p` with at most `k` terms.

`taylor` is the normal Taylor map from the smooth functions on an open neighborhood of the zero
section in the tube over `V` to the formal power series in the normal variables whose coefficients
are smooth functions on `V`. Its kernel consists of the normally flat functions, those whose normal
derivatives of all orders vanish on the zero section, and it is surjective. `taylorEquivTube` is the
resulting isomorphism for a product `V × W`, where `W` is an open neighborhood of the origin of the
normal space.

The second part of Lemma 2.3 is proved on a finite-dimensional σ-compact Hausdorff manifold `M` for
graded modules over the polynomials in the normal variables whose homogeneous components are sheaves
of sections (`GradedSheaf`), in particular for those that are finite graded locally free
(`GradedSheaf.IsLocallyFree`). It is not proved that every finite graded locally free module in the
usual sense is given in this way. A `SectionSheaf` consists of a real vector space over every point
of `M` and of the notion of a section that is smooth at a point. Smooth vector bundles are examples
(`SectionSheaf.ofBundle`), and the maps between two of them are the smooth bundle maps, if the first
one has finite rank (`SectionSheaf.Hom.exists_eq_ofBundleMap`). In contrast to a vector bundle in
mathlib, the rank may change from one component of `M` to another. A `GradedSheaf` consists of a
`SectionSheaf` for every degree and of the products with the monomials. `GradedSheaf.IsLocallyFree`
says that near every point it is isomorphic to a graded free module with finitely many generators.
The completed module over an open set is the product of the spaces of sections of all degrees.
`GradedSheaf.SheafExact` says that a sequence is exact in every degree as a sequence of sheaves: the
composite is zero, and a section over an open set that is mapped to zero has preimages near every
point of this set. Then the sequence of the completed modules over every open set is exact
(`GradedSheaf.SheafExact.exact_completion`, and `GradedSheaf.exact_completion_of_complex` for finite
complexes). The proof does not use that the modules are locally free.

A `GradedBundle` is the graded module `⨁ j, 𝒫 ⊗ G_j` for finitely many vector bundles `G_j` with
weights, where `𝒫` is the sheaf of the polynomials in the normal variables with smooth coefficients.
The maps of degree zero between two such modules are given by bundle maps, the coefficients of the
monomials (`GradedBundle.Hom.toGradedSheafHom_bijective`). The completion consists of the formal
power series in the normal variables whose coefficients are sections of these bundles, and
`GradedBundle.exact_onSeries_of_complex` states the theorem for them. If the bundles `G_j` have
finite rank, then the module is finite graded locally free (`GradedBundle.isLocallyFree`). It is not
proved that every finite graded locally free module in which only finitely many weights occur has
this form; the general theorem does not need it. For a complex of matrices the condition is
`GradedComplex.SheafExact`. By `GradedBundle.sheafExact_ofMatrix_iff` it is the condition above for
trivial line bundles, and [GradedFree.lean](Resolution/Analysis/GradedFree.lean) derives
`GradedComplex.SheafExact.exact_completion` from the general theorem.

In Theorem A.1 the manifold `B` has no boundary and is modelled on a finite-dimensional vector
space. It need not be a Hausdorff space or σ-compact, and the degrees of the polynomials may be
zero. `monicFst p` and `monicSnd q` are the functions `(b, u, v) ↦ P_b(u)` and `(b, u, v) ↦ Q_b(v)`
on `B × ℝ × ℝ`, and `restrictOpens W` restricts them to an open set `W`. The statements hold over
the ring of the smooth functions on `W` for every `W`, so they describe the Koszul complex over the
sheaf of smooth functions. `separated_smooth_monics` is the case of the whole space `B × ℝ × ℝ`.

### Normal models

In `normal_model_realization` the complex that starts with the given matrix `A` has at most `c + 1`
terms after `F₀`. By `exists_relative_resolution` it can be chosen with at most `max c 2` such
terms, so for `c = 2` and `c = 3` the bound `c` of the paper holds with the given matrix. The
resolution with at most `c` terms in the theorem starts with another homogeneous matrix that has the
same smooth image. The theorem also states the bound `c - 1` for the projective dimension of the
stalks, and that the smooth image is the base change of the polynomial image.

The theorems on a given complex, such as Theorem 6.4 and its corollaries, assume that it is exact in
every real fibre, as the complex of `relative_graded_resolution` is. By `GradedComplex.hreal` its
matrices then satisfy (H-real), so in each weight the images and the kernels of the real matrices
have constant dimension. In the paper this gives the vector bundles of syzygies in Theorem 4.3. That
the syzygies over the smooth functions are locally free in each weight, with the syzygies of the
fibres as fibres, is not stated in Lean. `ConstantSphereRank D` says that the real matrix `D(s, y)`
has the same rank for all `s` in `V` and all `y` on the unit sphere, and `PuncturedFree A` that the
image of `A(s)` over the real polynomials is free after localization at every real `y ≠ 0`.

In `euler_homogenization` the tube is a product `V × ball 0 ε`, where the ball is taken for the
maximum norm of `Coord c`. The module is locally finitely generated and tangent to the zero section;
it need not be involutive or finitely presented. `euler_realization` assumes (H-real) for the
homogeneous matrix of generators, as in the paper. `euler_residue_spectrum` says that near a compact
set of parameters one product `([E, ·] - w₁) ⋯ ([E, ·] - wₖ)` with distinct natural numbers `wᵢ`
maps `F` to `I F` at the points of the zero section. Here `E` is the Euler field, and `I` is the
ideal of the functions that vanish on the zero section. By `lieBracket_euler_mem_smul` the bracket
with `E` maps `I F` to itself; the induced endomorphism of `F / I F` is not defined as a map.

In `exists_flat_gauge_tube`, a form of Lemma 3.2, the matrices `M` and `R` are smooth on the tube
`V × ball 0 ε`, and the gauge transformation `1 + K` exists and is invertible on the same tube.
`NormallyFlatNear` says that all normal derivatives vanish at the points of the zero section near a
given point. `exists_coarse_normal_form` is Lemma 3.3 for a matrix `C` that is smooth near one point
`(s₀, 0)` of the zero section. The numbering `e` identifies the indices of `C` with `Fin g ⊕ Fin b`,
the indices of the good and of the bad block; each of them can be empty. The diagonal matrix `W` has
the entries `label i`, and the blocks of the paper are the sets of indices with equal labels. `B₀`
is a matrix of smooth functions on `V`, and `N` is a matrix over `Poly V c`. The eigenvalues are
complex. The scaling law is stated for all `t ≠ 0`. This law and the bound for the eigenvalues of
`B₀ + N` hold for all `y`, not only near the zero section.

`LocallyPerfect A s₀ y₀` says that on a neighborhood of `(s₀, y₀)` the smooth image of `A` has a
finite resolution by free modules of finite rank whose maps are matrices of smooth functions. By
`GradedComplex.locallyPerfect_tfae` this property at a point of the zero section is equivalent to
exactness of a given polynomial resolution over the smooth germs near the point, and also to
exactness over the smooth germs at the point itself. Then the resolution is exact on the whole tube
over a neighborhood in the parameter space. The property is also equivalent to the two conclusions
of Theorem 5.3, the injectivity of the realization map and the vanishing of the positive groups Tor,
on such a tube (`GradedComplex.locallyPerfect_iff_stalk`) or on a product neighborhood of the point
(`GradedComplex.locallyPerfect_iff_stalk_ball`). The paper states only that these conclusions are
necessary. `exists_homogeneous_resolution` does not start from a polynomial resolution. From a
homogeneous matrix whose image is locally perfect at a point of the zero section it constructs a
complex of homogeneous matrices that begins with this matrix and is exact over the smooth germs on
such a tube.

The integers `D` in `exists_kernel_weight_le` and `N` in `exists_hreal_of_forall_le` depend only on
the number of variables, the size of the matrix and the weights. The first theorem holds over fields
of every characteristic; the paper states it in characteristic zero.

`annular_realization` assumes that two homogeneous matrices are exact over the formal power series
in the normal variables whose coefficients are smooth functions on `V`, and on smooth germs at the
points with `1/4 < |y| < 4`, where `|y|` is the Euclidean norm. Then they are exact on smooth germs
at every point of the tube, and a normally flat cycle near a point has a normally flat primitive
near this point.

In Lemma 6.2, `IsRadialInverse D G` says that the matrix-valued function `G` is smooth for `y ≠ 0`,
that `D G D = D` there, and that for every `ε` its derivatives of every order are bounded by a
constant times a negative power of `|y|` for `0 < |y| < ε` and the parameters in a compact set. The
constant and the power may depend on `ε`, on the compact set and on the order.

`AnalyticGerm p` is the ring of germs at `p` of real analytic functions, and `analyticGermEquiv` is
its isomorphism, at the origin of `ℝⁿ`, with the ring `convergentSeries` of convergent power series.
In `analyticGerm_coordinate_monics`, which is Lemma B.1, the parameter `T` belongs to a
finite-dimensional space. `analyticParameterGerm` and `analyticNormalGerm` are the inclusions of
`ℝ{T}` and `ℝ{u, v}` into `ℝ{T, u, v}`, and `analyticCentralGerm` is the evaluation at `T = 0`.
`exists_analytic_monicFamily` states the second part of the lemma for functions: the two monic
polynomials have analytic coefficients, and on a neighborhood of the origin they are combinations of
the functions `g_j` with analytic coefficients. By `span_uGerm_vGerm_pow_le_iff` its hypothesis is
the one on the ideals of germs. `exists_smooth_monicFamily` is the remark after the lemma: if a
smooth map `T = T(s)` with `T(s₀) = 0` is inserted, then the two polynomials have smooth
coefficients near `s₀`, and the identities hold with smooth coefficients near the point
`(s₀, 0, 0)`.

### Higher structures

The paper resolves the module by bundles `E₁, E₂, …`, where `Eᵢ` has the cohomological degree `-i`.
These are the terms `F₁, F₂, …` of a `GradedComplex`; the term `F₀` is the module of vector fields
and only receives the anchor. An `L∞`-algebroid on such a complex is a structure of `holFol`, and
`FreeComplex.IsAlgebroid` says that it has the given differential and anchor. An operation has the
weight zero if the bracket of elements of the weights `D₁, …, Dₙ` has the weight `D₁ + ⋯ + Dₙ`.

In `GradedComplex.exists_homogeneous_structure` the complex is exact on smooth germs at the points
of the zero section, and the image is closed under the Lie bracket at these points. The structure is
defined over the polynomials in the normal variables. Over the smooth functions on an open set of
the tube it has exactly one extension with the given differential and anchor. In
`GradedComplex.universal_structure` the complex is exact at all points of an open set `U`. Then
every `L∞`-algebroid over the smooth functions on `U` on graded projective modules in negative
degrees, of any rank and of any length, with an anchor that takes values in the image of the given
one, has an `L∞`-morphism to the structure over `U`. These morphisms are the vertices of a
simplicial set, whose `m`-simplices have coefficients in the polynomial forms on the `m`-simplex,
and this is a contractible Kan complex. So any two of the morphisms are homotopic.

`GradedComplex.IsHomogeneousStructure` says that an `L∞`-algebroid on a homogeneous resolution of a
module of vector fields has the given differential and anchor and that all its brackets have weight
zero. An `L∞`-morphism has weight zero if its value on elements of the weights `D₁, …, Dₙ` has the
weight `D₁ + ⋯ + Dₙ`. A homotopy of weight zero is an `L∞`-morphism over the polynomial forms on the
interval all of whose Taylor coefficients have weight zero; the coordinate of the interval and its
differential have the weight zero. For two homogeneous structures which belong to the same module,
the same tube and the same normal coordinates, the morphisms of weight zero form a contractible Kan
complex, and every morphism is homotopic to one of weight zero. So the comparison morphisms and
their homotopies can be chosen with weight zero, which is the first question in Remark 8.2. The
theorems hold over the polynomials in the normal variables
([Comparison.lean](Resolution/Higher/Comparison.lean)) and over the smooth functions on an open set
that contains the zero section ([SmoothComparison.lean](Resolution/Higher/SmoothComparison.lean)).
The resolutions are assumed to be exact on smooth germs at the points of the zero section. By
`GradedComplex.smoothExact_of_zero` they are then exact at all points of the tube.

The functions on the graded bundle are the multilinear cochains on the words in the sections. The
total Euler field acts on them by the formula of the paper. An operation has the weight `v` if and
only if its commutator with the total Euler field is `v` times the operation. In particular the
brackets have weight zero if and only if the total Euler field commutes with the homological vector
field. Over the smooth functions this is proved for open sets that contain the zero section and,
with each point, the segment to the zero section.

The dg Lie algebroid of Proposition 9.3 has the universal property of
`GradedComplex.universal_structure` over the smooth germs at a point, over an open subset of the
tube and, if the base is σ-compact, over the total space of a vector bundle
(`IsQuadraticModel.universal`, `IsQuadraticModelOn.universal`, `IsBundleModel.universal`). In all
three cases the forms have rank at least `n - 1` at every parameter. The dg Lie algebroid of Example
3.6 has this universal property over the smooth germs at a point and over an open subset of the tube
(`resonanceData_universal`, `resonanceDataOn_universal`).

### Quadratic-orbit families

In `quadratic_orbit_resolution` the bundle is `V × ℝⁿ`, and the forms are a symmetric matrix `B` of
smooth functions on `V`. `CorankLEOne B` says that its rank is at least `n - 1` at every parameter;
the rank may vary. `gradient B` is the covector `B(ξ, ·)`, and `contract` is the contraction with a
covector on the exterior powers of `Rⁿ`, where `R` is the ring of smooth germs at a point of the
tube. `quadraticModule B` is generated by the fields `B(ξ, eᵢ) ∂ⱼ - B(ξ, eⱼ) ∂ᵢ`. The complex has
its polynomial matrices in `quadraticComplex B`, where `⋀ⁱ⁺¹` has the weight `i - 1`.
`quadratic_tor` gives an isomorphism at each point of the zero section in each degree; it does not
state that these isomorphisms are natural.

`quadraticTangentModule B` is the module of all smooth fields that are tangent to the fibres of the
map `(s, ξ) ↦ (s, B(s)(ξ, ξ))`. By `quadraticHomologyEquiv` its quotient by the foliation is the
first homology of the exterior complex, for every symmetric `B`. In rank at least `n - 1` the two
modules agree at all points if and only if the nondegenerate parameters are dense. Remove one row
and the column with the same index from the matrix of the forms in some smooth frame. If the
remaining block is invertible at `s`, then by `quadraticSchurFrameEquiv` the quotient is isomorphic
to the annihilator of the Schur complement in the ring `BlockQuotient`, the quotient of the ring of
smooth germs by the components of the covector that belong to the block.

`StrictDGLieAlgebroid` is the usual definition over a commutative ring of functions: a graded module
with a differential, a graded Lie bracket and an anchor that satisfy the Jacobi and Leibniz rules
and are compatible with each other. `IsQuadraticModel B s y` contains the conditions of
Proposition 9.3 over the smooth germs at a point: the term of degree `-i` is `⋀ⁱ⁺²`, the
differential is the contraction with `B(ξ, ·)`, the anchor is the one of the quadratic-orbit fields,
and the brackets of products of sections that are constant along the fibres have the values given in
the paper.
`existsUnique_isQuadraticModel` says that every symmetric `B` has exactly one such dg Lie algebroid.
By `IsQuadraticModel.exact` and `IsQuadraticModel.mem_range_anchor` it resolves the foliation if the
rank of `B` is at least `n - 1`.
By the theorems in [Frames.lean](Resolution/Quadratic/Frames.lean) the anchor, the differential and
the bracket do not depend on the frame of the bundle. The nonzero brackets of elements of degree
`-1` for `n ≥ 5` are expressed by ideals: `IsQuadraticModel.exists_bracket_notMem` says that, if
`B(s) ≠ 0`, there are two such elements whose bracket does not vanish at the point `(s, 0)`. This
means that it does not lie in the maximal ideal times the module.

Existence, uniqueness, exactness and the description of the image of the anchor hold in the same
form over the smooth functions on an open subset `U` of the tube, for example on the whole tube
(`IsQuadraticModelOn`), and over a vector bundle. Taking germs at a point of `U` is a map of dg Lie
algebroids (`IsQuadraticModelOn.isMap_germ`). The nonzero brackets are treated only over the smooth
germs at a point.

For the case of a bundle let `W` be a smooth real vector bundle of finite rank over a
finite-dimensional Hausdorff manifold `S`. A `FibreForm E F W` is a smooth section of `Sym² W^*`.
The ring consists of the smooth functions on the total space of `W`, and the module
`exteriorSections E F W` of the smooth sections of the pulled-back exterior powers of `W` of degree
at least two. `IsBundleModel B A` contains the conditions of Proposition 9.3 without a choice of a
frame: the values of the differential, of the anchor and of the brackets of products of sections of
`W` at every point of the total space. `existsUnique_isBundleModel` says that there is exactly one
such dg Lie algebroid. If `S` is σ-compact and the forms have rank at least `n - 1`, then it is a
resolution of the foliation on the global sections (`IsBundleModel.exact`) and near every point of
the total space (`IsBundleModel.exact_near`). For σ-compact `S` and forms of any rank the image of
the anchor consists of the vertical vector fields on the total space that belong to the foliation
near every point (`IsBundleModel.mem_range_anchor`), and the terms are finitely generated projective
modules (`projective_exteriorPart` and `finite_exteriorPart` in
[Projective.lean](Resolution/Bundle/Projective.lean)).

For a bundle over a σ-compact base, `FibreForm.foliation B` is the module of the global sections of
the foliation, as derivations of the smooth functions on the total space. Every vector field that
satisfies `IsQuadraticField B` defines an element of this module (`FibreForm.exists_mem_foliation`)
and is determined by it (`eq_of_verticalDerivative_eq`). `IsQuadraticFieldOn B U` describes the
sections over an open set `U`. Such a section is a family on the whole total space that satisfies
the conditions over `U`; its values outside of `U` are arbitrary. `FibreForm.foliationStalk B x` is
the stalk at `x`, a module over the ring `TotalGerm E x` of germs. If `S` is σ-compact and the forms
have rank at least `n - 1` at every parameter, then `FibreForm.exact_on` is the exactness of Theorem
9.1 for the sections over every open subset of the total space. The smooth functions on the base and
the smooth sections of `⋀ᵖ W` over the base (`exteriorPowerSections E F W p`) are modules over the
functions on the total space through the restriction to the zero section. Under the same two
hypotheses `FibreForm.tor_foliation` and `FibreForm.tor_foliationStalk` give the groups Tor for the
global sections and for the stalks at the points of the zero section, as the existence of an
isomorphism in each degree. If moreover `n ≥ 2`, then the projective dimension is `n - 2` for the
module of the global sections, if the base is not empty, and for the stalks at all points `ξ` with
`B(ξ, ·) = 0`, in particular on the zero section.

`IsGeometricResolution` is Definition 2.1 for a module of vector fields and smooth vector bundles of
finite rank over an open set `U`: the sequence of smooth sections is exact on the stalks at every
point of `U`. In contrast to the paper, the number of bundles may be infinite. In
`quadratic_isGeometricResolution` the bundles are the trivial bundles with the fibres `⋀ⁱ⁺² ℝⁿ` over
the whole tube. By `degenerateForm_not_isGeometricResolution` the family `B = diag(1, a(s), 0)` of
Proposition 9.6 has no resolution by bundles, trivial or not, on any open set that contains a point
`(0, (0, 0, z))`. Here `a` is an arbitrary smooth function on `ℝ` that vanishes exactly for `s ≤ 0`.

In Proposition 9.5 the total space of the bundle `ℝ² ⊕ L` over the circle is described on its
covering `ℝ × ℝ³` with the deck transformation `(θ, y₁, y₂, y₃) ↦ (θ + 1, y₁, y₂, -y₃)`. Functions
are invariant functions, and a bundle is given by its holonomy, an orthogonal matrix; it is trivial
if this matrix is `1`. [TwistedBundle.lean](Resolution/Quadratic/TwistedBundle.lean) proves for
smooth functions that this is the same as functions on the total space. The theorem says that the
bundles `⋀²` and `⋀³` of `ℝ² ⊕ L` give a resolution on every neighborhood of the zero section, and
that no such neighborhood admits a finite resolution by trivial bundles.

`KOCircle` is the real K-theory `KO⁰(S¹)`: the Grothendieck group of the isomorphism classes of real
vector bundles over the circle, which are given by invertible matrices, their holonomies. An
isomorphism is a continuous family of invertible matrices `g θ` with `g (θ + 1) * A = B * g θ`. By
`exists_isHolonomy`, `bundleIso_iff` and `isHolonomy_holonomyCore` this describes all real vector
bundles over the circle in the sense of mathlib and their isomorphisms, and `vectorBundleClass` is
the class of such a bundle. The first Stiefel–Whitney class is defined as the sign of the
determinant of the holonomy. The rank and this class give an isomorphism from `KO⁰(S¹)` to `ℤ × ℤ/2`
(`koCircleEquiv`). The exterior powers of a bundle are defined by the exterior powers of its
holonomy. By `holonomyIso_exteriorHolonomy` the bundles of the resolution in Proposition 9.5 are the
exterior powers `⋀² V` and `⋀³ V` of `V = ℝ² ⊕ L`. By `twisted_virtual_class` the class
`[⋀² V] - [⋀³ V] = [ℝ] + [L]` is not a multiple of `[ℝ]`, and by `IsTwistedResolution.sum_koClass`
it is the alternating sum of the classes of the bundles in every finite resolution of the foliation
on a neighborhood of the zero section by bundles that are given by orthogonal holonomies.

`HasIsotropy F p L` says that the Lie algebra `L` is the isotropy of the module `F` of vector fields
at `p`: the members of the stalk that vanish at `p`, modulo the product of the stalk with the ideal
of the functions that vanish at `p`, with the bracket of vector fields.

`leaf F U p` is the leaf through `p` of a module `F` of vector fields in an open set `U`: the set of
the points that are joined with `p` by finitely many integral curves in `U` of sections of `F` over
`U` (`FieldModule.IsSectionOn`). If the space is complete, for example finite-dimensional, then
these sets are the orbits of the local flows of the sections, in the sense of Stefan and Sussmann;
this is a remark and not proved in Lean. For a quadratic-orbit family the leaf in the whole tube
through a point with `B(ξ, ·) ≠ 0` is the connected component of this point in the part
`B(ξ, ·) ≠ 0` of the level set of the form in the fibre
(`leaf_quadraticModule_eq_connectedComponentIn`), and every other point is a leaf
(`leaf_quadraticModule_eq_singleton`).

A `PoissonBivector U` is a smooth bivector `π` on an open set `U` of a normed space such that the
bracket `{g, h} = π(dg, dh)` satisfies the Jacobi identity. It is given by the maps `π♯` from the
covectors to the vectors with `β(π♯ α) = π(α, β)`. The smooth `1`-forms on `U` with the Koszul
bracket are the sections of its cotangent Lie algebroid, in the form of a Lie–Rinehart algebra over
the smooth functions on `U` (`PoissonBivector.cotangentAlgebroid`). Its isotropy at `p` is the
kernel of `π♯` in the cotangent space at `p`, with the bracket of sections
(`PoissonBivector.Isotropy`). In finite dimension the differential at `p` identifies it with the Lie
algebra of the germs `g` in the ideal `𝔪` of `p` with `{g, h} ∈ 𝔪` for all `h`, modulo `𝔪 ^ 2`. It
differs from the isotropy of the foliation (`HasIsotropy`): in Example 9.4 it has in addition the
central summand `T_s^*S`. The fibre over a parameter `s` is treated as the tube over a point, with
the form at `s` (`fibreForm`).

`IsAnalyticallyGeneratedNear F p` says that a smooth change of coordinates near `p` takes the module
`F` of germs of vector fields to a module that is generated by finitely many real analytic vector
fields on an open subset of a normed space. By
`not_isAnalyticallyGeneratedNear_liePoisson_of_preperfect` the family of Example 9.4 does not have
this property near the points `(s₀, (0, 0, z₀))` if `s₀` belongs to the zero set of `a` and this set
is totally disconnected without isolated points, for example a Cantor set. The parameters form an
open subset of a finite-dimensional space. For one real parameter,
`not_isAnalyticallyGeneratedNear_liePoisson` states the same for every accumulation point `s₀` of
the zeros of `a` such that `a` does not vanish identically on any neighborhood of `s₀`.

`IsSemialgebraic` says that a subset of `ℝⁿ` belongs to the Boolean algebra of sets that is
generated by the sets `{P = 0}` and `{P > 0}` for real polynomials `P`. `IsControlData` contains the
conditions of Mather on the neighborhoods, the retractions and the distance functions of control
data, for neighborhoods that are open in the ambient space and smooth maps on them. That the strata
are a Whitney stratification is the separate predicate `IsWhitneyStratification`: embedded smooth
submanifolds, not necessarily connected, with the condition of the frontier and the conditions (a)
and (b) of Whitney. `IsTube` says that a neighborhood is the open disc bundle of a trivial normal
bundle.

### Example 3.6

`IsResonanceModel` contains the conditions of Example 3.6 on a strict dg Lie algebroid: the terms
`R³` and `R` in the degrees `0` and `-1`, the anchor `eᵢ ↦ Yᵢ`, the differential
`ε ↦ -y e₁ + x e₂` and the brackets `[e₁, e₂] = x e₁ + y e₂` and `[eᵢ, e₃] = [eᵢ, ε] = 0`. There is
exactly one such dg Lie algebroid over the smooth germs at a point, and exactly one over the smooth
functions on an open set. The weights `1, 1, 2, 2` of `e₁, e₂, e₃, ε` are expressed by the operator
`weightOperator`. It maps the product of a function `f` with a member of the frame of weight `w` to
the product with `E(f) + w f`, where `E(f)` is the derivative along the Euler field. An element has
the weight `w` if the operator multiplies it by `w`. By `resonanceData_weight` the operator commutes
with the differential and is a derivation of the bracket, so both have weight zero.

## Structure of the proofs

* [Algebra](Resolution/Algebra) treats homogeneous matrices one weight at a time and constructs the
  kernels under (H-real). It proves that a minimal matrix that is followed by `c - 1` exact steps is
  injective; this bounds the length. It also contains the minors, the generalized inverses and the
  generic ranks of the differentials. For the uniform degree bound it considers one matrix with
  indeterminate coefficients. A comparison of leading terms shows that its specializations have the
  same ranks in all weights as long as a certain polynomial in the coefficients does not vanish.
  Noetherian induction treats the other specializations.
* [Analysis](Resolution/Analysis) proves exactness on germs. Off the zero section it follows from
  constant ranks or from two separated monics. At the zero section the relative Borel lemma corrects
  a cycle to one that is flat along the zero section. In polar coordinates a flat cycle is a flat
  function of the radius times a smooth cycle, and homogeneity reduces the equation for it to the
  unit normal sphere. This proves Theorem 6.14. Exactness on smooth germs is an open condition
  ([Openness.lean](Resolution/Analysis/Openness.lean)): cycles without primitives near a sequence of
  points that converges to a given point can be cut off and added to a cycle without a primitive
  near this point. For Theorem 6.14 the paper uses the open mapping theorem; Lemma 6.13 is proved
  separately. Lemmas 6.1 to 6.3, which the paper uses for Theorem 6.4, are also proved separately.
  For Lemma 6.1 a smooth cycle over a fixed parameter is a smooth combination of polynomial cycles,
  because smooth functions are flat over the real polynomials. The generalized inverse in Lemma 6.2
  is a formula in the minors on the unit sphere, extended by homogeneity. The folder also contains
  the general definitions and lemmas for Section 9: leaves, Poisson bivectors and their cotangent
  Lie algebroids, semialgebraic sets, Whitney stratifications and control data. The identities for
  the Koszul bracket are proved at a point, by a formula for the bracket in terms of the derivatives
  of the forms and of the bivector. For the second part of Lemma 2.3 a smooth partition of unity
  glues the local preimages in every degree.
* [Monics](Resolution/Monics) proves Theorem A.1 for two functions `P` and `Q`, each monic along one
  direction and constant along the direction of the other. If `P α + Q β = 0`, then the quotient
  `β / P = -α / Q` is locally bounded, and it extends continuously to the zeros of `P` and `Q`. Its
  difference quotients are quotients of the same kind, so it is smooth. Over a manifold this gives a
  quotient in every chart. Multiplication by a monic polynomial is injective on the continuous
  functions on an open set, so the quotients in two charts agree where both are defined. In three
  normal variables such a pair is found among the combinations of the minors with smooth
  coefficients. This step is algebraic and does not use the analytic Lemma B.1. That lemma is proved
  by a division with remainder for convergent power series. The ring of these series is isomorphic
  to the ring of germs of real analytic functions: the homogeneous parts of an analytic function are
  combinations of products of coordinates, which are indexed by the words in the variables, and the
  words with the same exponent are grouped into one monomial. The isomorphism carries the lemma over
  to germs. For Lemma A.2 the paper quotes a theorem of Mather. Here the lemma is proved: contour
  integrals divide the exponential functions by a monic polynomial, the quotients grow at most
  polynomially with the frequency, and a smooth function is divided by means of its Fourier series.
  In the paper Theorem A.1 is deduced from Lemmas A.2 and A.3, and Lemma A.3 is proved with contour
  integrals in two complex variables. The proof of Theorem A.1 described above uses neither lemma,
  and Lemma A.3 follows from it. The hypothesis on the degrees in Lemma A.3 is not needed.
* Three files combine these results. [Relative.lean](Resolution/Relative.lean) constructs the
  resolutions of Theorem 4.3 and bounds their length.
  [Realization.lean](Resolution/Realization.lean) proves Theorem 6.4 and the exactness in Theorem
  7.2. [Freeness.lean](Resolution/Freeness.lean) proves Corollaries 6.5 and 6.6 and the exactness in
  Theorem 6.8 and Proposition 6.7. For Corollary 6.5 a splitting at a point where the image is
  locally free gives a homotopy, so the complex of real matrices at this point is exact at the terms
  `F₂, F₃, …`, but not necessarily at `F₁` (Example 6.9). In Proposition 6.7 the ranks are constant
  because, in the upper degrees, the exact sequences of the fibres stay exact after evaluation at
  `y ≠ 0`. [Projective.lean](Resolution/Projective.lean) bounds the projective dimension of the
  stalks, and [Main.lean](Resolution/Main.lean) states Theorems 4.3 and 7.2.
* [Euler](Resolution/Euler) proves Theorem 3.1. The paper brings the matrix equation of the
  generators to a normal form. The Lean proof uses the Taylor coefficients of the rescaled
  generators along the rays: the coefficients are homogeneous fields, a contraction argument for a
  singular linear equation expresses the remainder by them, and a Vandermonde matrix expresses them
  by the generators. The normal form of the paper, Lemma 3.3, is proved separately
  (`exists_coarse_normal_form`); the proof of Theorem 3.1 does not use it. The step of the paper
  from Lemma 3.3 to Theorem 3.1 is not stated in Lean: the rows of the bad block vanish, and the
  matrix `B₀ + N` acts as zero on the fields. The values of the coefficient matrix on the zero
  section are brought to block form by Fitting decompositions at one parameter and by the implicit
  function theorem near it, instead of spectral projections. The gauge transformation is constructed
  as a formal power series, degree by degree, and the relative Borel lemma and the flat gauge
  transformations of Lemma 3.2 give a smooth one. For Lemma 3.2 a linear equation with a flat right
  side becomes, on a ray through the zero section and after division by a high power of the radius,
  the fixed point equation of a contraction, and the fixed point depends smoothly on the ray. The
  inverse of the gauge transformation is the solution of a similar equation, because flat solutions
  are unique. Corollaries 3.4 and 3.5 follow from the homogeneous generators. Lemma 5.1 is reduced
  to Theorem 3.1: a vector function with weights becomes a vector field on a tube with more
  parameters and one more normal variable.
* [Perfection](Resolution/Perfection) proves Proposition 5.2 and Theorem 5.3. The relations between
  the columns of a homogeneous matrix are generated by homogeneous columns, by Lemma 5.1, and this
  step is repeated until the projective dimension is at most one. For Theorem 5.3 the finite free
  resolution is transported, term by term, to the matrices of the given polynomial resolution. So
  the cycles at a point of the zero section are finitely generated. Up to boundaries they are flat,
  hence products of a function that vanishes at the point with other cycles, and Nakayama's lemma
  gives exactness.
* [Stalks](Resolution/Stalks) proves the statements about tensor products and groups Tor over the
  stalks of the sheaf of polynomials. The ring `PolyGerm s c` is the direct limit of the rings
  `Poly V c`. So a polynomial resolution stays exact on the stalks, where it gives free resolutions
  of the image and of the cokernel, and the groups Tor with the smooth germs are the homology groups
  of the complex over the smooth germs. Conversely, a graded complex that is exact on all stalks is
  exact over the polynomials on all open sets, by a partition of unity in each weight. The
  connecting map identifies the kernel of the realization map with the first group Tor of the
  cokernel. The folder also contains Lemma 2.2 for sheaves of modules: a splitting over the local
  ring at the point is given by finitely many identities between matrices, and these hold near the
  point. A sequence of sheaves of modules is exact if and only if it is exact on all stalks, because
  the functor to the sheaves of abelian groups is exact and faithful. The stalks of a tensor product
  are the tensor products of the stalks (`stalkTensorEquiv`).
* [Flatness](Resolution/Flatness) proves that smooth functions are flat over the real polynomials
  (`flat_smooth`), the polynomial case of a theorem of Malgrange. Corollary 6.12 follows. By
  Noetherian induction it suffices to consider the relations between the generators of a prime
  ideal. For a polynomial `f` outside the ideal, a chain of divisions by `f`, given by the relative
  Borel lemma, reduces them to relations that are divisible by all powers of `f`. For a suitable `f`
  the zero set of the ideal is a graph over a hypersurface where `f` does not vanish, and there
  these relations are combinations of explicit ones.
* [Higher](Resolution/Higher) proves the results of Section 8. The structure is constructed by
  induction on the number of inputs. In each step a linear equation is solved for multilinear maps
  with values in an acyclic complex, and the solution is replaced by its component of weight zero,
  which solves the same equation. The Taylor polynomials along the zero section reduce exactness and
  involutivity over the polynomials to the smooth germs. The universal property comes from the
  theorem on the spaces of morphisms in `holFol`. The morphisms and homotopies of weight zero are
  constructed by the same induction, where the solution of each linear equation is replaced by its
  component of weight zero. Over the smooth functions the structures and morphisms of weight zero
  have polynomial coefficients, so they are extensions of structures and morphisms over the
  polynomials.
* [Quadratic](Resolution/Quadratic) treats the quadratic-orbit families of Section 9. For Theorem
  9.1 a suitable frame is chosen, in which all components of the covector `B(ξ, ·)` except the last
  have independent differentials. Where one of them does not vanish, the contraction has a homotopy.
  At the other points they form a regular sequence of germs, and the contraction is exact in the
  exterior degrees at least two, whatever the last component is. The same argument for real
  polynomials at each parameter gives (H-real). For the formula of Remark 9.2 the cycles of exterior
  degree one are described by their last coordinate modulo the components of the covector that
  belong to an invertible block. This replaces the mapping cone of the paper. The leaves are found
  with the inverse function theorem: near a point with `B(ξ, ·) ≠ 0` the value of the quadratic form
  and all coordinates of `ℝⁿ` except one are coordinates of the fibre, and a segment in these
  coordinates on which the form is constant is an integral curve of a section. For Proposition 9.3
  the bracket is first defined without derivatives, on all exterior powers over a commutative ring.
  The anchors then act by derivations on the coefficients, and one Leibniz rule for the contraction
  with `B(ξ, ·)` gives the identities for arbitrary coefficients. If the nondegenerate parameters
  are dense, the last component of the covector also belongs to the regular sequence, and the
  foliation consists of all tangent fields. If the forms are degenerate near a parameter, the rows
  of the adjugate matrix of `B` give tangent fields, and at the points of the zero section over this
  parameter at least one of them does not belong to the foliation. For Proposition 9.5 the homology
  of a resolution on the zero section is given by explicit derivatives, and the determinants of the
  holonomies are compared by the sign of one continuous determinant. In the real K-theory of the
  circle two elements are compared by their rank and their first Stiefel–Whitney class. These
  determine a bundle up to isomorphism, because an invertible matrix with positive determinant is
  joined to the identity by a smooth path of invertible matrices. A vector bundle over the circle
  has a holonomy, because its pullback to the real line has a continuous frame over every bounded
  interval. For Proposition 9.6 a finite presentation would make an ideal of smooth germs finitely
  generated, and Nakayama's lemma gives a contradiction.
* [Bundle](Resolution/Bundle) treats Theorem 9.1 and Proposition 9.3 over vector bundles. The dg Lie
  algebroid on a fibre is the one over an open subset of a tube with a point as parameter space, and
  the values of the operations on the fibres are smooth in the trivializations. So they define
  operations on the sections over the total space, and all identities can be checked on the fibres.
  For the uniqueness, sections of `W` that are supported in a trivialization generate the module
  locally. Exactness follows from exactness in the trivializations by a partition of unity. The
  module of sections is projective because `W` is a direct summand of a trivial bundle. For the
  groups Tor, the sections of the exterior powers form a projective resolution of the foliation. Its
  differentials vanish on the zero section, because the covector `B(ξ, ·)` does. A section that
  vanishes on the zero section is a combination of sections whose coefficients vanish there, because
  the coefficients with respect to finitely many generators can be chosen as linear forms in the
  values of the section. So the differentials become zero after the tensor product with the
  functions on the base. The ring of germs at a point is a localization of the ring of smooth
  functions, and this gives the statements on the stalks.
* [Examples](Resolution/Examples) contains the examples. For Example 3.6 the dg Lie algebroid is
  constructed over a commutative ring with two elements `x`, `y` and two commuting derivations that
  act on them as in the example. For Example 9.4 and the remarks after Proposition 9.6 the folder
  contains the Poisson bracket and the Poisson bivector of a family of quadratic forms on `ℝ³`, the
  isotropy of a module of vector fields and of the cotangent Lie algebroid at a point, and the
  three-dimensional Lie algebras that occur. The leaves in Example 9.4 are found by the explicit
  flows of two of the fields: a rotation about the `z`-axis, and an elliptic rotation, a shear or a
  hyperbolic rotation in the plane of `x` and `z`. The paper proves that the family with a Cantor
  set is not analytically generated by means of Whitney stratifications of analytic sets. The Lean
  proof uses a more elementary fact instead: a real analytic set is a submanifold near a dense set
  of its points ([AnalyticSets.lean](Resolution/Analysis/AnalyticSets.lean)). This is proved by
  induction on the dimension with the inverse function theorem for analytic maps. So the zero locus
  of an analytically generated module contains embedded submanifolds as open pieces near each of its
  points ([AnalyticLocus.lean](Resolution/Euler/AnalyticLocus.lean)). Off the zero section no open
  piece of the locus over a Cantor set is a submanifold, because its connected subsets project to
  single points. The sharper statement for one real parameter follows from the identity theorem for
  analytic functions of one variable on a suitable analytic curve
  ([AnalyticZeros.lean](Resolution/Analysis/AnalyticZeros.lean)). The control data after Proposition
  9.6 are given by formulas with square roots.

## Results that are not included

* **Gluing.** The results on normal models are local near a point of the singular stratum, as in the
  paper. They are stated over one chart: for matrices, for modules of germs of vector fields, for
  modules over the smooth functions on an open set or, in `IsGeometricResolution`, for bundles over
  an open set. The last sentence of Corollary 3.4, about a compact stratum `S`, is proved only for
  compact sets of parameters in one chart (`euler_residue_spectrum`). The gluing of local
  resolutions and sheaves of `L∞`-algebroids are not treated. Theorem 9.1 and Proposition 9.3 are
  proved for vector bundles over manifolds, Proposition 9.5 is about a bundle over the circle, Lemma
  2.2 is about sheaves of modules on a topological space, and Theorem A.1, the second part of Lemma
  2.3 and Lemmas 7.1, A.2 and A.3 are stated over manifolds. For matrices,
  `GradedComplex.exact_toSmooth` deduces exactness over the smooth functions on an open set from
  exactness on germs ([Gluing.lean](Resolution/Higher/Gluing.lean)).
* **Theorem 4.3.** It is not stated that in each weight the syzygies, and under (H-real) the image,
  the kernel and the cokernel of the matrix, are vector bundles whose fibres are those of the real
  matrices. It is proved that the dimensions are constant.
* **Sheaves of groups Tor.** The tensor products and the groups Tor over the sheaf of polynomials in
  Theorems 5.3 and 7.2 and Proposition 6.7 are treated on the stalks. They are not defined as
  sheaves on the tube, and it is not proved that the stalks of a sheaf Tor are the groups Tor of the
  stalks. For tensor products of presheaves of modules the corresponding statement is
  `stalkTensorEquiv`. In the same way the groups Tor of Theorem 9.1 over a vector bundle are
  determined for the modules of global sections and for the stalks at the points of the zero
  section. It is not stated that these isomorphisms are natural or compatible with each other.
* **Auxiliary lemmas.** In Lemma 2.2 locally free modules of finite rank are defined by local bases.
  This is not compared with the predicate `SheafOfModules.IsLocallyFree` of mathlib. In Lemma 2.3
  the realization of formal power series by smooth functions on the tube is proved for functions and
  for graded free modules. The proof of the lemma in the paper also uses it for graded locally free
  modules; this is not included. The theorem of Mather that the paper quotes for Lemma A.2 also says
  that the quotient and the remainder depend continuously on the dividend. This is not proved; Lemma
  A.2 does not contain it.
* **Higher structures.** The comparison of homogeneous structures on different Euler tubes, the
  second question in Remark 8.2, is not treated, and neither is the comparison for two systems of
  linear normal coordinates with the same Euler field. In the theorems on the first question the
  parameters are those of one chart. Universality is proved over the smooth germs at one point, over
  the functions on one open set or, for Proposition 9.3, over the functions on the total space, not
  for sheaves. The structure of Proposition 8.1 is constructed by transfer. The existence of a
  primitive of the obstruction `𝒪ₙ` and the vanishing of the root of `𝒪₂` are not stated separately.
  It is not proved that every derivation of degree one and square zero on the functions of the
  graded bundle comes from a structure. There is no example for Remark 8.4, and the finiteness of
  the nonfree locus in the proof of Theorem 7.2 is not proved.
* **Quadratic-orbit families.** In Proposition 9.5 the class in the real K-theory of the circle is
  computed for resolutions by bundles that are given by orthogonal holonomies. It is not proved that
  every vector bundle on a tube around the zero section is isomorphic to such a bundle. Remark 9.2
  and the nonzero brackets after Proposition 9.3 are proved over the smooth germs at a point of a
  chart, not over a vector bundle. It is not proved that the operations of the dg Lie algebroid of
  Proposition 9.3 have weight zero, and the groups Tor with the residue field in the proof of
  Theorem 9.1 are not computed.
* **Examples.** For Example 9.4 the leaves are treated as sets, without their smooth structures.
