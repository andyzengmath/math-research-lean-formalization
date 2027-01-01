# Lie algebroids

This project contains a partial Lean 4 formalization of three papers by
Qingyun Zeng. They share a library called `GlobalResolutions`. The smooth
coordinate-anchor argument is common to all three papers, and the two
September manuscripts use the same affine example.

| Manuscript | Results formalized in Lean |
| --- | --- |
| *Homotopy Theory of L∞-Algebroids and Higher Smooth Groupoids* (September 9, 2026) | The [coordinate anchor](GlobalResolutions/BodyAnchor.lean) on arbitrary open charts, [section coefficients and fiberwise linearity](GlobalResolutions/FiniteAnchor.lean) for arbitrary generator sets, and the affine results below. |
| *Full Maurer–Cartan Integration and Regular Coefficients for an Affine Singular Foliation* (September 10, 2026) | The [exact section resolution](GlobalResolutions/AffineResolution.lean), [square-zero CE differential](GlobalResolutions/AffineCE.lean), [graded cohomology](GlobalResolutions/AffineGrading.lean), [crossed module and smooth horn maps](GlobalResolutions/AffineSource.lean), [Kan fillers](GlobalResolutions/AffineKan.lean), [rank-uniform flat correction](GlobalResolutions/AffineManifold.lean), and [edge holonomy](GlobalResolutions/AffineHolonomy.lean) with smooth manifold parameters. |
| *Global L∞-Algebroid Resolutions: Homotopy Invariance and Smooth Coefficient Integration* (December 2026) | The theorems of the [main theorem index](#main-theorem-index). Weak equivalences have [homotopy inverses](../hol-fol/HolFol/PointedCylinders.lean) (Theorem 3.9), [full smooth integration](#full-smooth-integration-as-a-functor) is a simplicial functor to simplicial sheaves (Theorem 5.3) and preserves homotopy equivalences (Theorem 4.5), [geometric resolutions](GlobalResolutions/GeometricResolutions.lean) are coherently unique (Theorem 5.2), [resolutions of singular foliations by vector bundles](#singular-foliations-and-resolutions-by-vector-bundles) give geometric resolutions (Lemmas 3.11 and 10.1), [cohesive modules](GlobalResolutions/CohesiveInvariance.lean) (Theorem 6.4) and [representations up to homotopy](GlobalResolutions/SheafRepresentations.lean) (Theorem 8.3) are homotopy invariant, and the [higher naturality](GlobalResolutions/HigherNaturality.lean) of coefficients is proved for functors with values in a fixed graded ring (Theorem 9.9). A [comparison of resolutions](#resolution-comparison) with a strict presentation. In a common graded frame: the [object and Taylor equations](#the-graded-equation-with-insertions) of the iterated integrals in every simplex dimension, their [normalization on degenerate simplices](#normalization-of-the-integral), the [change of frame](#changing-all-frames-on-one-simplex), and [variable edge transport](#the-edge-as-inverse-transport). For a given split source: the [CE algebra](#the-split-ce-algebra-and-its-differential), its [simplices of smooth forms](#full-simplices-of-a-split-ce-algebra) as a simplicial sheaf, and the [normalized pairing](#normalized-ce-pairing-and-convolution). Over the reals: the [unshuffle coalgebra](#the-real-unshuffle-coalgebra), its [coderivations](#coderivations-of-the-real-suspension), the [equivalence with the Jacobi identities](#décalage-and-jacobi), and the [anchor on cochains](#the-anchor-on-real-cochains). |

In the affine example the scalar cohomology ring is

$$
H^\bullet \cong C^\infty(\mathbb R_y)[u]/(yu),\qquad |u|=2.
$$

The [ring equivalence](GlobalResolutions/AffineCohomology.lean) sends the
class of $\eta$ to $u$. Every odd cohomology group vanishes. The smooth
potential theorem permits any smooth family of prescribed initial values
and applies to families passing through the singular origin.

## Closed two-forms and the full affine equations

[The primitive theorem](GlobalResolutions/AffinePrimitive.lean) takes a smooth
closed relative two-form on a parameter manifold times a closed ordered
simplex, and a center in that simplex. The weighted integral gives one
smooth one-form with $du=\beta$ and zero pullback on the segments from
the center. The [ordered face proof](GlobalResolutions/AffineRootEdge.lean)
covers the center at either endpoint of an edge.
[MCSimplex.flat_solution](GlobalResolutions/AffineMC.lean) uses this
primitive to construct a flat matrix from the original five
Maurer–Cartan equations. For every smooth family of values at the center
it gives the unique potential with these values.

The [triangle example](examples/LeanAffinePrimitive.lean) computes the
primitive of $`3kR\,dR\wedge dT`$ on $0\le T\le R\le 1$. Its period on the
opposite edge is $k$. A smooth family crosses the origin with nonzero
two-form data and identity corrected potential.

The [edge holonomy example](examples/LeanAffineHolonomy.lean) uses
$L=R+T$, base $(r\exp L,0)$ and $`\beta=2\,dR\wedge dT`$. The original
transport from $(1,0)$ to $(1,1)$ has scale $e$ and translation $e^2r$.
At $r=0$ its base is the singular origin and its scale is still $e$.

## Remaining formalization

The full affine comparison needs the signed triangle and tetrahedron
Stokes identities and compatible boundary lifts. The scalar integration
map and the regular-coefficient reconstruction remain open. The general
theory requires the
[geometric inputs](#geometric-inputs) listed at the end of this guide.
Among them are the smooth algebroid and cobar constructions, the localization
as an ∞-category and descent, the internal Kan replacement of simplicial
sheaves, and the gluing of endpoint maps across frames.

## Build and check

Use Git and [elan](https://github.com/leanprover/elan) with the supplied
toolchain and manifest. From `lie-algebroids/` run

```sh
lake exe cache get
lake --wfail build
lake env lean -j1 Audit.lean
```

The package requires the [HolFol package](../hol-fol/README.md) of this repository.
The project pins Lean 4.37.1 and Mathlib at
`58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. [Audit.lean](Audit.lean)
checks the transitive axiom dependencies of all package declarations
and prints the types of selected theorems. To inspect individual
results, import the library in a Lean file.

```lean
import GlobalResolutions

#check GlobalResolutions.Smooth.freeSectionAnchor_eq_fderiv
#check GlobalResolutions.Affine.scalarCohomology_graded
#check GlobalResolutions.Affine.affine_source_data
#check GlobalResolutions.Affine.manifold_flat_correction
#check GlobalResolutions.Affine.simplex_two_form_primitive
#check GlobalResolutions.Affine.MCSimplex.flat_solution
#check GlobalResolutions.Affine.edgeSolution_unique
#check GlobalResolutions.Affine.MCSimplex.gauged_holonomy_matrix
#print axioms GlobalResolutions.Affine.manifold_flat_potential
```

Run any of the [application files](examples/) directly after the build.
The following files cover the singular axis, changes of parameter charts,
noncommuting transport, and identities on graded summands.

```sh
lake env lean examples/LeanAffineFlat.lean
lake env lean examples/LeanAffineManifold.lean
lake env lean examples/LeanAffinePrimitive.lean
lake env lean examples/LeanAffineHolonomy.lean
lake env lean examples/UnitChecks.lean
lake env leanchecker --verbose GlobalResolutions.AffineHolonomy
```

## Results and verification

The current library has **1,158 modules**, including the root module. It
was built from an empty build directory with the pinned dependencies and
without compiler warnings. The axiom guard in [Audit.lean](Audit.lean)
examined 19,931 declarations of all modules and found only `propext`,
`Classical.choice` and `Quot.sound`. The library contains no `sorry`.
The nine [application files](examples/) and the Lean snippet above also
compile. Lean's kernel also accepted the declarations of all modules a
second time, when [Replay.lean](../hol-fol/Replay.lean) sent them to it
one by one:

```sh
lake env lean --run ../hol-fol/Replay.lean .lake/replay.log GlobalResolutions GlobalResolutions
```

The kernel does not check the 19 helper definitions that Lean generates to run
recursive functions (their names end in `_unsafe_rec` or `_impl`). No theorem
depends on them.

The Lean code and this guide were written by AI systems. Lean checks the
proofs, but not the text of this guide or its agreement with the papers.
Those have been reviewed by AI systems and not by an independent human
expert.
The [Lean workflow review](docs/LEAN-WORKFLOW-REVIEW.md) describes how an
earlier version with 340 modules was checked.

The guide below follows the numbering of the December 2026 paper.

## Main theorem index

The table lists the results of *Global L∞-Algebroid Resolutions* whose statements are proved for the
objects of the paper, in an algebraic form or with the restrictions in the last column. The other
sections of this document describe the results on single steps of the proofs.

| Result | Lean | Differences from the paper |
| --- | --- | --- |
| Section 2 and Section 3.1, L∞-algebroids over A by brackets l_n and an anchor, with strict morphisms and reduced ∞-morphisms | [existsUnique_homologicalBrackets_partAnchor, algebroidEquiv](GlobalResolutions/HomologicalAlgebroids.lean), [existsUnique_taylorMaps_eq, algebroidHomEquiv](GlobalResolutions/HomologicalMorphisms.lean), [strictHomLawEquiv](GlobalResolutions/HomologicalStrictMorphisms.lean), [HomologicalAlgebroid.connectiveEquivalence, StrictHomologicalAlgebroid.strictEquivalence](GlobalResolutions/HomologicalCategory.lean) | Modules over A in the degrees i ≥ 0, where A is a commutative algebra over ℝ without differential. These objects with both kinds of morphisms agree with the connective L∞-algebroids of the HolFol package. |
| Proposition 3.3, connective polynomial presentation | [kanComplex_sHom](../hol-fol/HolFol/KanMapping.lean), [homotopyCategoryEquivalence, geometricHomotopyCategoryEquivalence, strictLocalizationHomEquiv](../hol-fol/HolFol/StrictLocalization.lean) | Modules over A. The mapping spaces are Kan complexes. The presentation of the localization is proved for the homotopy categories; the higher homotopy groups of the mapping spaces are not compared. The description of a vertex by the cobar construction is not included. |
| Lemma 3.6, polynomial dictionary | [mapPolyIsoTensor, nonempty_edge_iff_joinedByCylinder](../hol-fol/HolFol/CochainTensor.lean) | Modules over A. |
| Example 3.7, an unpointed cylinder identifies extra maps | [exists_unpointedCylinder, exists_joinedByUnpointedCylinder_and_not_homotopic](GlobalResolutions/UnpointedCylinder.lean), [LInfAlgebroidCat.exists_unpointedCylinder](../hol-fol/HolFol/UnpointedCylinder.lean) | The vector field f d/dx is given by its coefficient f, and [every derivation of the smooth functions on the line has this form](GlobalResolutions/RealLineDerivations.lean). The polynomial forms are the left tensor factor. |
| Theorem 3.9, homotopy inverses | [exists_cylinderEquiv_of_iso_strictLocalization, IsWeakEquiv.exists_homotopyInverse_cylinder](../hol-fol/HolFol/PointedCylinders.lean), [exists_homotopyEquiv_of_iso_strictLocalization](../hol-fol/HolFol/StrictLocalization.lean) | Modules over A. The localization is the ordinary one, the homotopy category of the localization as an ∞-category. |
| Lemma 3.10, signed transport of the bracket structure | [algebroidLaw_signedBrackets, suspension_signedBrackets, suspension_differential_signedBrackets, wordsEquiv_coderivation_signedBrackets, algebroidHomLaw_signedTaylorMaps, suspension_signedTaylorMaps, coalgebraMap_signedTaylorMaps, signedTransportMap_comp, suspension_signedTaylorMaps_singleton, signedTaylorMaps_eq_zero_iff](GlobalResolutions/SignedTransport.lean) | Modules over A. The coalgebras contain the empty word, and a reduced morphism is one that preserves the empty word and the counit. The converse is also proved ([existsUnique_signedBrackets_eq, existsUnique_signedTaylorMaps_eq](GlobalResolutions/SignedTransport.lean)). |
| Lemma 3.11, the strict augmentation | [IsBundleResolution.isGeometricResolution, IsBundleResolution.exists_geometricResolution](GlobalResolutions/BundleResolutions.lean), [LInfAlgebroidCat.IsResolution.augmentation](../hol-fol/HolFol/Resolutions.lean) | The brackets are given on the modules of global sections. The ranks of the bundles are constant. |
| Section 4.1 and Lemma 4.1, full smooth integration as a functor to simplicial sheaves | [integrationFunctor, integration_isSheaf](GlobalResolutions/CochainIntegration.lean), [integrationIso](GlobalResolutions/CochainComparison.lean) | Modules over A. |
| Section 4.2, the germ points and the stalks | [isConservativeFamilyOfPoints_germPoint, isColimitGermCocone, epi_iff_exists_local_lift](GlobalResolutions/GermPoints.lean), [preservesFiniteLimits_stalk, preservesColimits_stalk](GlobalResolutions/SimplicialStalks.lean) | The balls have the radii 1/(n+1) for the maximum norm instead of 1/r for the euclidean norm. The two systems are cofinal. |
| Section 4.2, matching objects, cotensors and their stalks | [isLimitMatchingCone, isLimitMatchingConeLE, exists_finCategory_matching_iso_lim, bijective_matchingFiber](GlobalResolutions/MatchingObjects.lean), [cotensorIsoMatching, cotensorStalkIso](GlobalResolutions/SheafCotensors.lean) | The matching object is defined by its sections Hom(K, X(U)). It is proved to be the limit over the category of all simplices of K and, for a finite K, a finite limit. |
| Section 4.2, locally Kan objects and local fibrations in terms of horn maps | [local_lifting_tfae, isLocalFibration_iff_epi_relativeHornMap, isLocallyKan_iff_epi_hornMap](GlobalResolutions/LocalFibrations.lean), [isPullback_iff_stalk, isLocalFibration_pullbackObjObj_π](GlobalResolutions/LocalFibrationClosure.lean) | The weak equivalences of simplicial sheaves are not included. |
| Theorem 4.2, the general part and the case of simplicial sets | [CategoryOfFibrantObjects, CategoryOfFibrantObjects.of_functors](GlobalResolutions/FibrantObjects.lean), [WeakHomotopy.relative_cotensor_rule](GlobalResolutions/KanFibrations.lean), [WeakHomotopy.categoryOfFibrantObjects](GlobalResolutions/KanComplexes.lean), [WeakHomotopy.IsDetectedBy.categoryOfFibrantObjects](GlobalResolutions/StalkwiseFibrantObjects.lean) | Proved for Kan complexes, and for a category with finite limits whose fibrations, weak equivalences and fibrant objects are detected by functors to simplicial sets that preserve finite limits and commute with the path spaces. The application to simplicial sheaves and their stalks is not included. |
| Proposition 4.3, facts used in its proof | [exInfty, kanComplex_exInfty, anodyneExtensions_toExInfty, preservesFiniteLimits_exInfty, preservesFilteredColimits_exInfty, toExInfty_app_zero_bijective, isIso_toExInfty_of_isConstant, isHomotopyEquivalence_exInfty_map, isWeakHomotopyEquivalence_toExInfty, isWeakHomotopyEquivalence_iff_isHomotopyEquivalence_exInfty_map](GlobalResolutions/ExInfinity.lean), [exists_horn_filler](GlobalResolutions/ExHorns.lean), [strongAnodyneExtensions_toEx](GlobalResolutions/ExAnodyne.lean), [exIsoMatching, exStalkIso](GlobalResolutions/SheafEx.lean), [sectionwiseStalkIso](GlobalResolutions/SectionwiseFunctors.lean) | The facts on simplicial sets, and the stalks of the functor Ex for simplicial sheaves. The proposition itself is not proved. |
| Lemma 4.4, homotopies of full smooth integration | [integrationHomotopy, integrationEquiv_integrationHomotopy](GlobalResolutions/IntegrationInvariance.lean) | Modules over A. The homotopies between the L∞-morphisms have polynomial coefficients. |
| Theorem 4.5, homotopy invariance of full smooth integration | [exists_homotopyInverse_integrationMap, isSimplicialHomotopyEquiv_integrationMap, isHomotopyEquivOver_integrationMap_of_isGeometricResolution](GlobalResolutions/IntegrationInvariance.lean) | Modules over A. The composition with the internal Kan replacement is not included. |
| Proposition 4.6, connective fibrations are not preserved | [exists_isConnectiveFibration_not_isLocalFibration, not_isLocalFibration_replacement](GlobalResolutions/IntegrationFibrations.lean) | The internal Kan replacement R is not constructed. The theorem holds for Int and for the composition of Int with every functor R on simplicial sheaves with a natural map S → R(S) that is an isomorphism for constant simplicial sheaves and a monomorphism on vertices. The proof in the paper uses only these two properties of R. |
| Proposition 4.7, the fibrant slice, general part | [FibrantSlice.categoryOfFibrantObjects, FibrantSlice.isTerminalId, FibrantSlice.nonempty_isLimit_binaryFan_iff, PathMap.isGood_verticalPathObject](GlobalResolutions/FibrantSlices.lean), [FibrantSlice.isInfinityLocalization_comp_iff, FibrantSlice.exists_isMarkedHomotopyEquivalence](GlobalResolutions/InfinityLocalizations.lean) | For an arbitrary category of fibrant objects. For the vertical paths the path objects have to be compatible in the sense explained below. The application to simplicial sheaves is not included. |
| Theorem 4.8, the functor T_B, general part | [mappingPathFunctor, mappingPathFunctor.weakEquivalence_map_iff, mappingPathFunctor.le_inverseImage_comp](GlobalResolutions/FibrantSlices.lean) | For an arbitrary category of fibrant objects. The composition with the integration functor is not included. |
| Lemma 5.1, constant injective-anchor cotensors | [LInfAlgebroidCat.isIso_cotensorConstHom_ofDerivations, LInfAlgebroidCat.cotensorConstIso, LInfAlgebroidCat.tensorHomEquivOfSubsingleton](../hol-fol/HolFol/ConstantCotensor.lean) | For every graded-commutative dg algebra of parameters with 1 ≠ 0. This covers the polynomial forms on every nonempty finite simplicial set; the package constructs them for the simplices and the horns. The algebra of forms on the empty simplicial set is zero. In this case the algebroid of all derivations of A has the universal property of the cotensor. |
| Theorem 5.2, coherent uniqueness | [coherent_geometric_resolutions](GlobalResolutions/GeometricResolutions.lean) | Modules over A. |
| Theorem 5.3, full smooth integration as a simplicial functor | [geometricIntegration, geometricIntegration_value_map, geometricIntegration_value_constant](GlobalResolutions/SimplicialIntegration.lean), [sheafMappingIso](GlobalResolutions/SheafCopower.lean), [sheafMappingIsoProduct](GlobalResolutions/SheafProducts.lean) | Modules over A. |
| Theorem 6.4, cohesive modules | [isQuasiEquivalence_cePull, isQuasiEquivalence_cePull_isRegular, isQuasiEquivalence_of_isResolution](GlobalResolutions/CohesiveInvariance.lean) | Modules over A. |
| Definition 7.2 and Proposition 7.3, representations up to homotopy | [SheafRep](GlobalResolutions/SheafRepresentations.lean), [Rep](GlobalResolutions/Representations.lean) | The ranks of the bundles are constant. |
| Section 7.3 and Proposition 7.4, the Hom-sheafified category | [RepSh, RepSh.homComplexIso](GlobalResolutions/SheafifiedRepresentations.lean) | The ranks of the bundles are constant. |
| Theorem 8.3, homotopy invariance of representations | [SheafRep.isQuasiEquivalence_pullback, SheafRep.isQuasiEquivalence_pullback_regular](GlobalResolutions/SheafRepresentations.lean) | The ranks of the bundles are constant. |
| Corollary 8.4, representations and weak equivalences | [isQuasiEquivalence_pullback_integrationMap](GlobalResolutions/IntegrationInvariance.lean) | L∞-algebroids with modules over A. The ranks of the bundles are constant. |
| Corollary 8.5, coefficients on geometric resolutions | [isQuasiEquivalence_pullback_integrationMap_of_isGeometricResolution](GlobalResolutions/IntegrationInvariance.lean) | L∞-algebroids with modules over A. The ranks of the bundles are constant. |
| Lemma 9.8, higher prism identities | [Raw.higherPrisms](GlobalResolutions/HigherPrism.lean) | The values lie in a fixed graded ring. |
| Theorem 9.9, higher coefficient naturality | [HigherNaturality.coherence, HigherNaturality.edge_inverse, HigherNaturality.edge_inverse_closed](GlobalResolutions/HigherNaturality.lean) | For an arbitrary family functor with values in a fixed graded ring. |
| Lemma 10.1, global sections of bundle resolutions | [finite_projective_resolution_of_isSheafMap, IsBundleResolution.finite_projective_resolution](GlobalResolutions/BundleResolutions.lean) | The manifold does not have to be compact. The ranks of the bundles are constant. |
| Corollary 10.2, consequences for global resolutions | [IsBundleResolution.coherent_geometric_resolutions, SingularFoliation.isQuasiEquivalence_cePull, SingularFoliation.isQuasiEquivalence_pullback_integrationMap](GlobalResolutions/BundleResolutions.lean) | The first two sentences and the statements on cohesive modules and on representations, without compactness. The statements on the integration diagram and on coefficient integration are not proved. The ranks of the bundles are constant. |

## Smooth anchors and the affine example

[BodyAnchor](GlobalResolutions/BodyAnchor.lean) identifies weight-one words in
positive generators with individual generators of weight one. In a local
frame, the degree-one part of the CE algebra has one smooth coefficient
per such generator. For any real derivation into this coefficient module,
`Smooth.body_anchor` recovers the vector fields from the derivatives of
the chart coordinates. The base chart is any open subset of a finite real
coordinate space. Its dimension can be zero, and the anchor rank may vary.
The proof uses [a segment integral](GlobalResolutions/SmoothDivision.lean)
and a cutoff to work on arbitrary open charts.

[FiniteAnchor](GlobalResolutions/FiniteAnchor.lean) treats arbitrary
generator sets. Every image of a smooth function is supported on the
finite union of the supports of the coordinate images. Thus
`Smooth.freeSectionAnchor` takes all families of section coefficients
and is linear over the chart algebra. It agrees with `Smooth.sectionAnchor`
in finite frames. At each point `Smooth.fiberAnchor` is a real linear map
into the tangent space. Acting on a function gives its Fréchet derivative
on this vector.

[AffineResolution](GlobalResolutions/AffineResolution.lean) proves the exact
sequence of global smooth sections in the affine source data.
The map sends a pair $(a,b)$ to $(xa+yb)\partial_x$. Its kernel is the
image of the injection $c\mapsto(-yc,xc)$. The same
[smooth division and primitive](GlobalResolutions/AffineFunctions.lean)
work on both axes and at the origin. Exactness here concerns sections.
At the origin $d_2$ and the anchor into the tangent space both vanish.

[AffineCE](GlobalResolutions/AffineCE.lean) uses the normal form
$p+a\theta_1+b\theta_2+c\theta_1\theta_2$, where each coefficient is a
finite polynomial in $\eta$ with smooth coefficients on the entire plane.
The proofs derive the generator equations, the graded Leibniz rule and
$Q^2=0$ for arbitrary cochains.
[AffineCohomology](GlobalResolutions/AffineCohomology.lean) takes the
quotient of the cycle subring by the ideal of actual differentials.
Restriction of $p$ to $x=0$ gives the ring equivalence
$H^\bullet\cong C^\infty(\mathbb R_y)[u]/(yu)$ in the
scalar CE proposition.
[AffineGrading](GlobalResolutions/AffineGrading.lean) proves preservation
of all homogeneous components in both directions, with $[\eta]$ mapping
to $u$ in degree two. All odd classes vanish.

[AffineSource](GlobalResolutions/AffineSource.lean) collects the affine
source proposition from both September manuscripts. It proves that the
boundary differentiates to $d_2$ and that the infinitesimal action and
the CE differential on functions give the same anchor.

* [AffineExponential](GlobalResolutions/AffineExponential.lean) computes
  the matrix exponential by integrating its derivative. The same integral
  works at $y=0$. [AffineBoundary](GlobalResolutions/AffineBoundary.lean)
  proves the crossed-module laws. The second isotropy is the entire additive
  real line at the origin and the trivial subgroup at every other point.
* [AffineCells](GlobalResolutions/AffineCells.lean) gives the strict
  compositions, interchange and the two tetrahedron pastings.
  [AffineSmoothCells](GlobalResolutions/AffineSmoothCells.lean) checks
  smoothness on composable families. The scalar remains part of a cell at
  the origin, where its image under the boundary loses that information.
* [AffineCoordinates](GlobalResolutions/AffineCoordinates.lean) identifies
  the ordered simplices in degree $n$ with
  $`\mathbb R^2\times\mathrm{Aff}_+(1)^n\times\mathbb R^{\binom n2}`$.
  The formulas work with any choice of root. Smoothness is expressed in
  these global charts and proved equivalent to smoothness of all components.
* [AffineDuskinHorn](GlobalResolutions/AffineDuskinHorn.lean) constructs
  the matching space of compatible facets. In the charts at the distinguished
  vertex the horn map is a split linear projection. The proofs give a
  surjective differential, smooth fillers and uniqueness above degree two.
  [AffineKan](GlobalResolutions/AffineKan.lean) identifies maps out of
  Mathlib's standard horns with the matching data. It proves the Kan property
  and higher uniqueness for the simplicial set and for families smooth on
  a real normed parameter space.

[AffineFlatMatrix](GlobalResolutions/AffineFlatMatrix.lean) proves the
rank-uniform flat correction in both September manuscripts. For smooth
Maurer–Cartan data with a given primitive $du=\beta$, subtracting
$Z_\sigma u$ from $A$ preserves the base equation and gives
zero matrix curvature, including at $x=y=0$. For a flat form the
[potential](GlobalResolutions/AffinePotential.lean) uses two segment
integrals. Its prescribed value multiplies on the right. The proof of
uniqueness applies to every solution of $`dg\,g^{-1}=A'`$ on the domain.

[AffinePoincare](GlobalResolutions/AffinePoincare.lean) proves the radial
primitive identity for closed **one-forms** with smooth extensions on
convex sets with unique differentials. For smooth flat pairs and smooth
initial values, [AffineFlatFamily](GlobalResolutions/AffineFlatFamily.lean)
gives the unique potential on every closed ordered simplex, including
dimension zero. Its two entries extend smoothly in the simplex and
parameter variables together. The parameter domain here can be any
subset of a finite-dimensional real normed space.

[AffineParameter](GlobalResolutions/AffineParameter.lean) proves that
joint local smooth extensions in the parameter and simplex variables
are equivalent to smooth extensions in parameter charts. Here the
parameter manifold is finite-dimensional and has no boundary.
[AffineManifold](GlobalResolutions/AffineManifold.lean) gives one potential
on the entire parameter manifold, compatible with reparameterization.
`manifold_flat_potential` treats smooth flat pairs on convex sets with
unique differentials and smooth prescribed initial values. With a primitive
$du=\beta$, `manifold_flat_correction` gives the corrected equations,
joint smoothness, uniqueness at the prescribed initial value and the
base orbit in all simplex dimensions.

The [two-form primitive](GlobalResolutions/AffinePrimitive.lean) constructs
the required one-form directly from a closed relative two-form. For a
fixed center $o$, it integrates

```math
u_z(w) = \int_0^1 t\,\beta_{o+t(z-o)}(z-o,w)\,dt.
```

[AffineTwoPoincare](GlobalResolutions/AffineTwoPoincare.lean) proves the
identity $du=\beta$ with Mathlib’s exterior derivative on the closed
simplex. The proof uses closedness only along the segment. The primitive
depends smoothly on the parameter manifold, and its [pullback to each
incident edge](GlobalResolutions/AffineRootEdge.lean) vanishes for either
endpoint as center. [MCSimplex.flat_solution](GlobalResolutions/AffineMC.lean)
applies the correction to the original five Maurer–Cartan equations with
this same primitive.

[AffineEdgeODE](GlobalResolutions/AffineEdgeODE.lean) constructs transport
directly from the two original forms on an oriented segment $p\to q$.
It proves $P'=A(\dot\gamma)P$, $P(0)=1$ and smooth dependence on time and
the parameter manifold through both endpoints. The
[uniqueness proof](GlobalResolutions/AffineEdgeMatrix.lean) works against
arbitrary real $2\times 2$ matrix solutions.

With $g(o)=1$, $m=\sigma(o)$ and the primitive $u$ based at $o$,
[MCSimplex.gauged_holonomy_matrix](GlobalResolutions/AffineHolonomy.lean)
identifies this transport at time one as

```math
g(q)\exp\!\left(Z_m\int_{[p,q]}u\right)g(p)^{-1}.
```

The same formula holds up to each intermediate time. The action takes
$\sigma(p)$ to $\sigma(q)$. Reversing the segment gives the inverse, and
a constant segment gives the identity. The rooted composition law uses
the negative opposite-edge integral. Relating it to the triangle integral
of $\beta$ and proving the tetrahedron identity remain open.

The local anchor argument starts in coordinates. Its use for abstract
bundles still requires the local CE presentation and the transition maps.
For the affine example, the comparison from smooth MC simplices to the
strict Lie 2-groupoid, the scalar integration map and the reconstruction
of regular coefficients are further obligations.

## Resolution comparison

[Lemma 3.1](GlobalResolutions/ProjectiveLifting.lean) has a linear part. A bounded-below chain
complex in an abelian category has the lifting property against all degreewise epic
quasi-isomorphisms exactly when its terms are projective. The test maps can have unbounded
source and target. [LinearComparison](GlobalResolutions/LinearComparison.lean) constructs
homotopy inverses for anchored comparisons of projective resolutions. The anchor is monic on
the resolved object.

[The cotensor calculation](GlobalResolutions/Cotensor.lean) proves the underlying vector-space
isomorphism of Lemma 5.1 by tensoring over a field and evaluating at a functional taking the
unit to one. It also treats the zero space of forms and gives the kernel splitting for a general
anchor. [ConstantCotensor](../hol-fol/HolFol/ConstantCotensor.lean) proves the lemma for
the L∞-algebroids themselves. Constant extension is a strict isomorphism and commutes with the
change of parameters, and the cotensor lies in negative degrees.
[Frame.ofDiagram](GlobalResolutions/Matching.lean) represents maps from simplices and boundaries
by strict maps using Yoneda and limits over the categories of elements of the test simplicial
sets.

[coherent_resolutions](GlobalResolutions/Resolutions.lean) proves the implications of Theorem
5.2 for a nonempty simplicial category with the stated strict presentation. It assumes a
faithful carrier with a natural anchor, the linear description of the target cotensors, the
mapping-space identifications, cofibrant representing objects and preservation of strict
trivial fibrations by relative cotensors. From the augmented quasi-isomorphisms it derives the
lifting property, compatibility with the augmentations, Kan contractions of the homs, inverse
edges and a Kan contraction of the coherent nerve.
[The nerve argument](GlobalResolutions/CoherentNerve.lean) fills boundaries directly by gluing
flags of paths on proper faces and across composition cuts.

[coherent_geometric_resolutions](GlobalResolutions/GeometricResolutions.lean) proves Theorem 5.2
for the geometric resolutions themselves. Let A be a commutative algebra over a field of
characteristic zero, for example the smooth functions on a manifold, and let 𝔣 be a module of
derivations of A. The objects are the L∞-algebroids over A on connective graded projective modules
with finitely generated homogeneous parts whose anchor is a quasi-isomorphism to 𝔣. Their length
can be infinite. The simplices of the mapping spaces are the L∞-morphisms over the polynomial
forms on the standard simplices. If 𝔣 has such a resolution, then the mapping spaces are
contractible Kan complexes, every morphism has a homotopy inverse, the coherent nerve is a
contractible Kan complex, and the simplices of the mapping spaces commute with the augmentations.

[nonempty_geometricResolution](GlobalResolutions/GeometricResolutions.lean) constructs a geometric
resolution from an exact complex of finitely generated projective modules that ends in 𝔣, when 𝔣
is closed under the commutator. [nonempty_iso_mapPoly](GlobalResolutions/GeometricResolutions.lean)
gives the description of the mapping spaces in the paper: the n-simplices are the L∞-morphisms over
A from X to the connective cover of the constant-anchor cotensor of Y by the forms on the n-simplex.
The L∞-algebroids, their simplicial category and the extension of morphisms from the boundary of a
simplex are in the [HolFol package](../hol-fol/README.md).

The same package contains two results on arbitrary L∞-algebroids over A on graded projective modules
in negative degrees of the shifted grading, which are the connective ones.
[IsWeakEquiv.exists_homotopyInverse](../hol-fol/HolFol/HomotopyInverse.lean) is the first
part of Theorem 3.9. An L∞-morphism whose first Taylor coefficient is a quasi-isomorphism has a
homotopy inverse. The homotopies are L∞-morphisms over the polynomial forms on the interval.
[WeaklyEquivalent.exists_homotopyEquiv](../hol-fol/HolFol/HomotopyInverse.lean) is the
second part. Let X and Y be joined by a zigzag of such morphisms between connective L∞-algebroids,
whose modules need not be projective. Then there are homotopy equivalences from X to Y and back.

The paper assumes that X and Y are equivalent in the localization of the category of connective
L∞-algebroids and strict morphisms at the quasi-isomorphisms.
[StrictLocalization](../hol-fol/HolFol/StrictLocalization.lean) proves the theorem in this
form for the ordinary localization, where two objects are isomorphic if and only if they are joined
by a zigzag of strict quasi-isomorphisms. It also shows that this localization is the category whose
objects are the connective L∞-algebroids on graded projective modules and whose morphisms are the
components of the polynomial mapping spaces. These [mapping
spaces](../hol-fol/HolFol/KanMapping.lean) are Kan complexes, so one homotopy is enough for
each composition. If the homogeneous parts of X and Y are finitely generated, then the homotopies
are the [pointed polynomial cylinders](../hol-fol/HolFol/PointedCylinders.lean) of the
paper, with values in the tensor product of the polynomial forms on the interval and the
Chevalley–Eilenberg algebra.

Lemma 3.6 is in the file [CochainTensor](../hol-fol/HolFol/CochainTensor.lean). If the
homogeneous parts of X and Y are finitely generated and projective, then the polynomial mapping
space is the simplicial set of the pointed homomorphisms from the Chevalley–Eilenberg algebra of Y
to the tensor product of the polynomial forms with the Chevalley–Eilenberg algebra of X.

[cotensor_resolutions_over_ring](GlobalResolutions/RingComparison.lean) derives the relative
trivial-fibration property and uniqueness over the resolved object. The strict category has a
faithful pullback-preserving functor to complexes over a commutative algebra. The anchor target
and resolved object are concentrated in degree zero, and the latter has injective anchor.
After [restriction of scalars](GlobalResolutions/ScalarRestriction.lean), the cell and
matching objects must be [constant-anchor tensor pullbacks](GlobalResolutions/RelativeTensor.lean)
with compatible restriction, epic on the parameter complexes. The proof splits the acyclic
kernel over the field, tensors its contraction, and uses two pullbacks. It works for unbounded
complexes with the direct-sum total tensor.

[SliceTensor](GlobalResolutions/SliceTensor.lean) constructs the pullbacks for complexes over a
field with an anchor to a fixed complex T. For any T, every object in the slice lifts
against degreewise epic quasi-isomorphisms. The cotensor by the zero complex is terminal.
For constant extension, let both Z and T be concentrated in degree zero, with the anchor
from Z to T injective in that degree. If a chain map from the parameter complex to the
tensor unit retracts the chosen unit map, constant extension is an isomorphism in the slice.

## Polynomial parameter complexes

The [real polynomial de Rham complex](GlobalResolutions/PolynomialDeRham.lean) uses polynomial
alternating fields modulo vanishing on affine faces and their tangent vectors.
[Eliminating coordinate zero](GlobalResolutions/PolynomialCoordinates.lean) gives the cochain
complex in n independent real coordinates. A form of exterior degree p has chain degree −p.
Every simplex operator acts by pullback along its barycentric map.

[Facet extension](GlobalResolutions/FacetExtension.lean) corrects one facet at a time.
The proof multiplies each pullback by a barycentric coordinate to keep its trace zero on the
previously corrected facets. [The boundary theorem](GlobalResolutions/PolynomialBoundary.lean)
proves degreewise surjectivity of restriction onto the limit over all boundary simplices,
including degeneracies. The restriction commutes with the differential. The construction
chooses fillers separately in each degree.

[Polynomial cotensors](GlobalResolutions/PolynomialCotensor.lean) give the relative lift in
the slice of real complexes. The constant isomorphisms for a cell and a nonempty boundary
assume a monic anchor between degree-zero complexes. The empty boundary has zero forms, and
its cotensor is terminal in the slice.

## Matching over a common anchor

[BoundaryIndex](GlobalResolutions/BoundaryIndex.lean) proves that the full subcategory of
degree-n simplices is finite and initial in the category of elements of the boundary of
the n-simplex. [TensorExact](GlobalResolutions/TensorExact.lean) proves that tensoring
on the left by an unbounded complex of vector spaces preserves finite limits. It splits
the short exact sequence in each coefficient degree before forming the total direct sums.

For an arbitrary chain map X → T of real complexes, [the boundary cone](GlobalResolutions/AnchoredLimit.lean)
has vertex the cotensor by the compatible boundary forms. It is a limit in the slice over T.
[The natural isomorphism](GlobalResolutions/AnchoredMatching.lean) from the chosen
matching object respects all projections and restriction from the cell. For the interval the
[two projections](GlobalResolutions/AnchoredInterval.lean) give the pullback X ×_T X.

[The mapping-space proof](GlobalResolutions/AnchoredMapping.lean) works over any anchor
complex T. For every Q over T, a degreewise epic quasi-isomorphism Y → Z induces a map
of polynomial mapping spaces with the right lifting property for every simplicial inclusion.
Given Q → Z with Z → T monic, the mapping space to Z is isomorphic to the point.
The mapping space to Y is Kan and contractible, and its postcomposition with Y → Z is constant.
When Z is concentrated in degree zero, a quasi-isomorphism Y → Z is automatically epic.

[resolutions_of_cells](GlobalResolutions/CellComparison.lean) applies the comparison in
a strict category with pullbacks, faithful pullback-preserving sections over a commutative
real algebra and a terminal object whose anchor is invertible. The resolved complex and
anchor target are concentrated in degree zero, with injective anchor on the resolved complex.
For hom types in Lean universe zero, the [cell squares and simplex operators](GlobalResolutions/CellIdentification.lean)
determine the [matching squares and restriction](GlobalResolutions/StrictMatching.lean).
The proof uses finite-limit preservation by the functor to the slice. The earlier
[polynomial_resolutions](GlobalResolutions/PolynomialComparison.lean) takes both squares
and their compatibility as inputs.

To apply the strict presentation to algebroids one needs a simplicial diagram with degree-zero
constants, the products of forms and algebroid operations on polynomial cells, and the augmented
resolutions with cofibrant representing objects. The theorem resolutions_of_cells assumes a nonempty
simplicial category and identifications of its mapping spaces with the represented ones, and its
augmentation identity is for represented postcomposition. The theorem on
[geometric resolutions](GlobalResolutions/GeometricResolutions.lean) does not use the strict
presentation, and its augmentation identity is for the composition in the simplicial category.

## Evaluation and coefficients

[The real simplex functor](GlobalResolutions/Barycentric.lean) and [enriched
evaluation](GlobalResolutions/EnrichedAction.lean) give the parameter calculation of Theorem 5.3 at
a test object, given a category with binary products and a functor on the real simplices. [Theorem
6.1](GlobalResolutions/LinearTransport.lean) is treated for time-dependent elements in a fixed real
Banach algebra. The proofs construct transport on a compact interval, give the finite Dyson formula
for a closed nilpotent filtration and derive intertwining from the commutator equation. The
[interval contraction](GlobalResolutions/Cylinder.lean) uses continuous linear differentials.
Theorem 5.3 itself is proved [below](#full-smooth-integration-as-a-functor).

[Normalized cochains](GlobalResolutions/Normalized.lean) implement the signed product, inner
faces, twisted differential, prism, finite gauge inverse and Hom-complex homotopy equivalence
of Sections 7 and 8. The model uses a fixed graded coefficient ring with parity and a lower
degree bound. [Framed plots](GlobalResolutions/Plots.lean) test regularity at the two
vertices. [The matrix specialization](GlobalResolutions/MatrixComparison.lean) uses finite
graded matrices and entrywise smoothness on real charts. Closed idempotents select mixed Hom
summands.
[comparison_on_Homs and comparison_on_objects](GlobalResolutions/ResolutionCoefficients.lean)
use the local extension conclusion of Theorem 5.2 and an enriched action respecting plots and
fixing constant vertices. They give chain homotopy equivalences and closed isomorphisms for strictly unital
twisting cochains in this model. Representations on graded vector bundles are treated
[below](#representations-up-to-homotopy).

## Cohesive modules

Let A be a commutative algebra over the real numbers, for example the smooth functions on a
manifold, and let B be a commutative dg algebra with a homomorphism from A to its part of degree
zero. A [cohesive module](GlobalResolutions/CohesiveModule.lean) over B is a graded finitely
generated projective A-module V with a flat superconnection on the tensor product of V and B over A.
The morphisms are the right B-linear maps. Their complexes form a dg category, and a homomorphism of
dg algebras which is the identity on functions acts by extension of scalars. The main example is the
[Chevalley–Eilenberg algebra](../hol-fol/HolFol/CochainCdga.lean) of an L∞-algebroid X over
A. Its cohesive modules are the cohesive modules over X.

[isQuasiEquivalence_cePull](GlobalResolutions/CohesiveInvariance.lean) proves Theorem 6.4 for
modules over A. Let X and Y be L∞-algebroids in negative degrees on graded projective modules, and
let F be an L∞-morphism from X to Y whose first Taylor coefficient is a quasi-isomorphism. Then the
extension of scalars along the pull-back of cochains is a quasi-equivalence from the cohesive
modules over Y to those over X. The same holds for the full subcategories of the
[regular](GlobalResolutions/CohesiveInvariance.lean) ones, where the cohomology of the internal
differential on the fibres has locally constant rank. Between two resolutions of a module of
derivations there is an L∞-morphism, and every such morphism has this property
([isQuasiEquivalence_of_isResolution](GlobalResolutions/CohesiveInvariance.lean)). The modules of X
and Y need not be finitely generated, and their degrees need not be bounded.

The proof uses polynomial homotopies and no parallel transport. The homotopy inverse of F from
Theorem 3.9 gives [pointed homotopies](../hol-fol/HolFol/CochainCylinder.lean) between
homomorphisms of the Chevalley–Eilenberg algebras. Homomorphisms with a pointed homotopy have
[extensions of scalars](GlobalResolutions/CohesiveHomotopy.lean) which are isomorphic on each object
by a closed isomorphism of degree zero, and a homomorphism with an inverse up to pointed homotopies
induces a [quasi-equivalence](GlobalResolutions/CohesiveEquivalence.lean). The jointly smooth
homotopies of Section 6, which need not be pointed, are not treated.

## Singular foliations and resolutions by vector bundles

Let M be a finite-dimensional Hausdorff manifold. A [singular
foliation](GlobalResolutions/SingularFoliations.lean) on M is a sheaf of modules of vector fields
over the smooth functions which is locally finitely generated and closed under the Lie bracket. Its
global sections form a module 𝔣 of [derivations of the smooth
functions](GlobalResolutions/VectorFieldDerivations.lean), which is closed under the commutator. If
M has no boundary, every derivation of the smooth functions is a vector field.

Let M also be σ-compact, for example second countable. The sections of a vector bundle of constant
finite rank are a [finitely generated projective module](GlobalResolutions/BundleSections.lean), and
a sequence of smooth bundle maps is [exact on the sheaves of
sections](GlobalResolutions/SectionExactness.lean) if and only if it is exact on the global
sections. Hence the global sections of a [resolution of a singular foliation by vector
bundles](GlobalResolutions/BundleResolutions.lean) form a resolution of 𝔣 by finitely generated
projective modules (Lemma 10.1). They have the structure of a geometric resolution (Lemma 3.11), and
the geometric resolutions of 𝔣 are unique in the sense of Theorem 5.2. Each morphism between two of
them gives a quasi-equivalence of the dg categories of cohesive modules. The paper assumes that M is
compact or that the bundles are pulled back from a compact manifold. For bundles of constant rank
this is not needed.

## Representations up to homotopy

Let M be a manifold. A [smooth simplicial set](GlobalResolutions/BundleCochains.lean) over M is a
simplicial set with a map from its vertices to M and with smooth families of simplices.
[Rep](GlobalResolutions/Representations.lean) is the dg category of its representations up to
homotopy (Definition 7.2 and Proposition 7.3). An object is a graded vector bundle on M with a
strictly unital smooth cochain $r$ of total degree one which satisfies $\delta r+r\star r=0$. The
value of a cochain on a simplex is a linear map from the fibre at the last vertex to the fibre at
the first vertex, and the values of $r$ on the edges are
[quasi-isomorphisms](GlobalResolutions/FiberComplex.lean).

[SheafRep](GlobalResolutions/SheafRepresentations.lean) is the same dg category for a presheaf of
simplicial sets on the category of the open subsets of the spaces $\mathbb R^d$. Here a cochain
assigns smooth maps of vector bundles over U to the simplices over U. The values on the simplices
over the point give an isomorphism from this dg category to the dg category Rep of a smooth
simplicial set.

[SheafRep.isQuasiEquivalence_pullback](GlobalResolutions/SheafRepresentations.lean) proves Theorem
8.3. Let f from X to Y and g from Y to X be morphisms of simplicial presheaves over M, with
homotopies from both compositions to the identities, relative to the constant simplices on the
vertices. Then the pull-back along f is a quasi-equivalence. If the vertices are the smooth maps to
M, the same holds for the [regular representations](GlobalResolutions/SheafRepresentations.lean).
Neither a filling condition nor the sheaf condition is needed.

Two examples connect the definitions with other parts of the package. Full smooth integration is a
[simplicial presheaf](GlobalResolutions/CochainSimplicialPresheaf.lean) whose vertices are the
smooth maps to the manifold, see [below](#full-smooth-integration-as-a-functor). The [trivial
bundle](GlobalResolutions/TrivialRepresentation.lean) with a given fibre is a representation of
every smooth simplicial set, and its endomorphisms are the smooth normalized cochains with the
alternating sum over the faces as differential.

[RepSh](GlobalResolutions/SheafifiedRepresentations.lean) is the Hom-sheafified dg category of
Section 7.3. Let S be a simplicial presheaf with a morphism to the smooth simplices of M, its base
maps. For an open subset O of M let S|O consist of the simplices whose entire base image lies in O.
The complex of morphisms from A to B in RepSh consists of the global sections of the sheaf that
belongs to the presheaf of complexes Hom(A|O, B|O) on M. These complexes form a dg category with the
same objects (Proposition 7.4). A morphism can be given by an open cover of M and by cochains on the
restrictions to its members that agree locally on the intersections; the differential, the
composition and the pull-backs are those of the cochains.

[RepSh.isQuasiEquivalence_pullback](GlobalResolutions/SheafifiedRepresentations.lean) is the
homotopy invariance of this category. In addition to the hypotheses of Theorem 8.3 the homotopies
have to preserve the base maps. This is the step in the proof of Corollary 8.4 that concerns the
sheafified complexes. Also here there is a version for the regular representations. The homotopies
that belong to a weak equivalence of L∞-algebroids are constructed
[below](#full-smooth-integration-as-a-functor).

The bundles have constant rank in each degree. If M has several components, the paper also admits
ranks which depend on the component.

## Full smooth integration as a functor

Let X be an L∞-algebroid over the algebra of the smooth functions on a manifold M. A simplex of its
[full smooth integration](GlobalResolutions/CochainIntegration.lean) over an open subset U of a
space ℝᵈ is a smooth map from the product of U with the simplex to M, together with a homomorphism
of dg algebras from the Chevalley–Eilenberg algebra of X to the forms along the simplex with smooth
parameters in U which extends the pull-back of functions. This is the definition of Section 4.1. The
L∞-morphisms act by the pull-back of cochains, so full smooth integration is a functor to the
simplicial presheaves over the smooth simplices of M
([integrationFunctor](GlobalResolutions/CochainIntegration.lean)). Its values are simplicial sheaves
(Lemma 4.1, [integration_isSheaf](GlobalResolutions/CochainIntegration.lean)), and if X lies in
negative degrees, the vertices are the smooth maps to M.

Let X lie in negative degrees, with finitely generated projective homogeneous parts. Then the
simplices are the same as smooth maps to M together with fields that satisfy the anchor equation and
the higher flatness equations ([integrationIso](GlobalResolutions/CochainComparison.lean)). So the
results of this package on the [simplices of a split CE
algebra](#full-simplices-of-a-split-ce-algebra) apply to full smooth integration.
[CochainBrackets](GlobalResolutions/CochainBrackets.lean) translates the brackets of X to the
operations and degrees of Section 2 and proves the formula of the paper for the Chevalley–Eilenberg
differential. [HomologicalAlgebroids](GlobalResolutions/HomologicalAlgebroids.lean) and
[HomologicalMorphisms](GlobalResolutions/HomologicalMorphisms.lean) prove the converse for
structures and ∞-morphisms, and [HomologicalCategory](GlobalResolutions/HomologicalCategory.lean)
states the result as an equivalence of categories.
[SignedTransport](GlobalResolutions/SignedTransport.lean) proves Lemma 3.10, which changes the
convention β₁ = ∂ to the convention l₁ = -∂ of Section 2.

The simplicial presheaves over M form a [simplicial
category](GlobalResolutions/PresheafMapping.lean). The n-simplices of its mapping spaces are the
morphisms over M from the presheaf product of S and Δ[n] to T. If S and T are simplicial sheaves,
these are the same as the [morphisms over M from the product in simplicial
sheaves](GlobalResolutions/SheafProducts.lean). The objects over a fixed simplicial presheaf B, for
example the smooth simplices of M, form a [simplicial
category](GlobalResolutions/PresheafMappingOver.lean) whose mapping spaces contain only the maps
over B. The [simplicial category of simplicial sheaves](GlobalResolutions/SheafMapping.lean) is the
one of Mathlib. A simplex of its mapping space from S to T assigns to each operator from [p] to [n]
a morphism of sheaves from the p-simplices of S to the p-simplices of T. The paper describes it as a
morphism from the product of S and Δ[n] in simplicial sheaves, that is, from the [sheafification of
the product of presheaves](GlobalResolutions/SheafCopower.lean), to T. This is the [product of S
with the constant simplicial sheaf of Δ[n]](GlobalResolutions/SheafProducts.lean) in the category of
simplicial sheaves. Both descriptions give the same simplicial category ([sheafMappingIso,
sheafMappingEquiv_compose](GlobalResolutions/SheafCopower.lean)). If S and T are simplicial sheaves
over B, the mapping space over B is the simplicial subset of the simplices that are compatible with
the maps to B.

The [simplicial functors](GlobalResolutions/SimplicialFunctors.lean) from a simplicial category 𝒢 to
the simplicial presheaves over B are the same as [actions](GlobalResolutions/SimplicialAction.lean)
of the mapping spaces of 𝒢. Here a p-simplex of the mapping space from X to Y sends each p-simplex
of S X over U to a p-simplex of S Y over U. Let an action extend a functor F and be relative to the
constant simplices on the vertices. If a morphism f of 𝒢 has an inverse up to edges, then the
pull-back along F(f) is a quasi-equivalence of the representations up to homotopy and, if the
vertices are the smooth maps to M, of the regular ones.

Theorem 5.3 is the case of [full smooth integration](GlobalResolutions/SimplicialIntegration.lean).
Here 𝒢 is the simplicial category of the L∞-algebroids over M in negative degrees with finitely
generated homogeneous parts, whose mapping spaces consist of the polynomial families of
L∞-morphisms. Let K be an n-simplex of the mapping space from X to Y, σ a p-simplex of Int(X) over U
and τ an operator from [p] to [n]. The value of K on σ and τ is the p-simplex K ∘ (σ, T[1]λ_τ) of
Int(Y) over U, where λ_τ is the affine map of the simplices that belongs to τ
([FamilyIntegration](GlobalResolutions/FamilyIntegration.lean)). It has the same base map as σ. This
gives a simplicial functor to the simplicial sheaves over the smooth simplices of M, and by
composition a simplicial functor to all simplicial sheaves. All simplices in its image fix the
constant simplices.

Let F be a weak equivalence between L∞-algebroids in negative degrees whose homogeneous parts are
finitely generated projective modules, for example any L∞-morphism between two geometric resolutions
of the same module of derivations. Then [Int(F) is a homotopy equivalence over
M](GlobalResolutions/IntegrationInvariance.lean) (Theorem 4.5). Hence the pull-back along Int(F) is
a quasi-equivalence of the representations up to homotopy, of the Hom-sheafified category and of the
regular representations in both (Corollaries 8.4 and 8.5). The paper also considers the composition
of Int with the internal Kan replacement of simplicial sheaves, which is not constructed in this
package.

Two integrations are computed. Let M be a σ-compact Hausdorff manifold of finite dimension without
boundary. The integration of the [tangent algebroid](GlobalResolutions/TangentIntegration.lean) is
the simplicial sheaf of the smooth simplices of M. The integration of the [zero
algebroid](GlobalResolutions/IntegrationExamples.lean) consists of the constant simplices.

A [local fibration](GlobalResolutions/LocalHornFillers.lean) of simplicial presheaves is a map with
local fillers of horns. Equivalently, its stalks at the origins of the spaces ℝ^d are Kan
fibrations, or its relative horn maps are locally surjective. For a morphism of simplicial sheaves
this is the same notion as in the [next section](#stalks-of-simplicial-sheaves-and-local-fibrations).
For the manifold ℝ the morphism from the zero algebroid to the tangent algebroid is strict and
surjective in positive homological degrees, but [its integration is not a local
fibration](GlobalResolutions/IntegrationFibrations.lean).
The edge t ↦ t of Int(Tℝ) over the point starts at the image of a vertex of Int(0), and its two
vertices are different, while all vertices of a simplex of Int(0) are equal. The same argument
applies to the composition with a functor R as in the row of Proposition 4.6.

## Stalks of simplicial sheaves and local fibrations

The germs at 0 of smooth maps on ℝ^d define a [point of the site of Euclidean open
sets](GlobalResolutions/GermPoints.lean) for each d ≥ 0. The stalk of a presheaf at this point is
the colimit of its sections over the balls with center 0. These points are jointly conservative. So
isomorphisms, monomorphisms and epimorphisms of sheaves are detected on the stalks, and a morphism
of sheaves is an epimorphism if and only if it is locally surjective.

The stalks of a [simplicial sheaf](GlobalResolutions/SimplicialStalks.lean) are simplicial sets, and
the stalk functors preserve finite limits and all colimits. For a finite simplicial set K the stalks
of the [matching object](GlobalResolutions/MatchingObjects.lean) M_K X and of the
[cotensor](GlobalResolutions/SheafCotensors.lean) X^K are Hom(K, X_d) and (X_d)^K. Kan's functor
[Ex](GlobalResolutions/SheafEx.lean) also commutes with stalks. More generally, let G be a [functor
on simplicial sets](GlobalResolutions/SectionwiseFunctors.lean) which preserves colimits of
sequences. Then the stalks of the sheafification of U ↦ G(X(U)) are the simplicial sets G(X_d).

A simplicial sheaf is locally Kan if its stalks are Kan complexes, and a morphism is a local
fibration if its maps of stalks are Kan fibrations. A simplicial sheaf is locally Kan if and only if
its [horn maps](GlobalResolutions/LocalFibrations.lean) are epimorphisms of sheaves in all degrees
n ≥ 1, and a morphism is a local fibration if and only if its relative horn maps are epimorphisms in
these degrees. Equivalently, horns have local fillers. [Local
fibrations](GlobalResolutions/LocalFibrationClosure.lean) are closed under compositions, pull-backs
and finite products. For a monomorphism K → L of finite simplicial sets and a local fibration X → Y
the morphism from X^L to the fibre product of X^K and Y^L over Y^K is a local fibration.

[Homotopies](GlobalResolutions/SheafHomotopies.lean) on the sections over U which are natural in U
give simplicial homotopies on the stalks. So a morphism of simplicial sheaves with an inverse up to
such homotopies is a simplicial homotopy equivalence on all stalks. This applies to the relative
homotopies of simplicial presheaves over M.

## Categories of fibrant objects and Kan complexes

[CategoryOfFibrantObjects](GlobalResolutions/FibrantObjects.lean) states the axioms of K. S. Brown
for a category with fibrations and weak equivalences. Both classes contain all identities and are
closed under composition, so they are wide subcategories; they are not full in general. Finite
products and the factorization lemma are consequences of the axioms. The base change of a weak
equivalence along a fibration is a weak equivalence.

The [fibrations over a fixed object B](GlobalResolutions/FibrantSlices.lean) form a category of
fibrant objects with the terminal object id_B and the fibre products over B as products. Let
p : X → B be a fibration, and let P X → P B be a morphism of path objects over p such that
P X → P B ×_(B × B) (X × X) is a fibration. Then the vertical paths P X ×_(P B) B are a path object
of p in this category, and their end points form a fibration to X ×_B X. For the path objects
X^Δ[1] of Kan complexes the condition is satisfied. The functor T_B sends every morphism u : X → B
to the fibration X ×_(B, e₀) P B → B given by e₁. It preserves and detects weak equivalences. The
projection to X is a natural trivial fibration, but in general it is not a morphism over B. Its
section is a natural weak equivalence over B. The value of T_B at id_B is weakly equivalent to id_B,
and for Kan complexes there is an example in which the two are not isomorphic.

Let C be a category with a class W of morphisms which contains the identities. A functor γ from the
nerve of C to a quasi-category L which sends W to invertible edges is an
[∞-localization](GlobalResolutions/InfinityLocalizations.lean) if for every quasi-category D the
composition with γ is a homotopy equivalence of mapping spaces of marked simplicial sets, from the
functors L → D to the functors from the nerve of C to D which send W to invertible edges. This is
the second condition of Proposition 3.1.3.3 in Lurie's *Higher Topos Theory*; its equivalence with
the first one and the existence of ∞-localizations are not proved. ∞-localizations are unique up to
equivalence. A functor on the nerve of the category of all objects over B is an ∞-localization at
the weak equivalences if and only if its restriction to the fibrations over B is one.

A map f : X → Y of simplicial sets is a
[weak homotopy equivalence](GlobalResolutions/WeakHomotopyEquivalences.lean) if for every Kan
complex K the map [Y, K] → [X, K] of homotopy classes is bijective. For Kan complexes this means
that f is a simplicial homotopy equivalence. The agreement with the definition by homotopy groups is
not proved. A [Kan fibration whose base is a Kan complex](GlobalResolutions/KanFibrations.lean) is a
weak homotopy equivalence if and only if it has the right lifting property for the boundary
inclusions. For a monomorphism K → L and a Kan fibration X → Y between Kan complexes the map
X^L → X^K ×_(Y^K) Y^L is a Kan fibration, and it is a weak homotopy equivalence if K → L or X → Y is
one. [Kan complexes](GlobalResolutions/KanComplexes.lean) form a category of fibrant objects with
the path objects X^Δ[1]. The same holds for a category whose fibrations, weak equivalences and
objects are [detected by functors to simplicial sets](GlobalResolutions/StalkwiseFibrantObjects.lean),
under the conditions in the row of Theorem 4.2.

## Kan's functor Ex^∞

The functor [Ex](GlobalResolutions/ExFunctor.lean) of Mathlib is the right adjoint of the
subdivision. An n-simplex of Ex X is a map to X from the nerve of the set P[n] of the nonempty
subsets of {0, …, n}, ordered by inclusion. A simplicial operator θ acts by the map A ↦ θ(A), and
the last vertex map X → Ex X is induced by A ↦ max A. The functor Ex preserves limits, filtered
colimits and homotopies. The last vertex map is bijective on vertices, and it is an isomorphism for
constant simplicial sets. Every horn in Ex X has a filler in Ex² X, given by an [explicit
formula](GlobalResolutions/ExHorns.lean) which is natural in X. For every simplicial set X the last
vertex map is a [strong anodyne extension](GlobalResolutions/ExAnodyne.lean): three families of
[monotone maps](GlobalResolutions/ExFaceMaps.lean) between the sets P[n] give a regular pairing in
the sense of Moss on the nondegenerate simplices outside of X.

Let Ex^∞ X be the [colimit](GlobalResolutions/ExInfinity.lean) of X → Ex X → Ex² X → ⋯, where the
transition map from Ex^r X is the last vertex map of the simplicial set Ex^r X. For every simplicial
set X the simplicial set Ex^∞ X is a Kan complex, and the natural map X → Ex^∞ X is an anodyne
extension. The functor Ex^∞ preserves finite limits, filtered colimits and simplicial homotopy
equivalences. The map X → Ex^∞ X is bijective on vertices, and it is an isomorphism for constant
simplicial sets. It is a weak homotopy equivalence, and a map f of simplicial sets is a weak
homotopy equivalence if and only if Ex^∞ f is a simplicial homotopy equivalence. The proofs of
Propositions 4.3 and 4.6 in the paper use these facts.

## Integration estimates and coherence

[The sign conversion](GlobalResolutions/Convention.lean) treats all integer degrees in Lemma
9.4. [Kernel.Family.smooth_series](GlobalResolutions/KernelSeries.lean) derives the
convergence step of Lemma 9.5 from smoothness in the parameters almost everywhere on the
integration domain, measurability of the derivatives and compact-local polynomial times
exponential bounds on the integrands. The proofs count words with a bounded number of marked
slots, compute the volume of the product of the ordered time simplex and a cube, differentiate
the integrals, and prove compact-uniform convergence of every derivative. Smoothness at a
boundary uses [local extensions](GlobalResolutions/NormalSeries.lean) with the corresponding
bounds.

[HigherPrism](GlobalResolutions/HigherPrism.lean) proves Lemma 9.8 for cochains on the product of
two simplicial sets with values in a fixed graded ring. The operator of a parameter simplex is the
signed sum over the shuffle paths. The cochains need not be normalized, and the parameters can form
any simplicial set. [Degenerate simplices](GlobalResolutions/HigherPrismDegenerate.lean) of the base
and of the parameters are treated separately.

[HigherNaturality](GlobalResolutions/HigherNaturality.lean) proves the identities of Theorem 9.9 for
an arbitrary functor with values in the cochains on such a product. The functor is given by its
values on lists of suspended homogeneous letters. These values have degree one and satisfy the
Maurer–Cartan equation of the bar convolution. This equation implies the coherence equation in every
positive parameter dimension and every bar arity. The transformation of an edge has a two-sided
inverse if the vertical transport is invertible in degree zero. The inverse is closed if the bar
differential of the source is a coderivation, and the [bar differential of a dg
category](GlobalResolutions/BarLetters.lean) has this property. For a strictly unital and normalized
functor the transformations are normalized and vanish on identity slots. A degenerate edge then
gives the identity, and a degenerate simplex of higher dimension gives zero. The [algebra of the bar
convolution](GlobalResolutions/HigherCoherence.lean) uses the identities of Lemma 9.8 only through
the structure `Prisms`.

All values lie in one common ring, for example block matrices for a finite set of objects. The
integration functors on total parameter simplices of Theorem 9.7 are not constructed in Lean, so the
functor and its properties are hypotheses. Smooth cochains and the pullback along a pointed simplex
$H$ are not covered.

## Ordered kernel estimates

For the analytic step of Lemma 9.5, [ProductFamily](GlobalResolutions/ProductFamily.lean)
takes ordered products of factors smooth on an open finite-dimensional real parameter
chart for almost every integration point. At each parameter the factor values are
strongly measurable almost everywhere in the integration variables. For each compact K
in the chart and each order m, a single R ≥ 0 must work for every selected word,
component and slot. Almost everywhere, it bounds every slot derivative through order m
at every point of K. The [product rule](GlobalResolutions/OrderedProduct.lean) bounds
the derivative of order m of the product by ‖1‖ (1 + N)ᵐ Rᴺ. The algebra may vary with
length N.

For each word, apply a bounded linear map to each of a fixed finite number of products
and add the results in a common real Banach space. The sum of the operator norms times
the norm of the unit must be uniformly bounded across words. These hypotheses give the
growth condition on the integrands. Summing by the number of connection slots also uses
a finite set of marked labels.

[FormSeries](GlobalResolutions/FormSeries.lean) uses the paper's [piecewise affine
path](GlobalResolutions/IgusaPath.lean) in dimension p = d + 1. At each connection count n
select a finite subset of the codes of [WordCount](GlobalResolutions/WordCount.lean).
A code has H higher structure slots, k other marks, length N = n + H + k and surplus d.
Fix a connection label at each unmarked position and an additional sign exponent for
each word. The alphabets of connection and marked labels are finite. The coefficients
are relative forms on the simplex with values in a complete normed real algebra.

The full shuffle formula uses the suspended scalar exponent and the specified extra sign.
Its [reduction](GlobalResolutions/KernelTop.lean) leaves at most d! ordered products almost
everywhere, simultaneously for all parameters. The sign maps give a uniform output bound.
A [zero-form slot](GlobalResolutions/ZeroFormSlot.lean) kills the higher integral in
positive simplex dimension. On an [edge](GlobalResolutions/EdgeKernel.lean) the scalar
Chen sign cancels the time reversals, giving the ordered product of constant one-form
coefficients divided by N!. An extra phase multiplies this value by $(-1)^{\mathrm{phase}}$.

[FormEstimates](GlobalResolutions/FormEstimates.lean) derives integrability, differentiation
under the integral, (9.9) and smooth convergence from joint smoothness on an open neighborhood
of the parameter chart times the closed simplex. [Local smooth extensions of each
coefficient](GlobalResolutions/FormCorners.lean) suffice for a smooth extension of the sum.
On parameter sets with unique differentials the factorial estimate and convergence hold
for all within derivatives. The [individual words](GlobalResolutions/FormWordCorners.lean)
and [ordered pairs of words](GlobalResolutions/FormWordProducts.lean) admit arbitrary finite
partial sums with compact-uniform convergence of every derivative and summable supremum norms.

## Framed object and Taylor series

In Lemma 9.5, [blockTerm](GlobalResolutions/TwistTaylor.lean) reads the word
$A_k^{\otimes j_k},\phi_k,\ldots,\phi_1,A_0^{\otimes j_0}$ from its insertion counts. The
coefficients are relative forms in a fixed real Banach algebra. Expand each
slot over all form degrees from zero through the output simplex dimension p.
When p is positive, the [raw integrals](GlobalResolutions/TwistIntegrable.lean)
are integrable at each parameter under the local joint smoothness hypothesis
on positive components. The [reduction](GlobalResolutions/TwistComponents.lean)
uses the missing time directions and the number of arguments in a shuffle.

For p = d + 1, every nonempty word of positive degrees with surplus d gives
[one selected code](GlobalResolutions/TwistHistory.lean). The morphisms to the
right of a position determine its block. The code recovers all insertion counts
and component choices, even when matrix values coincide. The [integer degree
calculation](GlobalResolutions/TwistDegrees.lean) gives the insertion exponent
for arbitrary morphism degrees. [The sign proof](GlobalResolutions/TwistSigns.lean)
then identifies the suspended integral with the unsuspended matrix formula.

Fix the arity, total degrees and a finite-dimensional real parameter chart.
The positive components admit smooth ambient extensions locally in the joint
variables up to all faces. [The sum](GlobalResolutions/TwistSmooth.lean) extends
smoothly to a neighborhood of the chart. For within derivatives assume
`UniqueDiffOn ℝ P`. The [factorial estimate](GlobalResolutions/TwistEstimates.lean)
uses the number of degree-one structure slots. The series converges normally with
all derivatives over the original tuples and over the [full homogeneous
expansion](GlobalResolutions/TwistExpansion.lean). [Ordered products](GlobalResolutions/TwistNormalProduct.lean)
use arbitrary finite subsets of pairs. [Reparameterization](GlobalResolutions/TwistParameters.lean)
acts on the external variable alone.

On a parameter domain with unique differentials,
[raw_derivatives](GlobalResolutions/TwistRawDerivative.lean) proves that each
within derivative of the integrand is integrable and passes through the
integral. `rawTerm_derivatives` retains the insertion and matrix signs.
These statements use joint local smooth extensions of the positive form
components in the parameter and simplex variables. In an [extended chart of a
parameter manifold with corners](GlobalResolutions/TwistCharts.lean), the chart
target supplies unique differentials. Local joint extensions in such charts give
smooth Taylor and object sums on the parameter manifold in the supplied frame.

For real matrices, [matrix_taylor](GlobalResolutions/TwistFramed.lean) gives
convergence in operator norm and entrywise. For the direct sum indexed by
$0,\ldots,k$, with the prescribed input blocks and internal degrees, the
result lies in block $(k,0)$ in
degree $\sum_a m_a-k-d$. The [object series](GlobalResolutions/TwistObject.lean)
starts at length one and adds the identity on every edge. On an edge a constant
connection X gives exp X. At [vertices](GlobalResolutions/TwistVertices.lean) the
only surviving terms are the object differential and unary evaluation.

## Framed bar series

The [bar calculation](GlobalResolutions/BarSums.lean) in Lemma 9.5 uses one
family frame over the closed simplex and all its faces. Fix the simplex
dimension $p \ge 0$, arity and total degrees. Assume joint local smooth
extensions in the parameter and simplex variables for every form component,
including degree zero. The [exterior differential](GlobalResolutions/BarDifferential.lean)
fixes the external parameter. The [graded product](GlobalResolutions/BarProduct.lean)
preserves matrix order. The [face maps](GlobalResolutions/BarFaces.lean) act on
the coefficients and all tangent vectors.

A [change](GlobalResolutions/BarChange.lean) records the old one or two letters
and the number of morphisms to their right. The resulting word has a marked
morphism at that rank. [Original assignments](GlobalResolutions/BarOriginalInputs.lean)
retain the degree of each operand before differentiation or multiplication.
An [interior cut](GlobalResolutions/BarCuts.lean) gives two nonempty words. Either
may consist entirely of structure forms. The [simplex split](GlobalResolutions/BarCutGroup.lean)
is independent of the cut position.

After bare unsuspension, use one common minus sign so the full coboundary
enters positively. The input sum is the negative of the direct differential
and merger sums. The output sum is the full coboundary minus the direct cut
products. The ordinary factorial bounds for individual words imply
[normal convergence](GlobalResolutions/BarCharts.lean) of both series. On each
compact chart subset and at each derivative order the supremum norms are
summable. The net of finite partial sums of that derivative converges uniformly
to the derivative of the sum, both before and after grouping by homogeneous
word. Both sums extend smoothly across parameter corners. For the direct sum
indexed by $0,\ldots,k$ with the prescribed input blocks and degrees, the
[two sums](GlobalResolutions/BarSumSupport.lean) lie in block $(k,0)$ in
internal degree $\sum_a m_a+2-k-p$.

[The bar equation](GlobalResolutions/BarRearrange.lean) holds at vertices.
In positive dimension the passage to the infinite sums requires the finite
identity only for nonempty words with $\sum_i a_i+2=N+p$ and at most one
zero-form. Here $a_i$ are the original form degrees and $N$ is word length.

## From the bar sums to the framed equations

Use zero-based morphism indices in increasing order from source to target.
Write $H_a=\sum_{i\geq a}(m_i-1)$ and $T=1+H_0$. The [six possible
changes](GlobalResolutions/BarChangeCases.lean) combine by [linearity in the
marked slot](GlobalResolutions/BarMarked.lean). In [the input sum](GlobalResolutions/BarAlgebraInput.lean)
curvature at object $a$ and composition through $a+1$ both have sign
$(-1)^a$. The Hom differential at $a$ has sign $(-1)^{a+H_{a+1}}$.
Flatness on the closed simplex over the parameter point kills every curvature
insertion. [Restriction to faces](GlobalResolutions/BarFaceCurvature.lean)
preserves this condition.

A [cut](GlobalResolutions/BarTaylorProduct.lean) with $a$ morphisms on the
right has sign $(-1)^{(1-a)H_a}$ in addition to the graded cochain product.
The [endpoint cuts](GlobalResolutions/BarAlgebraOutput.lean) give the two
twisting terms for positive arity. At arity zero there is one product.
The [outer faces](GlobalResolutions/RawOuterFaces.lean) come from the
identity on every edge. In the direct sum each object uses its own
[block projector](GlobalResolutions/BarMatrixCoeffEdge.lean).

[FramedAt](GlobalResolutions/BarFramedInputs.lean) specifies the source,
target and internal degree of every component on the simplex. For a path
$\lambda$ of possibly repeated objects, both [source cochains](GlobalResolutions/BarMorphismSupportCochain.lean)
have block $(\lambda(k),\lambda(0))$ and total degree $T+1$. We extend the
[uncorrected series on injective faces](GlobalResolutions/BarActualValues.lean)
by zero on degenerate simplices of the standard simplex. The object cochain
then adds its projector on every edge, including degenerate ones. The
[object and Taylor equations](GlobalResolutions/BarFramedEquations.lean)
reduce to `FaceWordIdentities` for the morphism word and each object.
The [proof for all insertions](GlobalResolutions/InsertedWords.lean)
establishes these finite identities on every positive-dimensional face.

## The finite word identity on an edge

Use $t_1\ge\cdots\ge t_N$ with edge coordinate $1-t_i$ at slot $i$.
For a nonempty word of one-forms the [edge kernel](GlobalResolutions/BarEdgeKernel.lean)
is the ordered integral times the bare morphism sign. The tangent reversals
cancel the scalar sign. The matrix crossing and insertion exponents sum to
the bare exponent modulo two.

In a contributing assignment exactly one letter is a function. With the
other times fixed, its time ranges between the two neighboring times, using
$1$ on the left and $0$ on the right at the ends. [Slicing](GlobalResolutions/OrderedSlice.lean)
uses product Lebesgue measure, including the empty remaining tuple. The
[relative derivative](GlobalResolutions/BarEdgeDerivative.lean) along reversed
time gives the negative of the differentiated slot. The [boundary formula](GlobalResolutions/BarEdgeBoundary.lean)
cancels the [two adjacent mergers](GlobalResolutions/BarEdgeInput.lean)
and leaves exactly the [endpoint terms](GlobalResolutions/BarEdgeOutput.lean).
A single function gives its value at the last vertex minus its value at the first.

[The edge equation](GlobalResolutions/BarEdgeWords.lean) holds for every
original degree assignment, every word length and arbitrary integer morphism
degrees, before imposing flatness. Summing uses a finite-dimensional parameter
chart with unique differentials and the joint smooth extensions above.
Under flatness the [framed equations](GlobalResolutions/BarEdgeEquations.lean)
hold on vertices and edges of any simplex. The object edge intertwines the two
vertex differentials. For $p\le 1$ the full cochain equations follow in all
arities. In general, `faceWordIdentities_iff_higher` reduces the word premise
to faces of dimension at least two.

## The edge as inverse transport

In a complete real normed algebra let $K$ be continuous on $[0,1]$ and
let $U'=-KU$, $U(0)=1$. The [ordered integrals](GlobalResolutions/OrderedTransport.lean)
of $n$ copies of $K(1-t)$ have summable norms. Inserting $U(1-t)$ in the
last slot of the boundary formula makes the partial sums times $U(1)$
telescope. The remaining integral tends to zero by the factorial bound.
Including the empty word, the sum equals $U(1)^{-1}$.

The [object series](GlobalResolutions/ObjectEdgeTransport.lean) has precisely
these terms for $K(s)=A_1(s)(1)$. On the [affine segment](GlobalResolutions/ObjectSubinterval.lean)
from $a$ to $b$ it gives $U(a)U(b)^{-1}$ in either direction. Thus the value
$R(t)$ from $t$ back to $0$ satisfies $R'=RK$. For $C^1$ coefficients the
[error](GlobalResolutions/TransportEstimate.lean) after $1+(b-a)K(a)$
is bounded by $C|b-a|^2$ uniformly in both endpoints.

For an [injective edge](GlobalResolutions/BarEdgeTransport.lean) of any
parent simplex use the pulled-back one-form, including the affine tangent.
Write $\Pi$ for the chosen object projector and $B$ for the object cochain
on that edge. Then $1+B-\Pi=U(1)^{-1}$. In the graded frame $B$ and
$\Pi U(1)$ have degree zero and [both products](GlobalResolutions/BarBlockInverse.lean)
equal $\Pi$, also for repeated objects and zero summands.

For a flat framed family the [vertex matrices](GlobalResolutions/BarVertexComplex.lean)
define cochain complexes on the graded subspaces of that object. The
[edge map](GlobalResolutions/BarEdgeComplex.lean) acts by $B$ from the last
vertex to the first. Its inverse acts by $\Pi U(1)$. The resulting chain
isomorphism gives the quasi-isomorphism in Section 7.

Assume joint local smooth extensions of the positive form components in
the parameter and simplex variables. The [series with moving endpoints](GlobalResolutions/ObjectMovingEdge.lean)
extends smoothly across the full endpoint square in each parameter chart.
On a domain with unique differentials it converges normally with all joint
derivatives. With joint smooth extensions also for the zero-forms,
[forward transport and its inverse](GlobalResolutions/BarEdgeFamily.lean)
are jointly smooth in the parameter and time, including at both ends.
In one graded family frame with flatness at every parameter,
the [two matrices](GlobalResolutions/BarChartEdge.lean) of the chain
isomorphism vary smoothly over the parameter manifold with corners.

## Morphism units in a fixed frame

In the proof of Lemma 9.6, a change of graded frame is a zero-form.
At one parameter it suffices that the marked morphism have no positive
form component on the closed simplex. The [slot calculation](GlobalResolutions/BarZeroForm.lean)
gives zero for every homogeneous assignment in positive simplex dimension.
Each integral, every inserted word and the full sum therefore vanish.
On [injective faces](GlobalResolutions/BarZeroFormFaces.lean) the unary
map retains the function's vertex values. All higher maps vanish.

For Theorem 9.2, use the same graded frame at both occurrences of
an object. On its summand the [identity input](GlobalResolutions/BarIdentityForm.lean)
is a [constant zero-form](GlobalResolutions/BarConstantForm.lean).
The same structure form occurs at both ends, so the source Hom
differential of the identity vanishes. Its unary value is the
[vertex projector](GlobalResolutions/BarVertexProjector.lean) onto the
object. On a mixed block, the target projector acts on the left and
the source projector on the right. The [Taylor unit laws](GlobalResolutions/BarTaylorUnit.lean)
allow repeated object labels and zero summands. They use no finite
word equations. The [twisted differential](GlobalResolutions/BarObjectUnit.lean)
kills the identity for each flat framed object. The unary vertex value induces the
[identity chain map](GlobalResolutions/BarUnitValues.lean) on each
object complex. On the auxiliary object cochain the projector occurs
on degenerate edges.

The [unit examples](examples/UnitChecks.lean) exercise a nonzero
zero-form in an interior slot, a proper summand on an edge, the role
of the structure form, and two copies of a graded summand.

## Pullbacks on ordered simplices

For the normalization argument in Section 9, a simplex may repeat
vertices. The [coordinate change](GlobalResolutions/BarOrderedCoordinates.lean)
takes barycentric weights to their tail sums. In these coordinates the
[affine map](GlobalResolutions/BarSimplexMap.lean) agrees with summation
over the fibers of the vertex map. Each column of its derivative is a
difference of successive vertex images. A
[codegeneracy](GlobalResolutions/BarSimplexCollapse.lean) deletes one
coordinate. For any simplex operator, the
[tangent kernel](GlobalResolutions/BarSimplexKernel.lean) consists exactly
of vectors supported at repeated pairs.

The [pullback of forms](GlobalResolutions/BarSimplexForms.lean) agrees
with face restriction and composes through every dimension. A form
above the intermediate dimension vanishes there by alternation.
Surjections on vertices give injective pullbacks on forms. All simplex
operators preserve the [graded product](GlobalResolutions/BarSimplexProduct.lean),
[matrix blocks](GlobalResolutions/BarSimplexFramed.lean) and
[smooth families in charts](GlobalResolutions/BarSimplexCharts.lean).
For smooth relative forms, pullback commutes on the closed simplex
with the [relative differential, curvature and Hom differential](GlobalResolutions/BarSimplexDifferential.lean).

## Normalization of the integral

Fix a nonempty word and delete one output coordinate. In the ambient
clipped formula, [one time or cube coordinate](GlobalResolutions/IgusaDescent.lean)
can decrease slightly while all surviving path values stay fixed.
The proof compares [tail maxima](GlobalResolutions/IgusaHeight.lean)
under changes of a [height](GlobalResolutions/IgusaHeightCases.lean)
or a [time](GlobalResolutions/IgusaTime.lean), including at ties and
boundary points. At almost every joint sample the [one-sided test](GlobalResolutions/IgusaJointDerivative.lean)
gives a [common zero column](GlobalResolutions/BarSampleKernel.lean)
after any noninjective simplex operator. The index may depend on the
sample and the deletion. It works for all slots and shuffles.

Every [shuffle](GlobalResolutions/BarDegenerateProduct.lean) assigns
that column to one factor. The signed top coefficient is integrable
with integral zero. Both the expanded and grouped [insertion series](GlobalResolutions/BarDegenerateSeries.lean)
sum to zero. The full object value on a degenerate edge is the identity,
represented by its block projector in a common frame. On every simplex
the [series of the pulled-back forms](GlobalResolutions/BarSimplexSeries.lean)
agrees with the [cochain extended by zero](GlobalResolutions/BarFaceSimplex.lean)
before adding the object unit.

Assign a form degree to every slot of the pulled-back word before
applying the bar operations. For smooth relative inputs on a
noninjective simplex, the finite [input](GlobalResolutions/BarDegenerateInput.lean)
and [output](GlobalResolutions/BarDegenerateOutput.lean) vanish
separately at each assignment. For each change the proof
[isolates the operand degrees](GlobalResolutions/BarIsolate.lean)
and compares [substitutions on the closed simplex](GlobalResolutions/BarSimplexReplace.lean).
The two faces that omit a copy of a repeated vertex cancel.
All other faces vanish and each cut has a zero factor.

On any simplex, the [Hom and composition cochains](GlobalResolutions/BarSimplexInput.lean)
evaluate to their respective restricted sums. The input sum
also contains curvature terms, which vanish for flat inputs.
The [target cochain](GlobalResolutions/BarSimplexTarget.lean)
evaluates to the output sum. For flat, smooth inputs on a
finite-dimensional parameter chart with unique differentials
and complete coefficients, the [finite identities on injective faces](GlobalResolutions/BarSimplexEquations.lean)
give the summed equation on every simplex. The vertex calculation
is direct. The [graded word proof](GlobalResolutions/InsertedWords.lean)
supplies the injective face identities in all dimensions.

## Integrating one time in a word containing a function

In positive simplex dimension the [one-variable path](GlobalResolutions/IgusaRight.lean)
has a right derivative at every height, including at knots and pauses.
A smooth [relative zero-form](GlobalResolutions/MarkedValue.lean) gives a
Lipschitz function of time. For values in a real Banach space, integrating
its differential on the velocity of this curve gives the
[difference of endpoint values](GlobalResolutions/IgusaFixedTime.lean).
The actual kernel uses a column of the joint derivative in time and
heights. The [comparison on almost every fiber](GlobalResolutions/IgusaTimeFibers.lean)
holds simultaneously for all choices of the neighboring times.

[Separating the marked time](GlobalResolutions/OrderedCubeSlice.lean)
leaves the other times ordered and retains the shared heights.
The upper bound is the preceding time, or one at the first position.
The lower bound is the following time, or zero at the last position.
In a complete normed real algebra the
[weighted integral](GlobalResolutions/IgusaWeightedTime.lean)
allows noncommuting factors on both sides. They must be almost
everywhere strongly measurable on the retained domain, with an
integrable product of norms.

If another slot receives the marked
[time direction](GlobalResolutions/MarkedBlocks.lean), the integrand
vanishes almost everywhere. For each assignment and fixed parameter,
the [path jets](GlobalResolutions/MarkedJet.lean) give
[almost-everywhere bounds](GlobalResolutions/MarkedBlockBounds.lean)
on both products. With coefficients in a complete normed real algebra,
the [individual integral](GlobalResolutions/MarkedTrace.lean) and
the [signed sum](GlobalResolutions/MarkedTop.lean) equal the upper
trace integral minus the lower one.

Fix the insertion counts and original form degrees. Choose a slot
of form degree zero. For smooth inputs, only differentiation at that
slot can contribute to the [original differential sum](GlobalResolutions/BarMarkedTime.lean).
The proof retains the [bar, matrix and insertion signs](GlobalResolutions/MarkedTerm.lean)
of the changed word. On [the input side](GlobalResolutions/BarSums.lean)
the unary and binary sums together carry a further minus sign.

## The word equation at a function slot

Suppose each form component admits joint local smooth extensions
and the coefficients lie in a complete normed real algebra. Then
[function_word](GlobalResolutions/BarFunctionWords.lean) proves the
finite equation on every positive-dimensional simplex when any original
slot has form degree zero. It includes structure insertions, arbitrary
integer morphism degrees and words containing several functions.

Each [letter](GlobalResolutions/FunctionLetters.lean) records the
total degree, ordinary degree and family of forms. Using a [common
indexing](GlobalResolutions/FunctionSegment.lean), the differential
and the [adjacent products](GlobalResolutions/FunctionJoins.lean)
act on that list. The [ordered integral](GlobalResolutions/FunctionIntegral.lean)
separates the inversion sign from the [degree signs](GlobalResolutions/FunctionCharge.lean).

Differentiating the marked function gives a one-form. If its sole
argument receives the marked time, deleting both gives a
[bijection of assignments](GlobalResolutions/MarkedAssignment.lean).
The [inversion sign](GlobalResolutions/MarkedInversions.lean) changes
by the parity of the number of preceding slots plus their total form
degree. The [remaining factors](GlobalResolutions/FunctionDeletion.lean)
use the original order and the same shared heights.

A [trace](GlobalResolutions/FunctionWall.lean) evaluates the
function at a neighboring time and [inserts its value](GlobalResolutions/FunctionInterpose.lean)
between the retained products. This identifies [each merger
integral](GlobalResolutions/FunctionMergeIntegrals.lean) with a trace
[at the same position](GlobalResolutions/FunctionListMerge.lean). If the
function has total degree $t$ and is the left factor, and the other letter
has form degree $a$, the two differ by the crossing sign $(-1)^{ta}$.
After [suspending the word](GlobalResolutions/FunctionSuspended.lean)
the [two traces](GlobalResolutions/FunctionListDifferential.lean) have
the signs required to [cancel](GlobalResolutions/FunctionCancel.lean)
the adjacent [input mergers](GlobalResolutions/FunctionInput.lean).
At an endpoint the function multiplies the shorter integral on the
corresponding side. For a word of length at least two, a [vertex
cut](GlobalResolutions/FunctionCuts.lean) isolates the first or last
function with the [endpoint sign](GlobalResolutions/FunctionEndpoint.lean)
of the [original assignment](GlobalResolutions/FunctionOriginal.lean).
For a single function on an edge the [full coboundary](GlobalResolutions/BarEdgeOutput.lean)
gives the difference of vertex values.

For the sums on a finite-dimensional chart with unique differentials,
`sums_eq_of_positive` reduces the equation to contributing words with
positive form degrees. The same [reduction on faces](GlobalResolutions/BarFunctionFaces.lean)
applies to the framed cochain equations. In dimension $p\ge 2$ these
assignments satisfy $\sum_i(a_i-1)=p-2$. On a triangle every $a_i$ is one.

## Smoothing the path before taking boundary integrals

The approximants use the globally defined clipped path. A
[smooth cutoff](GlobalResolutions/IgusaCutoff.lean) replaces each
positive part. Starting at the last coordinate, use the shorter
[tail](GlobalResolutions/IgusaTail.lean) as the first argument of
each maximum. Every [smooth path](GlobalResolutions/IgusaApproximation.lean)
then takes the closed height cube into the ordered simplex at every
real time. The [joint Lipschitz bound](GlobalResolutions/IgusaSmooth.lean)
is uniform in the approximation index at each dimension.

Fix a finite family of affine substitutions of time and heights
from a finite-dimensional real normed space with additive Haar measure.
At almost every point, equal [affine pieces](GlobalResolutions/IgusaGerm.lean)
agree on a neighborhood. For a strict comparison the cutoff eventually
selects the exact branch there. Thus [local agreement](GlobalResolutions/IgusaStability.lean)
holds almost everywhere for all sufficiently late indices. The threshold
may depend on the point. This applies even when the whole image of a
substitution lies on a crease.

The [first derivatives](GlobalResolutions/IgusaTangents.lean) after
substitution stabilize together with the values. On a compact source
domain with heights in the cube, a [compact bound](GlobalResolutions/CompactJetLimit.lean)
gives [convergence of integrals](GlobalResolutions/IgusaLimit.lean)
for continuous functions of those jets with values in a Banach space.
For a fixed finite word of smooth relative forms in a real Banach algebra
and a fixed external parameter, the [signed shuffle sum](GlobalResolutions/IgusaTop.lean)
preserves the order of multiplication. On the [ordered word domain](GlobalResolutions/IgusaWordLimit.lean)
its integral converges to the integral of the original signed top
coefficient.

## Stokes on ordered times and a cube

Use at least one time and one height, with all times first in the
[ordered basis](GlobalResolutions/StokesAxes.lean). The box is the product
of the full cube of times and the cube of heights. For a form of
degree one less than its dimension, the [Stokes formula](GlobalResolutions/OrderedStokes.lean)
integrates the exterior derivative over the ordered times and the
height cube. The field must be C¹ on the closed box, also at times that
are not ordered, with values in a real Banach space. The proof applies
the fundamental theorem of
calculus on [coordinate slices](GlobalResolutions/StokesSlices.lean)
using [derivatives within the box](GlobalResolutions/StokesCoordinates.lean).

Each [time face](GlobalResolutions/StokesFaces.lean) omits a vertex.
When consecutive times coincide, the shared tangent is the sum of
the two time axes. The [two traces](GlobalResolutions/StokesCollision.lean)
therefore combine into [one integral](GlobalResolutions/StokesTime.lean)
with the corresponding vertex sign. Each height has an upper and
a lower [trace](GlobalResolutions/StokesTraces.lean). The
[face maps](GlobalResolutions/StokesMaps.lean) keep the other axes
in their original order.

Fix a finite word and an external parameter under the extension
and Banach algebra hypotheses above. The [regularized word](GlobalResolutions/StokesWord.lean)
is smooth within the closed box for each fixed tuple of vectors.
[Additivity in each direction](GlobalResolutions/StokesShuffle.lean)
suffices to combine the collision traces. At each approximation index,
the [chain rule](GlobalResolutions/StokesRestriction.lean) identifies
the [tangential evaluations](GlobalResolutions/StokesWordTraces.lean)
with the signed sums computed on the face parameters.
The integral of the alternating sum of coordinate derivatives
[converges](GlobalResolutions/StokesWordLimit.lean) to the signed
boundary sum for the clipped path. On each clipped
[outer time face](GlobalResolutions/StokesEndpoints.lean), positive
ordinary degree in the endpoint slot forces the trace to vanish
throughout the closed face domain.

## Differentiating the word

On a simplex of dimension at least two, fix a nonempty finite word of
relative forms with real Banach algebra coefficients. Assume the joint
local smooth extensions above and fix the external parameter.
For each smooth approximation, the [pullback of a letter](GlobalResolutions/WordPullback.lean)
commutes with the relative exterior derivative on the full closed box.
The [ordered product rule](GlobalResolutions/OrderedLeibniz.lean) keeps
the factors before and after that letter in place. Expanding the
[coordinate derivative](GlobalResolutions/WordFactors.lean) selects a
letter, a missing axis and a shuffle of the other axes.

For the chosen letter, [raise its degree by one](GlobalResolutions/RaisedArguments.lean)
and [insert the missing axis](GlobalResolutions/InsertAssignment.lean)
in its unique increasing position. Deleting this [marked argument](GlobalResolutions/InsertPositions.lean)
recovers the old shuffle. The [inversion count](GlobalResolutions/RaisedInversions.lean)
expresses the product of the old shuffle and axis signs as the new
shuffle sign times the local omission sign and the sign from the sum
of the preceding ordinary degrees.
After [reindexing](GlobalResolutions/InsertedSum.lean), summing over the
[marked position](GlobalResolutions/MarkedDerivative.lean) gives the
[derivative of the chosen letter](GlobalResolutions/DifferentiatedLetter.lean).

The [interior formula](GlobalResolutions/SmoothWordDerivative.lean)
holds throughout the closed box. The
[clipped integral identity](GlobalResolutions/WordDifferential.lean)
sums the differentiated word integrals with signs from the preceding
ordinary form degrees. It equates this sum to the signed face integrals,
including the repeated-time traces. The [integer exponents](GlobalResolutions/WordExponent.lean)
give the [suspended scalar signs](GlobalResolutions/SuspendedWordDerivative.lean)
of Section 9 even when a prefix has negative degree.

## The ordered wedge

A [shuffle](GlobalResolutions/BlockShuffle.lean) preserves order inside
each of two rows. [Sorting the rows](GlobalResolutions/BlockShuffleEquiv.lean)
writes any permutation uniquely as a shuffle after two internal
permutations. The [shuffle sign](GlobalResolutions/BlockShuffleSign.lean)
is $(-1)^c$, where $c$ counts inversions between the two rows.
The [two internal signs](GlobalResolutions/BlockShuffleProduct.lean)
cancel against the alternating forms before multiplication.

The [ordered wedge](GlobalResolutions/OrderedWedge.lean) therefore
counts each shuffle once, including when one or both rows are empty.
For forms of fixed ordinary degrees with values in a unital real
normed algebra, the formula preserves multiplication order. It holds
after pulling back both forms along the same continuous linear map.
For two rows of an increasing assignment the [sorted union](GlobalResolutions/BlockShuffleRows.lean)
determines the shuffle. Its inversion number equals the contribution
of that pair to the [time-first inversion count](GlobalResolutions/RowCrossings.lean).

## Time collisions

On a face where two consecutive times coincide, both slots have
the same [restricted sample map](GlobalResolutions/CollisionSamples.lean).
Folding these slots keeps one time direction for the pair. The
[axis identification](GlobalResolutions/CollisionAxes.lean) preserves
the ordinal order of all times followed by all heights.

Add the two ordinary [degrees](GlobalResolutions/MergedDegrees.lean)
and use the [ordered wedge](GlobalResolutions/MergedWord.lean) in that
position. A [bijection of arguments](GlobalResolutions/MergedArguments.lean)
prescribes how a two-block shuffle splits the merged row.
The [transported labels](GlobalResolutions/CollisionRefinement.lean)
retain the [order within each row](GlobalResolutions/CollisionRows.lean).
Sorting the two original rows together recovers the unique
[merged assignment and shuffle](GlobalResolutions/CollisionEquiv.lean).
The [inversion count](GlobalResolutions/CollisionInversions.lean) of the
longer assignment is the sum of the two resulting counts.

The [adjacent factors](GlobalResolutions/CollisionProduct.lean) multiply
in word order. Their [sum over internal shuffles](GlobalResolutions/CollisionFactors.lean)
keeps the surrounding factors in place. This proves the
[top coefficient identity](GlobalResolutions/CollisionShuffle.lean)
for any jets with the shared slot. For every path,
[the two top coefficients agree](GlobalResolutions/CollisionIntegral.lean)
at the same base exponent, with `fderiv` taken in the face parameters.
For the clipped path on a simplex of dimension at least two, smooth
relative forms with values in a unital real Banach algebra give equal
integrals at each fixed parameter. The shuffle signs are included.

For letters of ordinary degrees $d_1,\ldots,d_N$ put
$h_i=\sum_{j\le i}(d_j-1)$. The [word exponent](GlobalResolutions/WordExponent.lean)
is $`B(w)=\sum_{i=1}^{N}d_i+\sum_{i=1}^{N-1}h_i`$.
With the [suspended scalar signs](GlobalResolutions/MergedExponent.lean)
of Section 9, the differentiated terms and mergers sum to the
[endpoint and height integrals](GlobalResolutions/OuterTraces.lean)
with the common phase $(-1)^{B(w)+N}$. This
[cancellation](GlobalResolutions/CollisionCancellation.lean) includes
zero-form slots and the empty merger sum for a single letter.

In the scalar trace formula, a function in the first or last slot
contributes a vertex evaluation, which is computed in the
[section on time endpoints](#time-endpoints-and-the-scalar-equation-in-dimension-at-least-two).
Positive endpoint degrees leave only the height faces. The [bar sum reduction](GlobalResolutions/BarFunctionWords.lean)
already treats function inputs at the level of the framed expansion.

## Lower height faces

On an $M$-simplex with $M\ge 2$, setting height $a$ to zero
repeats an ordered coordinate and inserts a [pause](GlobalResolutions/PauseClock.lean).
The [clipped ramps](GlobalResolutions/PauseRamps.lean) give the
[path on the face](GlobalResolutions/PausePath.lean) omitting vertex $a$.
The two affine time formulas have the [same limiting value](GlobalResolutions/PauseBounds.lean)
at the respective ends of the pause. For $a=1$ the pause extends to
time one. Collapsing it [preserves time order](GlobalResolutions/PauseOrder.lean)
on the moving parts.

Restrict to ordered tuples with all $N$ times strictly outside the
closed pause. Apply the [time change](GlobalResolutions/PauseMap.lean)
to each time and keep the other heights. The [image](GlobalResolutions/PauseImage.lean)
misses only tuples with a time at the collapsed instant, a
[null set](GlobalResolutions/PauseNull.lean). The [differential](GlobalResolutions/PauseDerivative.lean)
scales each time by $M/(M-1)$ and fixes each height. The resulting
[Jacobian](GlobalResolutions/PauseJacobian.lean) is $(M/(M-1))^N$.

Differentiate the [samples](GlobalResolutions/HeightSample.lean)
on the height face. If any time lies in the [open pause](GlobalResolutions/PauseStationary.lean),
the [stationary slot](GlobalResolutions/HeightStationary.lean) loses its
time direction and the height trace coefficient vanishes. On the
moving part, almost every tuple has interior free heights and maps
to a differentiability point of all the shorter samples. The
[chain rule](GlobalResolutions/PauseHeightJet.lean) applies there.
[Pull back the fields](GlobalResolutions/FaceJetTop.lean)
and [rescale the directions](GlobalResolutions/ScaleJetTop.lean).
Each assignment uses every time exactly once. Its
[scalar factor](GlobalResolutions/PauseJetScale.lean) equals the Jacobian.

This proves the [lower integral identity](GlobalResolutions/LowerHeightIntegral.lean)
for every nonempty word. Joint local smooth extensions at the fixed
parameter give integrability and, with complete coefficients, convergence
of the regularized traces. The [orientation](GlobalResolutions/HeightOrientation.lean)
gives $(-1)^a$ times the signed integral of the pulled-back word.
For scalar forms of degrees $d_i$ with $M=2+\sum_i(d_i-1)$,
the lower traces give the [inner face integrals](GlobalResolutions/InnerFaces.lean)
of the simplicial coboundary. With positive endpoint degrees the
[source sum](GlobalResolutions/LowerHeightBoundary.lean) now reduces
to these faces and the upper height traces.

## Upper height faces

Set height $a+1$ to one in dimension $M=a+b+2$. At the
[seam](GlobalResolutions/UpperClock.lean) $c=(b+1)/M$ the path
passes through vertex $a+1$. On the earlier interval it traverses
the back simplex and on the later interval the front simplex.
The [clipped ramps](GlobalResolutions/UpperRamps.lean) give
[the two path formulas](GlobalResolutions/UpperPath.lean) with the
actual [simplex embeddings](GlobalResolutions/UpperFaces.lean)
on both closed intervals.

In decreasing time order the first $l$ samples lie on the front
and the remaining $r=N-l$ on the back. The $N+1$
[closed pieces](GlobalResolutions/UpperParts.lean) overlap only at
tuples with a time equal to $c$. The
[order inequalities](GlobalResolutions/UpperOrder.lean#L47)
identify each piece as the
[exact image](GlobalResolutions/UpperChange.lean#L29) of the
[product](GlobalResolutions/UpperProduct.lean) of the smaller
domains, including $l=0$ and $r=0$.

The [chart](GlobalResolutions/UpperChart.lean) first
[rescales the times](GlobalResolutions/UpperRescale.lean)
by $1-c$ and $c$ and then [regroups the coordinates](GlobalResolutions/UpperJoin.lean).
Regrouping preserves volume. The positive
[volume Jacobian](GlobalResolutions/UpperJacobian.lean) in the
[change of variables](GlobalResolutions/UpperChange.lean)
is $(1-c)^l c^r$. This gives a [sum over cuts](GlobalResolutions/UpperCut.lean)
for every integrable coefficient. For smooth relative forms at a fixed
parameter, the [upper trace](GlobalResolutions/UpperTrace.lean)
has integrable summands. With complete coefficients, the
[regularized integrals converge](GlobalResolutions/UpperTraceLimit.lean)
on every cut separately.

The [restricted samples](GlobalResolutions/UpperSamples.lean) agree
locally almost everywhere with the two smaller samples followed by
their face embeddings. Composing with the
[chart derivative](GlobalResolutions/UpperTangent.lean) therefore
gives [two lists of jets](GlobalResolutions/UpperJets.lean).
Keep the [time-first order](GlobalResolutions/UpperAxes.lean).
The [rates of the basic directions](GlobalResolutions/UpperDirections.lean)
multiply to the [Jacobian in every assignment](GlobalResolutions/UpperJetScale.lean).
The resulting [coefficient](GlobalResolutions/UpperBlockTop.lean)
gives the [integral on the product](GlobalResolutions/UpperBlockIntegral.lean).
For a nonempty word with positive endpoint degrees and complete
coefficients, the [signed source sum](GlobalResolutions/UpperBoundary.lean)
is the inner faces plus the cuts with sign $(-1)^{B(w)+a}$
at height $a+1$.

## Factoring the upper cuts

For the ordered $M$-simplex, write $M=a+b+2$. Fix $z_{a+1}=1$ in the
height cube. Take $l$ front letters and $r$ back letters. The
[argument lists](GlobalResolutions/CutAssignment.lean)
concatenate in word order. An argument from the opposite side of the cut
projects to zero, so its [summand vanishes](GlobalResolutions/CutMixed.lean).
Each [supported assignment](GlobalResolutions/CutSupport.lean) comes
from exactly one pair of shorter assignments.

In the [time-first order](GlobalResolutions/CutOrder.lean), every back
time precedes every front height. The joint assignment therefore has
$ar$ extra [inversions](GlobalResolutions/CutInversions.lean).
The [two products](GlobalResolutions/CutFactors.lean) use the actual
face pullbacks. For any ordinary degrees the
[coefficient on the product](GlobalResolutions/CutFactorization.lean)
is $(-1)^{ar}$ times the ordered product of the front and back
coefficients. The front factor carries the base exponent.

Take smooth relative forms with values in a unital real Banach
algebra. Joint local extensions restrict to both faces. At a fixed
parameter, [bilinear integration](GlobalResolutions/CutIntegral.lean)
gives the [product of the integrals](GlobalResolutions/CutBlockIntegral.lean)
in this order. Thus [each clipped cut and the limit of its regularizations](GlobalResolutions/CutTrace.lean)
equal $(-1)^{ar}$ times this [ordered product](GlobalResolutions/CutProduct.lean).

A nonzero [top coefficient](GlobalResolutions/TopDegreeSupport.lean)
requires one degree for each time or height direction. For a nonzero
clipped cut integral the [suspended degrees](GlobalResolutions/CutDegree.lean)
of the two blocks must be [exactly](GlobalResolutions/CutDegreeSupport.lean) $a$ and $b$.
Consequently [at most one height](GlobalResolutions/CutHeight.lean)
contributes at a given time cut. An [empty word](GlobalResolutions/EmptyTop.lean)
at base exponent zero supplies the unit when it has no heights and
[vanishes otherwise](GlobalResolutions/CutEmpty.lean).

## The signed equation for positive-degree words

Let $N\ge1$, $h_i=\sum_{j\le i}(d_j-1)$ and $M=m+2$.
Work at a fixed parameter with smooth relative forms admitting
joint local extensions up to the closed simplex. The coefficient
algebra is a unital real Banach algebra in internal degree zero.
For a cut after $\ell$ letters, the $r=N-\ell$ back letters each
acquire the entire front prefix in the [word exponent](GlobalResolutions/CutExponent.lean).
Thus $B(w)=B(w_{\le\ell})+B(w_{\gt \ell})+rh_\ell$. At a contributing height $a=h_\ell$,
the extra sign cancels the crossing $(-1)^{ar}$. The
[signed product](GlobalResolutions/CutWordSign.lean) also holds off
this support, where both sides vanish.

A zero-based height index $a$ sets $z_{a+1}=1$ in the height cube.
The common vertex has label $a+1$ among $0,\ldots,M$.
The [restrictions](GlobalResolutions/CutRestrictions.lean) use
the original slot indices and the two affine faces. The
[face product](GlobalResolutions/CutFaceProduct.lean) multiplies
their signed integrals in word order. In positive dimension an
incompatible degree gives zero. The empty word contributes the
unit on an edge and zero in higher dimensions. At each height and cut,
the [signed clipped integral and regularized limit](GlobalResolutions/CutSignedTrace.lean)
give this product with the sign $(-1)^{h_\ell}$. Summing over
[heights](GlobalResolutions/CutHeightSum.lean) leaves at most one nonzero
term for each fixed time cut. Distinct cuts can share that height.

At the two extremes the [ordinal maps](GlobalResolutions/CutOuterFaces.lean)
omit vertices $0$ and $M$. Their [integrals](GlobalResolutions/CutOuterIntegrals.lean)
complete the [full simplicial differential](GlobalResolutions/CutDifferential.lean)
with signs $1$ and $(-1)^M$. For proper cuts the
[positive-dimensional products](GlobalResolutions/CutPositiveCup.lean)
use vertex $1+h_\ell$ whenever $0\le h_\ell\le m$.

The [height boundary](GlobalResolutions/SignedHeightBoundary.lean)
has this signed form for arbitrary ordinary degrees. The source
formula retains the two time integrals. The first vanishes for a
positive first degree and the last for a positive last degree.
[Degree support](GlobalResolutions/SignedWordDegree.lean) forces
$h_N=m$ for a nonzero term. A [function slot](GlobalResolutions/SignedWordFunction.lean)
kills each original word integral on a positive-dimensional face.

For $d_i>0$ and $h_N=m$, every proper cut has a
[specified height](GlobalResolutions/CutPrefixHeight.lean).
The [scalar bar equation](GlobalResolutions/PositiveBarEquation.lean)
preserves the order of coefficient multiplication. For one letter,
the proper cup sum and the adjacent-merger sum are empty.

## Time endpoints and the scalar equation in dimension at least two

Let $M=m+2$ and $N=n+1$. The two outer time faces are $t_1=1$ and
$t_N=0$. Fix $x\in P$ with $P$ a subset of a real normed space.
Each relative form has joint local smooth extensions on the product
of $P$ with the closed simplex. The coefficients lie in a unital
real Banach algebra in internal degree zero.

The [restricted jets](GlobalResolutions/EndpointJets.lean)
of the other letters coincide with those of the shorter word.
On the height cube the fixed letter samples vertex $0$ or $M$,
respectively.

When its ordinary degree is zero, [deleting its row](GlobalResolutions/EndpointAssignment.lean)
keeps the inversion count and all the shuffle weights. The
[jet product](GlobalResolutions/EndpointFactors.lean) keeps the
factor on its original side. Pulling a positive-degree form
back to a vertex gives zero. These formulas yield the
[trace identities](GlobalResolutions/EndpointTrace.lean)
on the ordered box and their
[integrals and regularized limits](GlobalResolutions/EndpointIntegral.lean).

Write $G_p$ for the [component](GlobalResolutions/ScalarComponent.lean)
in simplex dimension $p$. A nonzero vertex component requires a
word consisting of one function. The auxiliary empty word gives
the unit on an edge and zero in other dimensions. For a
[function in the first or last slot](GlobalResolutions/EndpointValues.lean),
the corresponding signed time terms are

$$
-f_1(v_0)G_M(w_{>1}),\qquad
 (-1)^{h_{N-1}}G_M(w_{\le N-1})f_N(v_M).
$$

The [integer exponents](GlobalResolutions/EndpointExponent.lean)
give both [endpoint signs](GlobalResolutions/SignedTimeEndpoint.lean)
even for negative prefixes. A [nonzero product](GlobalResolutions/EndpointDegree.lean)
requires $h_N=m$. An interior function or two distinct function
slots force the [source sum](GlobalResolutions/EndpointFunction.lean) to vanish.
Individual derivative and merger terms can cancel at a function input.

For each proper cut the [ordered product](GlobalResolutions/ScalarCut.lean)
uses two face restrictions. At the [end vertices](GlobalResolutions/ScalarVertices.lean)
these are a vertex and the whole simplex. At an
[interior vertex](GlobalResolutions/ScalarInterior.lean) they give
the product from the upper height face. The
[sum of all three parts](GlobalResolutions/EndpointCup.lean)
includes both endpoint tests even at the single cut of a binary word.
The cut after $\ell$ letters selects [vertex](GlobalResolutions/ScalarCup.lean)
$1+h_\ell$ when this index lies in $0,\ldots,M$ and gives zero otherwise.
Summing over all possible labels gives the
[same product](GlobalResolutions/ScalarEndpointCup.lean).

The [scalar bar equation](GlobalResolutions/ScalarBarEquation.lean)
holds for all ordinary degrees. It includes all vertex omissions,
one ordered product per proper cut, each differentiated letter
and each adjacent merger. If $h_N\ne m$ all these terms vanish.
Separate formal results treat vanishing on degeneracies, graded signs
and convergence of the inserted series in a fixed frame.

## The scalar equation on all simplices

At a fixed parameter, the [scalar bar equation](GlobalResolutions/ScalarAllDimensions.lean)
holds for every nonempty word and every simplex dimension $p$.
The [word operations](GlobalResolutions/ScalarOperations.lean) take
relative exterior derivatives and ordered wedges. In positive
dimension they agree by definition with the operations on the
integral. Use all omissions when $p>0$ and zero at a vertex.

The [degree calculation](GlobalResolutions/ScalarDimensionSupport.lean)
forces each summand to vanish unless $p=2+h_N$. In particular a
negative equation degree gives zero in every simplex dimension.
At a [vertex](GlobalResolutions/ScalarVertexEquation.lean), the only
possible nonzero equation terms come from two functions. The signed
cut and the signed merger both give the negative of their ordered
product.

On an edge a nonzero component requires $h_N=0$. A letter of degree
different from one gives a zero edge factor. Thus a nonzero integral
requires one-forms throughout.
The [factor](GlobalResolutions/ScalarEdgeFactor.lean) evaluates the
one-form on the positive tangent at reversed time. The $N$ reversed tangent
signs cancel the word sign. The resulting [ordered integral](GlobalResolutions/ScalarEdgeIntegral.lean)
on an empty list gives one. This auxiliary value occurs for the empty
complement of a single letter.

At a marked slot the [time derivative](GlobalResolutions/ScalarEdgeCalculus.lean)
of the function value is the negative of the factor from its relative
differential. The [lists](GlobalResolutions/ScalarEdgeLists.lean)
before and after the slot retain their order. The [changed factors](GlobalResolutions/ScalarEdgeOperations.lean)
identify the two [neighboring products](GlobalResolutions/ScalarEdgeWalls.lean).
A function lowers the suspended prefix by one. This gives the
[merger sign](GlobalResolutions/ScalarEdgeSigns.lean) on summing the
two traces. The [endpoint sum](GlobalResolutions/ScalarEdgeEnds.lean)
puts the value at $v_0$ on the left and the value at $v_1$ on the
right. Their reversed times are one and zero, respectively.

Applying [ordered integration by parts](GlobalResolutions/ScalarEdgeBoundary.lean)
at each slot gives precisely the [edge target](GlobalResolutions/ScalarEdgeCups.lean).
For a [single function](GlobalResolutions/ScalarEdgeEquation.lean)
this reads $G_1(d_\Delta f)=f(v_1)-f(v_0)$.

## The graded equation with insertions

Fix the number of insertions at each object. For a word of length $N$,
write $m_i$ for the total degree and $q_i$ for the ordinary form degree
at occurrence $i$. An inserted structure form has total degree one.
The [two suspended degrees](GlobalResolutions/InsertedDegrees.lean)
of a prefix are $\sum(m_i-1)$ and $\sum(q_i-1)$. The
[matrix exponent](GlobalResolutions/InsertedMatrix.lean) of the word is
$\kappa=\sum_{i\lt j}(m_i-q_i)(q_j-1)$.

For a contributing word of positive ordinary degrees, the
[degree bounds](GlobalResolutions/InsertedLetters.lean) allow a derivative
at any slot and a product at any adjacent pair. The
[ordered replacements](GlobalResolutions/InsertedChanges.lean) preserve
the unchanged occurrences. Moving a
[real scalar at one slot](GlobalResolutions/InsertedScale.lean)
outside the integral identifies the
[changed integrals](GlobalResolutions/InsertedChangedValues.lean)
with those in the scalar equation. The
[sign identities](GlobalResolutions/InsertedSigns.lean) separate the
[total and ordinary prefixes](GlobalResolutions/InsertedPrefixes.lean).
After extracting the bare morphism sign and $(-1)^\kappa$, the
[local signs](GlobalResolutions/InsertedOperationSigns.lean) give the
[scalar input terms](GlobalResolutions/InsertedInputTerms.lean).

On the output side the same common sign multiplies the
[alternating sum over omissions](GlobalResolutions/InsertedFaces.lean).
At a cut after $i$ letters the two
[restricted words](GlobalResolutions/InsertedSplits.lean) use their
[ordered values](GlobalResolutions/InsertedValues.lean) on faces meeting
at a vertex $r$. For a nonzero product the
[front factor](GlobalResolutions/InsertedRestriction.lean) forces
$r=1+\sum_{j\le i}(q_j-1)$. Summing the
[graded products](GlobalResolutions/InsertedCups.lean) over both indices
gives precisely the cup sum of the
[scalar equation on the selected forms](GlobalResolutions/InsertedScalar.lean).

This proves the [positive-degree case](GlobalResolutions/InsertedPositive.lean).
At a [vertex](GlobalResolutions/InsertedVertex.lean) the sole cut and
the merger agree for each two-letter word. Together with the function
calculation this gives [the finite equality](GlobalResolutions/InsertedWords.lean)
for every simplex dimension, arity, insertion count and ordinary
assignment. It holds at a point of the parameter set for smooth relative
forms with values in a unital real Banach algebra. Summation on a finite-dimensional
parameter domain $P$ with `UniqueDiffOn ℝ P` gives the equation of the
two series. The target of an extended chart intersected with an open
set has this property. For [normal convergence and smooth dependence](GlobalResolutions/BarCharts.lean)
use joint local extensions of all components in the chart and simplex
variables, including zero-forms.

For finite graded real matrices in one common frame, flatness of the
structure forms gives the [object and Taylor equations](GlobalResolutions/InsertedFramed.lean)
on the representable simplex. The identity is closed for the resulting
twisting cochain. The path may repeat object labels and the morphisms
may be arbitrary homogeneous inputs.

## A closed zero-form in a Taylor word

For an equation at a [single parameter](GlobalResolutions/BarSmoothSlice.lean),
it suffices that each component extend smoothly in the simplex variables
near each point of the closed simplex. Joint local extensions in a parameter chart
supply this condition. Freeze the parameter on the real line and use
[precomposition](GlobalResolutions/BarCochainParameters.lean) to recover
the [object and Taylor equations](GlobalResolutions/BarFramedSlice.lean)
for the given data. Assume graded matrix support for all inputs and
flatness of the structure forms on that simplex.

In a composable word let $g$ be a degree-zero morphism with only its
function component and with vanishing [Hom differential](GlobalResolutions/ClosedSlotHom.lean).
It can vary over the simplex. Multiplication on either side is the
ordinary [ordered matrix product](GlobalResolutions/ClosedSlotProduct.lean).
In arity one the [vertex cochain](GlobalResolutions/ClosedSlotVertex.lean)
of $g$ [intertwines the object cochains](GlobalResolutions/ClosedSlotUnary.lean),
including their edge projectors.

In higher arity the Taylor value and every Hom term vanish.
Only [adjacent compositions](GlobalResolutions/ClosedSlotPairs.lean)
involving $g$ can contribute. Each such composition
[omits the intermediate object](GlobalResolutions/ClosedSlotLabels.lean)
and deletes the degree of $g$. At an interior slot all
[proper cut products](GlobalResolutions/ClosedSlotCuts.lean) vanish.
The two neighboring compositions have opposite signs, so their
unsigned Taylor values agree.

At either end the surviving cut isolates $g$ as a
[unary factor](GlobalResolutions/ClosedSlotOuter.lean).
Its sign in the equation agrees with that of the
[adjacent composition](GlobalResolutions/ClosedSlotEnds.lean).
The [resulting identities](GlobalResolutions/ClosedSlotSlide.lean)
give left multiplication by $g$ at the first vertex on the target side
and right multiplication by $g$ at the last vertex on the source side.
The other morphisms may be arbitrary homogeneous inputs.

## Changing all frames on one simplex

Consider two framed words with the same morphism degrees. Assume
smoothness on the slice, graded block support and flatness of the
structure forms in each frame. At object $j$ let $A_j$ and $`A'_j`$ be the
structure forms in the original and in the primed frame. Let $g_j$ be a
smooth function of total degree zero from the primed frame to the original
frame that is closed for the Hom differential, which means
$`d_\Delta g_j+A_jg_j=g_jA'_j`$. Let $V$ and $V'$ be the respective Taylor cochains for
$k>0$ arrows. Number the arrows from zero in source order and assume
$`g_{j+1}\phi'_j=\phi_jg_j`$.

Insert $g_j$ between the primed prefix and original suffix.
This [mixed word](GlobalResolutions/FrameChangeWord.lean) contains two
occurrences of object $j$. Its
[framing, flatness and smoothness](GlobalResolutions/FrameChangeInputs.lean)
follow from the original hypotheses. Composing along either side of
a [commuting square](GlobalResolutions/FrameChangePair.lean) gives the
same cochain. Alternating these equalities with the interior identity
gives, on every simplex operator $\sigma:[q]\to[p]$,

$$
g_k(\sigma(0)) V'(\sigma) = V(\sigma) g_0(\sigma(q)).
$$

This [Taylor identity](GlobalResolutions/FrameChangeSlide.lean) and
the [object identity](GlobalResolutions/FrameChangeObject.lean)
hold for closed maps, including singular ones. The latter retains
the summand projector on each edge.

For changes of frame $g_j$ with inverses $u_j$ on the summands,
the formulas $`A'_j=u_j A_j g_j+u_j d_\Delta g_j`$ and
$`\phi'_j=u_{j+1}\phi_j g_j`$ imply closedness and the commuting
squares. The [relative differential](GlobalResolutions/FrameChangeClosed.lean)
of $g_j$ stays in its matrix block up to the boundary. The
[endpoint formulas](GlobalResolutions/FrameChangeGauge.lean)
then follow by applying the target inverse at the first vertex.
In particular, $V'(\sigma)=u_k(\sigma(0)) V(\sigma) g_0(\sigma(q))$.
The same formula holds for the object cochain at a single object.

## Deriving the transformed inputs

Start with one smooth flat framed word. Take smooth degree-zero
functions $g_j,u_j$ between the two lists of summands in opposite
directions. Assume $g_ju_j=P_j$ and $u_jg_j=P'_j$, the two
summand projectors. The [gauge formulas](GlobalResolutions/GaugeTransform.lean)
define the second word. The [smoothness and support proofs](GlobalResolutions/GaugeInputs.lean)
also apply to any representatives that agree with these formulas on
the closed simplex. They use the [fixed-parameter calculus](GlobalResolutions/GaugeSlice.lean)
and the [graded block rules](GlobalResolutions/BarMorphismSupport.lean).

In the [ordered wedge](GlobalResolutions/GaugeShuffle.lean), a
one-form taking argument $i$ crosses $i$ arguments on the left and
$b-i$ on the right, with $b$ other arguments. For a form $A$ of total
degree one, the [internal crossing](GlobalResolutions/GaugeOneForm.lean)
in $`A\,d_\Delta g`$ adds $1-b$ to the exponent on the right. This gives the minus sign in
the second of the [two product rules](GlobalResolutions/GaugeLeibniz.lean),

```math
d_\Delta(gB)=(d_\Delta g)B+g\,d_\Delta B,\qquad
d_\Delta(Ag)=(d_\Delta A)g-A\,d_\Delta g.
```

Differentiating $d_\Delta g+Ag=gB$ gives
$g(d_\Delta B+B^2)=(d_\Delta A+A^2)g$.
This [curvature identity](GlobalResolutions/GaugeCurvature.lean)
holds even for singular comparisons. For a change of frame,
$B=A'$ and the inverse on the target summand gives
[flatness](GlobalResolutions/GaugeFlat.lean). The
[object and Taylor formulas](GlobalResolutions/GaugeLaw.lean)
now require just the original flat word and the changes of frame.
At a fixed parameter every form component must admit a local smooth
extension in the simplex variables at each point of the closed simplex.

## Local frames on a whole simplex

For the frame step of Lemma 9.6, split each finite projective coefficient
off a finite free module. The [splitting on real fibers](GlobalResolutions/FrameFiber.lean)
identifies $\mathbb R_x\otimes_A V$ with the image of the evaluated
idempotent $P(x)$. In a [frame](GlobalResolutions/FrameImage.lean)
$C,D$ the columns and rows satisfy $CD=P$ and $DC=1$. The
[tensor coordinates](GlobalResolutions/FrameCoordinates.lean) of a
section are the rows applied to its evaluated free coordinates. Conversely,
each frame vector is a sum of evaluated generators with coefficients from
the corresponding column.

The [elementary comparison](GlobalResolutions/FrameIntertwiner.lean)
$QP+(1-Q)(1-P)$ intertwines two idempotents and is invertible near
$P=Q$. Assume that the evaluation of every scalar, and so $P$, has a smooth
extension to a neighborhood of the parameter set times the closed simplex.
First compare at vertex zero as the parameter varies. A
[uniform subdivision](GlobalResolutions/FrameSubdivision.lean) then
gives [invertible factors](GlobalResolutions/FrameNearby.lean) along
every radial segment in each nearby simplex. Multiply later factors
on the left. The [product and inverse](GlobalResolutions/FrameRadial.lean)
have joint [smooth extensions](GlobalResolutions/FrameExtension.lean),
including at corners. Transport a [basis of the initial image](GlobalResolutions/FrameBasis.lean)
and its coordinate map to get a [local frame](GlobalResolutions/FrameLocal.lean).
This finite product serves only to choose coordinates.

For [a finite family](GlobalResolutions/FrameProjective.lean) take a
common parameter neighborhood. For $A=C^\infty(M)$ the
[manifold theorem](GlobalResolutions/FrameManifold.lean) uses a base
map in a parameter chart admitting local smooth extensions jointly in the
parameters and simplex variables. The coordinates [restrict to faces](GlobalResolutions/FramePullback.lean).
The [transition matrices](GlobalResolutions/FrameTransition.lean) satisfy
the cocycle rule on overlaps. Even for different free presentations,
[the matrix of a module map](GlobalResolutions/FrameMap.lean) is smooth
and represents its base change on the tensor fibers.

## Relative connections on a moving image

At a fixed parameter write $d=d_\Delta$. Use a single finite graded
matrix algebra for the ambient and coordinate summands. Let $A$ denote
the structure forms, $\Phi$ the morphisms and $P$ a moving zero-form
projection at each object. Assume smooth local extensions in the simplex
variables and the prescribed blocks and total degrees. The two
[image conditions](GlobalResolutions/ImageConnection.lean) are

$$
P(dP+AP)=dP+AP,\qquad (dA+A^2)P=0.
$$

The first says the connection preserves the image. The second asks
for flatness there.

In an [image frame](GlobalResolutions/ImageFrame.lean), smooth
homogeneous zero-forms $C,D$ satisfy $CD=P$ and $DC=\Pi$ for the
fixed coordinate projector $\Pi$. The [coordinate forms](GlobalResolutions/ImageInputs.lean)
$`B=DAC+D\,dC`$ and $\Psi=D_{\rm target}\Phi C_{\rm source}$ have
the required smoothness, endpoints and degrees.
[Differentiating](GlobalResolutions/ImageDifferential.lean) $PC=C$
and $CD=P$ gives the [equivalence](GlobalResolutions/ImagePreservation.lean)
between preservation and $dC+AC=CB$.
Under preservation, [curvature naturality](GlobalResolutions/ImageCurvature.lean)
gives $dB+B^2=D(dA+A^2)C$. Thus the second condition is
[equivalent to flatness in coordinates](GlobalResolutions/ImageFlat.lean).

For a second frame of the same $P$, form the
[transitions](GlobalResolutions/ImageTransition.lean) $g=DC'$ and
$u=D'C$. The identities $C'=Cg$ and $D'=uD$ give the
[two gauge laws](GlobalResolutions/ImageChange.lean) of Lemma 9.6.
Now assume both image conditions. For every simplex operator, the
[coordinate values](GlobalResolutions/ImageGauge.lean) then transform by
$u$ at the first vertex and $g$ at the last.
The [ambient matrices](GlobalResolutions/ImageEndpoints.lean)
$`C(\mathrm{first})\,V\,D(\mathrm{last})`$ agree for both choices.
On the [original simplex](GlobalResolutions/ImageSeries.lean)
this includes the coordinate projector on object edges.
The [induced linear maps](GlobalResolutions/ImageMap.lean) preserve
identities on the image fibers. They preserve composition when the
left factor lies in the prescribed coordinate block. The object and
Taylor maps between those ranges are
[independent of the frame](GlobalResolutions/ImageIntrinsic.lean).

## Graded frames and tensor fibers

Choose [finite free splittings](GlobalResolutions/FrameGradedSplit.lean)
of all the graded pieces before evaluating the scalar ring. The
[graded frame](GlobalResolutions/FrameFamily.lean) uses a single
parameter neighborhood for the finite list. Each piece has its own
free dimension and frame rank. The frame ranks agree wherever two
frames of the same projections overlap.

Give each object occurrence a [pair of labels](GlobalResolutions/FrameGradedIndex.lean),
one for its free summand and one for its coordinates.
[Padding](GlobalResolutions/FrameEmbedding.lean) the
[rectangular blocks](GlobalResolutions/FrameGradedBlock.lean) by zeros
puts all grades and occurrences into the same matrix algebra. The
[combined matrices](GlobalResolutions/FrameGradedMatrix.lean) satisfy
$CD=P$ and $DC=\Pi$ for the evaluated projection and coordinate
projector, even when a summand is empty.

These [relative zero-forms](GlobalResolutions/FrameZeroForm.lean)
are jointly smooth and give [image frames on each slice](GlobalResolutions/FrameGradedForms.lean).
For coefficients over the smooth functions on a manifold, the
[existence theorem](GlobalResolutions/FrameGradedManifold.lean)
uses a base map with local smooth extensions in the parameters and
simplex variables together.

At a point $z$ the [combined splitting](GlobalResolutions/FrameTensorSplit.lean)
identifies the [direct sum](GlobalResolutions/FrameTensorRange.lean)
of the fibers $\mathbb R_z\otimes_A V^g$ with the range of $P(z)$.
The [identification](GlobalResolutions/FrameGradedFiber.lean) sends
each homogeneous tensor to its own degree block. Use the respective
scalar evaluations at both ends to obtain [linear maps between tensor fibers](GlobalResolutions/FrameTensorMap.lean).
At a common parameter, fix the free presentation, evaluations, grading
and ambient word. Assume slice smoothness, graded block support and
the two image conditions. For frames with the same coordinate dimensions,
the [object and Taylor maps](GlobalResolutions/FrameTensorValues.lean)
on the tensor fibers agree at every simplex operator.

## Relative differentials on projected columns

On a closed simplex fix a smooth graded [projection](GlobalResolutions/ProjectedImage.lean)
$P$ and a [relative differential](GlobalResolutions/ProjectedDifferential.lean)
$D$ on the matrices $U$ of forms with $PU=U$. The matrix $K=D(P)$
[determines](GlobalResolutions/ProjectedGenerators.lean) the operator.
The right Leibniz rule gives $`D(U)=KU+P\,dU`$ and implies
[real linearity](GlobalResolutions/ProjectedGenerators.lean) on these inputs
by the [linearity rules for forms](GlobalResolutions/ProjectedLinearity.lean).

The [ambient structure form](GlobalResolutions/ProjectedAction.lean)
$A=K-dP$ satisfies $AP=A$. Its covariant derivative agrees with $D$ on
the image. Any [other extension](GlobalResolutions/ProjectedExtension.lean)
has the same restriction on the right by $P$. The second derivative of
the [generator columns](GlobalResolutions/ProjectedColumns.lean) equals
[curvature](GlobalResolutions/ProjectedCurvature.lean) times $P$.
Consequently $D^2=0$ gives [flatness on the image](GlobalResolutions/ProjectedRealization.lean).
No condition is imposed on the curvature on complementary inputs.

On a [closed edge](GlobalResolutions/ProjectedEdge.lean) the projected
derivative $`P\,d`$ is a differential. More generally, for smooth $K$ of
degree one, assume $PK=K$, $`KP+P\,dP=K`$ and $`K^2+P\,dK=0`$.
[Associativity](GlobalResolutions/ProjectedEdgeAlgebra.lean) and the
[graded action](GlobalResolutions/ProjectedActionLaws.lean) give a
[converse on edges](GlobalResolutions/ProjectedEdgeLaws.lean).
The formula $`U\mapsto KU+P\,dU`$ defines such a differential.

In any simplex dimension, [assemble the word](GlobalResolutions/ProjectedWord.lean)
from the operators and smooth graded arrow matrices. In a moving frame with
columns $C$ and inverse rows $B$, the [object matrix](GlobalResolutions/ProjectedCompression.lean)
is $`B\,D(C)`$. With fixed evaluated splittings and matching coordinate
dimensions, the [tensor maps](GlobalResolutions/ProjectedTensor.lean)
for objects and positive Taylor arities agree in two frames at every
simplex operator.

## Right-linear maps on projected columns

The signed product of relative forms is [associative](GlobalResolutions/ProjectedAssociativity.lean)
in every simplex dimension. Apply the [coordinate product rule](GlobalResolutions/ProjectedPartial.lean),
expand the [exterior derivative](GlobalResolutions/ProjectedCoordinateRule.lean)
and account for the [crossing sign](GlobalResolutions/ProjectedRightRule.lean)
to get the [graded Leibniz rule](GlobalResolutions/ProjectedLeibniz.lean)
on the closed simplex. The square of the [covariant derivative](GlobalResolutions/ProjectedCovariantLaws.lean)
acts by curvature. It [vanishes on the image](GlobalResolutions/ProjectedActionSquare.lean)
under the generator equations above. Thus those equations
[characterize](GlobalResolutions/ProjectedOperatorExistence.lean)
the possible values of $D(P)$ in all dimensions.

Fix smooth graded projections $Q$ at the source and $P$ at the target.
A degree-$`m`$ [right-linear map](GlobalResolutions/ProjectedMorphism.lean)
$\Phi$ acts on every smooth $U$ with $QU=U$ by
[left multiplication](GlobalResolutions/ProjectedMapAction.lean)
with $Y=\Phi(Q)$. The [possible matrices](GlobalResolutions/ProjectedLeftMultiplication.lean)
are exactly the smooth graded matrices of that degree and block with
$PY=Y=YQ$. [Composition](GlobalResolutions/ProjectedMapComposition.lean)
is matrix multiplication in order. Equality here means equality of
every form component on the closed simplex at one parameter.

For differentials $D$ on the target and $F$ on the source, the
[commutator](GlobalResolutions/ProjectedCommutator.lean)
$D\Phi-(-1)^m\Phi F$ is a [map](GlobalResolutions/ProjectedMapDifferential.lean) of degree $m+1$.
The [right-linearity proof](GlobalResolutions/ProjectedCommutatorLinear.lean)
uses [linearity on the images](GlobalResolutions/ProjectedMapLinearity.lean)
and the [matrix product rules](GlobalResolutions/ProjectedProductLinearity.lean).
The differential [squares to zero and obeys the graded composition rule](GlobalResolutions/ProjectedCommutatorLaws.lean).
Choose ambient forms with $(d+A)P=D(P)$ and $(d+B)Q=F(Q)$.
The [commutator matrix](GlobalResolutions/ProjectedCommutatorMatrix.lean)
is $(dY+AY-(-1)^mYB)Q$. Differentiating $YQ=Y$ explains the
[final projection](GlobalResolutions/ProjectedHomRestriction.lean).

[Differentiating the frame columns](GlobalResolutions/ProjectedCoordinateAction.lean)
gives the connection matrix. In a single frame the identity gives the coordinate
projector. Between two frames of the same object it gives the transition matrix.
With one frame at each occurrence, taking coordinates preserves
[composition](GlobalResolutions/ProjectedMapCoordinates.lean) and the
[Hom differential](GlobalResolutions/ProjectedHomCoordinates.lean).
A [word of such maps](GlobalResolutions/ProjectedMorphismWord.lean)
gives a [smooth flat word on the slice](GlobalResolutions/ProjectedWordCoordinates.lean).
The [source operations](GlobalResolutions/ProjectedWordOperations.lean)
agree with those in the transformed word. The [cochains](GlobalResolutions/ProjectedSourceCochains.lean)
obtained by differentiating and composing the maps before evaluating on
the frame [coincide](GlobalResolutions/ProjectedSourceComparison.lean)
with the framed sums on [all faces](GlobalResolutions/ProjectedCochainCongruence.lean).
This gives the [object and Taylor equations](GlobalResolutions/ProjectedEquations.lean)
for these inputs. For one evaluated graded splitting and equal coordinate
dimensions, the [tensor fiber maps](GlobalResolutions/ProjectedMorphismTensor.lean)
agree across frames.

## Scalar extension and forms-first signs

For the algebraic step of Lemma 9.3 take a dg map $g:B\to C$ of unital
associative real algebras. The [integer grading](GlobalResolutions/BalancedGrading.lean)
is an internal direct sum. It allows infinitely many nonzero pieces in
either direction. For a [right module](GlobalResolutions/BalancedModule.lean)
$M$ the [quotient](GlobalResolutions/BalancedTensor.lean) of $M\otimes_{\mathbb R} C$
imposes $(mb)\otimes c=m\otimes g(b)c$ on all inputs. Its universal
property includes uniqueness. [Degree projections](GlobalResolutions/BalancedTensorGrade.lean)
show that the spans of homogeneous tensors of fixed total degree form
an internal direct sum. [Multiplication in the last factor](GlobalResolutions/BalancedAction.lean)
gives a [graded right action](GlobalResolutions/BalancedRight.lean).

Let $M$ have a flat connection, which is an operator of degree one with
square zero and the [right Leibniz rule](GlobalResolutions/BalancedDifferential.lean).
The two presentations of a tensor have the same
[differential](GlobalResolutions/BalancedDescent.lean) because $g(d_B b)=d_Cg(b)$.
This includes $b$ of degree zero. The [resulting connection](GlobalResolutions/BalancedConnection.lean)
is again flat. On [Hom complexes](GlobalResolutions/BalancedHom.lean),
[extension](GlobalResolutions/BalancedHomExtension.lean) preserves identity,
composition and the commutator differential in every degree.

For a [degree-zero base](GlobalResolutions/BalancedBaseGrade.lean) $A$
and a graded map $A\to B$, the [base actions](GlobalResolutions/BalancedBase.lean)
give the [ordinary tensor product](GlobalResolutions/BalancedOrdinary.lean)
when $A$ is commutative. [Iterated extension](GlobalResolutions/BalancedIteration.lean)
sends $(v\otimes b)\otimes c$ to $v\otimes g(b)c$.
For graded commutative $C$, the [Koszul sign](GlobalResolutions/BalancedTwist.lean)
and the [flip](GlobalResolutions/BalancedBraid.lean) identify the result with
[forms written first](GlobalResolutions/BalancedForms.lean), $C\otimes_A V$.
[Conjugation](GlobalResolutions/BalancedConjugate.lean) and the
[interchange law](GlobalResolutions/BalancedInterchange.lean)
give the [left differential](GlobalResolutions/BalancedLeft.lean) and
[arrows](GlobalResolutions/BalancedLeftMap.lean). On $c\otimes v$ their
[signs](GlobalResolutions/BalancedFormsRules.lean) are $(-1)^{|c|}$ and
$(-1)^{m|c|}$ for a map of degree $m$.

## Scalar forms on a closed simplex

Fix a parameter $x$ in an arbitrary type and a simplex dimension $p$.
Each ordinary component has a local smooth extension in the simplex variables
at every point of the closed ordered simplex. The [space of restrictions](GlobalResolutions/ScalarSlice.lean)
identifies representatives exactly when their values at $x$ agree there.
The [integer grading](GlobalResolutions/ScalarSliceGrade.lean) is the internal
direct sum by ordinary degree, with zero pieces outside $0,\ldots,p$.

For a homogeneous left input of degree $i$, the [multiplication](GlobalResolutions/ScalarSliceProduct.lean)
agrees with the graded bar product at $i$. In each contributing split $a+b=k$,
$a=i$ cancels the coefficient sign $(-1)^{(i-a)b}$. Thus for mixed forms
the [component formula](GlobalResolutions/ScalarSliceEvaluation.lean) is
$\sum_{a+b=k} U_a\wedge V_b$. The [block permutation](GlobalResolutions/ScalarSliceWedge.lean)
makes $ab$ crossings. This gives the [interchange sign](GlobalResolutions/ScalarSliceCommute.lean)
and [graded commutativity](GlobalResolutions/ScalarSliceRing.lean).

The [relative differential](GlobalResolutions/ScalarSliceDifferential.lean)
uses derivatives within the simplex. It squares to zero and satisfies the
graded Leibniz rule, including at corners. For every simplex operator,
[pullback of representatives](GlobalResolutions/ScalarSlicePull.lean) descends
to a [dg algebra map](GlobalResolutions/ScalarSlicePullback.lean) preserving
identities and composition. [Evaluation](GlobalResolutions/ScalarSlicePoint.lean)
at a point takes the zero-form component and is a dg map to the reals.
It is bijective in simplex dimension zero.

## Jointly smooth scalar families

For a parameter set $P$ in a real normed space, the [family algebra](GlobalResolutions/ScalarFamily.lean)
is the image in the product of the slice algebras of forms with joint local
smooth extensions on $P\times\Delta^p$. The [grading](GlobalResolutions/ScalarFamilyGrade.lean)
is internal. The [differential](GlobalResolutions/ScalarFamilyDifferential.lean)
acts along the simplex, and [degree zero](GlobalResolutions/ScalarFamilyFunctions.lean)
consists of jointly smooth functions. [Slice and point evaluation](GlobalResolutions/ScalarFamilyEvaluation.lean)
are dg maps. Restriction to one parameter is surjective and is bijective
for a singleton domain.

[Simplex operators](GlobalResolutions/ScalarFamilySimplex.lean) commute with
[changes of parameter](GlobalResolutions/ScalarFamilyChange.lean). The latter
use [local extensions](GlobalResolutions/ScalarFamilyParameter.lean) of the map
on the source set and [relabelling](GlobalResolutions/ScalarSliceRelabel.lean)
of each restricted slice. [Local representatives](GlobalResolutions/ScalarFamilyLocal.lean)
that agree on overlaps determine a [unique restricted family](GlobalResolutions/ScalarFamilyGluing.lean).

On a parameter manifold, [compactness of the simplex](GlobalResolutions/ScalarFamilyCharts.lean)
gives a common chart neighborhood for the local extensions in all degrees.
The [chart criterion](GlobalResolutions/ScalarFamilyManifold.lean) identifies
[global sections](GlobalResolutions/ManifoldScalar.lean) with fields of slices
locally in the chart algebras. They form a [graded-commutative algebra](GlobalResolutions/ManifoldScalarGrade.lean)
with [relative differential](GlobalResolutions/ManifoldScalarDifferential.lean)
and [glue uniquely](GlobalResolutions/ManifoldScalarGluing.lean) over open covers.
[Global pullbacks](GlobalResolutions/ManifoldScalarPullback.lean) use
[continuous parameter maps with local smooth coordinate extensions](GlobalResolutions/ManifoldParameter.lean)
in the chosen charts. For a boundaryless source this follows from smoothness
in the manifold sense.

## Smooth function pullback and the anchor equation

For $x$ a parameter and $t$ in the closed ordered simplex, let $\sigma(x,t)$
be a point of the base manifold $N$. The [joint smoothness hypothesis](GlobalResolutions/MCJoint.lean)
requires a local extension near each pair. It allows an empty domain and
is stable under [parameter and simplex substitution](GlobalResolutions/MCJointPullback.lean).
[Point evaluation](GlobalResolutions/MCFunctionValues.lean) characterizes the
[graded algebra map on smooth functions](GlobalResolutions/MCFunctions.lean).
It sends $f$ to $f\circ\sigma$ in degree zero. Its
[naturality and evaluation formulas](GlobalResolutions/MCFunctionPullback.lean)
agree with the ring maps used in the projective frames.

The [relative velocity](GlobalResolutions/MCVelocity.lean) uses the derivative
within the closed simplex. The chain rule tests every direction, including
at a boundary point. [Global smooth functions](GlobalResolutions/MCTangentSeparation.lean)
separate tangent vectors via a linear function in a chart and a cutoff.
For a bundle with model fiber $B$,
a smooth fiberwise linear anchor $\rho$ [acts on functions](GlobalResolutions/MCTangentEvaluation.lean)
by [smooth covectors](GlobalResolutions/MCCovectors.lean)
and [derivations](GlobalResolutions/MCAnchorDerivation.lean). They
[agree on sections](GlobalResolutions/MCFunctionSections.lean).

The [degree-one datum](GlobalResolutions/MCJointOne.lean) assigns a linear map
$\alpha_{x,t}$ from simplex directions to the fiber at $\sigma(x,t)$.
It has joint local extensions into the total space on every constant
direction. [Slice evaluation](GlobalResolutions/MCScalarValues.lean) detects
[functions and one-forms](GlobalResolutions/MCFormValues.lean). Expanding in
[coordinate differentials](GlobalResolutions/MCOneForm.lean) gives
[pullback of fiberwise linear functions](GlobalResolutions/MCCovectorPullback.lean).
Write $Qf=df\circ\rho$ for the smooth covector given by the anchor and
$`\sigma^*\eta=\eta\circ\alpha`$ for the pullback of a covector.
On a smooth finite-dimensional Hausdorff base, the
[function equation](GlobalResolutions/MCFunctionEquation.lean)
$`d_\Delta(\sigma^* f)=\sigma^*(Qf)`$ for all $f$ is equivalent to the
[anchor equation](GlobalResolutions/MCAnchor.lean)
$d_\Delta\sigma=\rho\circ\alpha$ everywhere. The rank of $\rho$ may vary.

For parameter manifolds, [chosen charts](GlobalResolutions/MCChartJoint.lean)
give the local extension condition. [Pointwise tests](GlobalResolutions/MCGlobalValues.lean)
and [coordinate one-forms](GlobalResolutions/MCGlobalOneForm.lean)
give [global function pullback](GlobalResolutions/MCGlobalFunctions.lean)
and [global covector pullback](GlobalResolutions/MCGlobalCovectors.lean)
with the same [equivalence](GlobalResolutions/MCGlobalEquation.lean).
On Euclidean test opens the [two scalar algebras](GlobalResolutions/MCOpenScalar.lean)
are isomorphic and their [pullbacks agree](GlobalResolutions/MCOpenPullback.lean).

The [anchored one-form](GlobalResolutions/MCAnchoredForm.lean) takes values
in the tangent bundle. Testing it against $df$ allows the source rank to
vary between components, for both [parameter sets](GlobalResolutions/MCAnchored.lean)
and [parameter manifolds](GlobalResolutions/MCGlobalAnchored.lean).
A [local factorization](GlobalResolutions/MCAnchorLocal.lean) of each
directional value through smooth coefficients and smooth anchored
evaluation suffices. The [velocity](GlobalResolutions/MCVelocitySmooth.lean)
is jointly smooth. The [function test](GlobalResolutions/MCVariableAnchor.lean)
therefore works with locally varying numbers of coordinates.

This test sees only $\rho\circ\alpha$. Each positive CE generator
also has its own differential identity.

## The split CE algebra and its differential

Over a commutative real algebra $A$ in degree zero, a module $E_i$
contributes symbols in cochain degree $i+1$. The
[presentation](GlobalResolutions/CEPresentation.lean) starts from the
free associative $A$-algebra. It imposes linearity in each slot and
the Koszul interchange law for two symbols. The
[quotient property](GlobalResolutions/CEUniversal.lean)
gives maps to any algebra respecting those relations.
[Homogeneous expressions](GlobalResolutions/CEHomogeneous.lean) span,
and dilation by $2^d$ on degree $d$ separates their
[weights](GlobalResolutions/CEWeights.lean). The resulting
[internal grading](GlobalResolutions/CEGrading.lean) has finite support
for each element and allows unbounded generator degrees.

[Graded commutativity](GlobalResolutions/CEGradedComm.lean) forces
odd squares to vanish. An even generator admitting a functional with
value one generates a [polynomial subalgebra](GlobalResolutions/CEEven.lean).
A [square-zero evaluation](GlobalResolutions/CESquareTest.lean)
detects the [generators](GlobalResolutions/CEGenerators.lean) and
their [direct sum](GlobalResolutions/CELinearPart.lean). The
[first two parts](GlobalResolutions/CELowDegrees.lean) are precisely
$A$ and $E_0$.

For any graded-commutative real target, a graded map on $A$ and
[homogeneous values](GlobalResolutions/CEValues.lean) respecting
addition and the coefficient action give a
[unique extension](GlobalResolutions/CEExtension.lean). Restriction
gives the [inverse correspondence](GlobalResolutions/CEUniversalGraded.lean).
The [differential test](GlobalResolutions/CEDerivations.lean) reduces
to coefficients and individual symbols. In particular, the
[derivation on functions](GlobalResolutions/CEFunctionPart.lean)
takes values in $E_0$.

### Constructing the derivation

Prescribe the [coefficient and symbol rules](GlobalResolutions/CERules.lean)
with the Leibniz correction for a variable coefficient.
[Parity](GlobalResolutions/CEParity.lean) gives the signed product rule on
mixed elements. The upper right entry of a product of
[triangular matrices](GlobalResolutions/CEJet.lean) gives exactly
that rule. The [interchange signs](GlobalResolutions/CEJetSign.lean)
and the [centralizer of the coefficients](GlobalResolutions/CECentralizer.lean)
let the [matrix assignment](GlobalResolutions/CEJetLift.lean) descend to
the quotient. Two lifts agree on coefficients and symbols, so induction
on sums and products proves uniqueness. The upper right entry
defines the [unique degree-one derivation](GlobalResolutions/CEDerivationLift.lean)
with these rules. It [squares to zero](GlobalResolutions/CEDifferential.lean)
if and only if it does so on coefficients and symbols.

### Tensor convention

For $E_i=G_i^\vee$, the symbol indexed by $\lambda$ denotes the
[normalized generator](GlobalResolutions/CENormalization.lean)
$\xi_\lambda$. Its value on $sx$ is $t_i\lambda(x)$ with
$t_i=(-1)^{i(i+1)/2}$. The [change of labels](GlobalResolutions/CEConvention.lean)
is involutive and transports a differential by
[conjugation](GlobalResolutions/CEConventionDifferential.lean).
The [binomial sign](GlobalResolutions/CEFormSign.lean) in degree $i+1$
equals $t_i$. Multiplying $t_i\lambda(x)$ by this sign recovers
$\lambda(x)$.

For a fixed coefficient map and degreewise finite projective $G_i$,
[linear evaluation](GlobalResolutions/CEComponents.lean) on the duals
identifies the data with a family of [tensors](GlobalResolutions/CETensorValues.lean)
in $G_i\otimes_A T^{i+1}$. Here $T$ is the target. On a pure tensor
$x\otimes\omega$, the [induced map](GlobalResolutions/CETensorMap.lean)
sends the normalized symbol to $f(t_i\lambda(x))\omega$. The unsigned
symbol gives [ordinary contraction](GlobalResolutions/CETensorPair.lean).
[Changing the target](GlobalResolutions/CEPostcomposition.lean) acts
on the [homogeneous pieces](GlobalResolutions/CEComponentMap.lean)
and hence on the [form factor](GlobalResolutions/CETensorChange.lean).

### Evaluation on MC simplices

Use the actual map on smooth functions and the relative algebra on a
[parameter domain](GlobalResolutions/CEFamily.lean) or in
[parameter charts](GlobalResolutions/CEGlobal.lean). Both constructions
agree on [test opens](GlobalResolutions/CEOpenChange.lean) and commute
with simplex operators and parameter changes on
[sets](GlobalResolutions/CEFamilyChange.lean) and
[manifolds](GlobalResolutions/CEGlobalChange.lean). These pullbacks
preserve differential compatibility. For a fixed coefficient map,
slots $i\lt p$ determine the map on a
[simplex](GlobalResolutions/CETruncation.lean) of dimension $p$.

In the following tests the base is smooth, finite-dimensional and
Hausdorff. The general test assumes that the value prescribed for $Qf$,
evaluated at each point in each simplex direction, is $df(\rho\alpha)$.
Then the dg law is equivalent to the anchor equation together with the
identities on the positive symbols. For a bundle with a fixed
model fiber, identify $G_0$ with its smooth sections. The
[section comparison](GlobalResolutions/CEDualSections.lean) assumes
that $Qf$ agrees on those sections with the anchor derivation. The
[bundle test](GlobalResolutions/CEBundleMaps.lean) also requires the
given evaluations to agree with pullback on every smooth covector.

For tensor data, [directional evaluation](GlobalResolutions/CEDirection.lean)
and evaluation of sections define a [balanced pairing](GlobalResolutions/CESample.lean).
The [first tensor](GlobalResolutions/CEFirstTensor.lean) then gives the
pointwise degree-one datum itself. Suppose that the source differential
satisfies $(Qf)(g)(y)=d_yf(\rho_y(g(y)))$ for all $g\in G_0$.
Then the dg law is equivalent to the anchor equation
and the positive-symbol identities on both
[parameter sets](GlobalResolutions/CEFamilyTensor.lean) and
[manifolds](GlobalResolutions/CEGlobalTensor.lean). The source ranks may
vary. Abstract evaluation of sections requires additivity and
compatibility with scalar multiplication.

## Relative forms in the tensor fibers

Let $A=C^\infty(N)$ and let $G$ be a finite projective $A$-module.
At $y\in N$, [point evaluation](GlobalResolutions/SmoothPoint.lean)
defines the [fiber](GlobalResolutions/SectionFiber.lean)
$G_y=\mathbb R_y\otimes_A G$. A section $g$ has value $1\otimes g$.
The [fiber of the dual](GlobalResolutions/DualFiber.lean) identifies
with $`G_y^*`$. A [global section](GlobalResolutions/FiberSections.lean)
of these fibers is precisely a field whose contractions with the
$A$-dual are smooth functions. Along a smooth map $M\to N$,
[sections](GlobalResolutions/SectionPull.lean) and
[covectors](GlobalResolutions/SectionCovector.lean) use tensors with
$C^\infty(M)$. These sections [glue](GlobalResolutions/SectionGluing.lean)
on arbitrary open covers.

### Evaluation and recovery

For a smooth base family $\sigma$ over parameters and a closed $p$-simplex,
write $B_k$ for the degree-$`k`$ relative scalar forms. Read a
[scalar slice](GlobalResolutions/ScalarSliceValue.lean) on a tuple of
$k$ simplex directions. This gives values on
[parameter domains](GlobalResolutions/ScalarFamilyValue.lean)
and in [parameter charts](GlobalResolutions/ManifoldScalarValue.lean).
They determine each homogeneous class. The
[scalar range criterion](GlobalResolutions/ScalarValueRange.lean)
requires joint local smooth extensions up to every face.
[Fixed direction tests](GlobalResolutions/ScalarFormDirections.lean)
suffice by finite-dimensional alternation.

The [pointwise construction](GlobalResolutions/FiberSample.lean) gives
an [alternating field](GlobalResolutions/FiberForm.lean) by

```math
(g\otimes\omega)_{x,t}(v)=\omega_{x,t}(v)\,(1\otimes g)
\quad\text{in } G_{\sigma(x,t)}.
```

[Duality](GlobalResolutions/TensorReconstruction.lean) and
[scalar separation](GlobalResolutions/FiberReconstruction.lean)
recover a [unique tensor](GlobalResolutions/FiberEquivalence.lean)
when every contraction has a relative scalar representative.
The action of $A$ on $B_k$ comes from the base pullback on
[domains](GlobalResolutions/FamilyFormPart.lean) and
[manifolds](GlobalResolutions/GlobalFormPart.lean).
Thus $G\otimes_A B_k$ corresponds to the jointly smooth fields on
[parameter sets](GlobalResolutions/FamilyFiber.lean) and
[parameter manifolds](GlobalResolutions/GlobalFiber.lean).
[Multiplication by functions](GlobalResolutions/FiberCoefficient.lean)
acts pointwise. In [degree zero](GlobalResolutions/FiberDegrees.lean)
the direction tuple is empty. For $k\gt p$ both sides vanish.

### Local coordinates

[Smoothness](GlobalResolutions/FiberSmooth.lean) can be checked on
[fixed tuples](GlobalResolutions/FiberDirections.lean) for every dual
label. A splitting into a finite free module gives
[columns](GlobalResolutions/FiberCoordinates.lean) fixed by the
[evaluated projection](GlobalResolutions/FiberProjection.lean).
[Finite products](GlobalResolutions/SmoothFormCoordinates.lean)
give a single smooth column on a
[domain](GlobalResolutions/FamilyCoordinates.lean) or in
[charts](GlobalResolutions/FiberChartColumns.lean).
[Every splitting](GlobalResolutions/GlobalCoordinates.lean) detects
the same smooth fields, and a [common chart neighborhood](GlobalResolutions/GlobalLocalFrame.lean)
suffices for all labels of one field. In finite-dimensional parameter
charts a [local frame](GlobalResolutions/FiberFrameExistence.lean) works
over the whole simplex near each parameter. Its
[rectangular matrices](GlobalResolutions/FiberFrames.lean) preserve
smoothness in [both directions](GlobalResolutions/FamilyLocalFrame.lean).
The dimension may vary across components.

[Reindexing](GlobalResolutions/FiberReindex.lean) applies the linear
part of the simplex operator to every direction. It
[preserves smoothness](GlobalResolutions/FiberPullSmooth.lean).
Evaluation and recovery commute with simplex operators and
parameter changes on [sets](GlobalResolutions/FamilyFiberPull.lean)
and [manifolds](GlobalResolutions/GlobalFiberPull.lean). At corners,
parameter changes use local smooth extensions in charts.
The fields [glue on opens](GlobalResolutions/FiberGluing.lean)
and the two descriptions [agree](GlobalResolutions/FiberOpen.lean)
on Euclidean test opens.

### Positive fields and the split dg equation

Take $G_i$ degreewise finite projective. The fields in slot $i$ have
form degree $i+1$. Together they determine exactly the split graded
maps over the base pullback on
[sets](GlobalResolutions/FamilyFields.lean) and
[manifolds](GlobalResolutions/GlobalFields.lean).
The [normalized symbol](GlobalResolutions/FiberNormalization.lean)
gives $(-1)^{i(i+1)/2}$ times contraction. The unsigned label gives
ordinary contraction. Substitution acts on the whole algebra in the
[domain](GlobalResolutions/FamilyFieldsPull.lean) and
[chart](GlobalResolutions/GlobalFieldsPull.lean) descriptions, which
[agree on opens](GlobalResolutions/OpenFields.lean).

Assume $N$ is finite-dimensional, Hausdorff and smooth. Suppose the
given split differential $Q$ acts on functions by the anchor formula.
Then the dg law holds exactly when the
[degree-one field](GlobalResolutions/FamilyFormAnchor.lean)
satisfies the [anchor equation](GlobalResolutions/GlobalFormAnchor.lean)
and the image of each $Q\xi_\lambda$ equals the relative differential
of the image of $\xi_\lambda$. Only $i+1\lt p$ contributes to these
[positive tests](GlobalResolutions/CEFormTest.lean).
An edge requires just the anchor equation. At a vertex the dg law
holds for every split differential. An anchor into smooth vector
fields gives a [canonical fiber map](GlobalResolutions/AnchorSpecialization.lean)
for the tests on [sets](GlobalResolutions/FamilyAnchorSections.lean)
and [manifolds](GlobalResolutions/GlobalAnchorSections.lean).
The full dg condition is detected
[slice by slice](GlobalResolutions/FamilyFormTest.lean) and
[preserved by substitution](GlobalResolutions/GlobalFormTest.lean).
For a fixed smooth base map, compatible solutions glue uniquely over
[parameter covers](GlobalResolutions/FamilyFieldsGluing.lean) and
[manifold opens](GlobalResolutions/GlobalFieldsGluing.lean).

## Full simplices of a split CE algebra

[SplitSimplex](GlobalResolutions/SplitSimplex.lean) pairs a jointly smooth base
map on the product with the closed ordered simplex and a graded algebra map
that restricts to the pullback of functions along this base and commutes with
the given differential $Q$ and the relative differential $d_\Delta$.
The condition on functions can be checked by evaluation.
All [smooth parameter changes and weak vertex maps](GlobalResolutions/SplitSimplexChange.lean)
act contravariantly, and their actions commute.
In [dimension zero](GlobalResolutions/SplitVertex.lean) the base determines
a unique simplex for every $Q$.

For a parameter set $P$, let $W_i$ be ambient open sets with
$P\subseteq\bigcup_i W_i$.
On the pieces $P\cap W_i$, compatible
[local base maps](GlobalResolutions/MCJointGluing.lean) glue by joint
local extension. The
[graded maps](GlobalResolutions/ScalarFamilyMapGluing.lean) glue one
scalar form at a time. The resulting
[full simplex](GlobalResolutions/SplitSimplexGluing.lean) has the correct
action on functions since the evaluation identity holds on each patch.
The [glued map after substitution](GlobalResolutions/SplitSimplexDescent.lean)
is characterized by the corresponding restrictions, including those to
inverse images under a change of parameter.

The [small test category](GlobalResolutions/TestOpen.lean) uses opens in
$\mathbb R^d$ for every natural $d$, with all smooth maps. Arrows agree
when their representatives agree on the source. A
[covering sieve](GlobalResolutions/TestSite.lean) contains a neighborhood
inclusion at each point. A [sheaf criterion](GlobalResolutions/TestSiteGluing.lean)
reduces descent for such sieves to open covers. For every family of
positive labels, [the presheaf in each degree](GlobalResolutions/SplitSimplexSheaf.lean)
satisfies the criterion, also on empty opens. These sheaves form a
[Mathlib simplicial object](GlobalResolutions/SplitSimplicialSheaf.lean).

For the duals of finite projective modules $G_i$ in each slot, a
[second description](GlobalResolutions/FieldSimplex.lean) uses the varying
base map and a smooth alternating field in each positive slot.
The [differential equations](GlobalResolutions/FamilyEquations.lean)
test functions for $p>0$ and symbols in degrees $i+1\lt p$.
On a finite-dimensional Hausdorff smooth base, let $\rho$ be a section
anchor satisfying $(\mathrm{functionPart}(Q,f)g)(y)=d_y f((\rho g)(y))$
for all smooth functions $f$, all $g\in G_0$ and all points $y$.
Then the [dg condition](GlobalResolutions/FamilyEquations.lean#L59) reduces
to the anchor equation and the symbol tests above.
The [pointwise comparison](GlobalResolutions/FieldSimplexValues.lean)
includes the suspension sign. The fields
[transform by pullback](GlobalResolutions/FieldSimplexChange.lean) in every
simplex direction and [glue](GlobalResolutions/FieldSimplexGluing.lean)
by agreement of the bases and of all real contractions.
[Transport of the section types](GlobalResolutions/TestSiteTransport.lean)
gives an [isomorphism of simplicial sheaves](GlobalResolutions/FieldSimplicialSheaf.lean)
with precisely these pullbacks.

This proves Lemma 4.1 for a given split source and differential.
For the Chevalley–Eilenberg differential of an L∞-algebroid this simplicial sheaf
is isomorphic to [full smooth integration](#full-smooth-integration-as-a-functor).

## Normalized CE pairing and convolution

Let $A$ be a commutative real algebra concentrated in degree zero.
For a family of $A$-modules $G_i$ in homological degrees $i\geq0$,
write $C$ for the split algebra on suspended inputs $X_x$ and $B$
for the split algebra on their dual labels $\xi_\lambda$. Both letters
in slot $i$ have weight $i+1$. When every $G_i$ is finite projective,
the pairing identifies $B$ with the underlying graded algebra of
geometric cochains of finite weight support in Section 2.

### The input quotient

A [word](GlobalResolutions/CESuspendedWords.lean) is an ordered list of
letters with their slots. Its value is their product and its weight is
the sum of their suspended degrees. These weights
[bound the length](GlobalResolutions/CEWordBounds.lean). The empty word
represents $1$. Linear maps out of $C$ to any $A$-module are precisely
the [functions on words](GlobalResolutions/CEInputForms.lean) that are
linear in each position and satisfy signed interchange there.
[Appending a letter](GlobalResolutions/CEInputAction.lean) acts on all such
functions. Evaluation at the empty word gives the inverse in the
[universal property](GlobalResolutions/CEWordQuotient.lean).
[Word induction](GlobalResolutions/CEWordInduction.lean) proves uniqueness.
The same result holds for [arbitrary, possibly mixed inputs](GlobalResolutions/CEMixedInputs.lean)
in the direct sum of the suspended modules. For a tuple of homogeneous
letters, [each inversion](GlobalResolutions/CEPermutation.lean) contributes
the product of the two degrees to the exponent of the
[permutation sign](GlobalResolutions/CEWordPermutation.lean).

Write $C_{\mathbb R}$ for the input algebra over the reals, with
the real action on each $G_i$ induced by its $A$-module structure.
The [input map](GlobalResolutions/CERealInput.lean) $C_{\mathbb R}\to C$
is onto in every positive weight. At the empty word a real cochain may
take any value $a$ in $A$, extending to $b\mapsto ba$. The map
$A\otimes_{\mathbb R} C_{\mathbb R}\to C$ is onto in all weights, with
[kernel generated by the slot relations](GlobalResolutions/CEInputQuotient.lean)
moving any scalar out of an input. The
$A$-linear [projections](GlobalResolutions/CEPieceProjection.lean)
identify cochains on each weight with
[forms supported at that weight](GlobalResolutions/CEWeightForms.lean).

### Perfectness in each weight

A [pair of values](GlobalResolutions/CEContractionAction.lean) records an
element and its derivative. This constructs
[contraction by a functional](GlobalResolutions/CEContraction.lean)
in slot $i$, a [graded derivation](GlobalResolutions/CEContractionLaws.lean)
lowering weight by $i+1$. The [input action](GlobalResolutions/CEInputContraction.lean)
on $B$ uses the normalized evaluation
$D_x\xi_\lambda=(-1)^{i(i+1)/2}\lambda(x)$ in matching slots. The
[pairing](GlobalResolutions/CEPairing.lean) $P(f,c)$ is the constant
term after acting by $c$ on $f$. It vanishes across
[different weights](GlobalResolutions/CEPairingWeight.lean). A symbol
pairs only in [arity one](GlobalResolutions/CEPairingArity.lean).
In the two [adjunction rules](GlobalResolutions/CEPairingAdjoint.lean)
$P(f,cX_x)=P(D_x f,c)$ and $P(f\xi_\lambda,c)=P(f,D_\lambda c)$,
the contraction on inputs has $D_\lambda X_x=(-1)^{i(i+1)/2}\lambda(x)$
in matching slots. Both contractions vanish on letters in other slots.

Now suppose each $G_i$ is finite projective. Choose
[finite dual systems](GlobalResolutions/CEDualFamilies.lean) separately
in each slot. The [Euler identity](GlobalResolutions/CEWeightedEuler.lean)
uses ordinary contractions, with the normalization absorbed by the
partners in the pairing. For $n>0$, divide by $n$ to
[reconstruct](GlobalResolutions/CEExpansion.lean) weight $n$ from lower
weights. The [two reconstructions](GlobalResolutions/CEReconstruction.lean)
exhibit each piece as a [retract of a finite free module](GlobalResolutions/CEExpansionCriterion.lean)
and prove duality in both directions. Thus the pairing [identifies](GlobalResolutions/CEPerfectPairing.lean)
$B_n$ with $`\mathrm{Hom}_A(C_n,A)`$ and both pieces are finite
projective. The ranks may vary with $i$, and the family may be unbounded.

[Length projections](GlobalResolutions/CEArityProjection.lean)
split weight $n$ into the weight-$`n`$ parts of the
[graded symmetric powers](GlobalResolutions/CESymmetricPowers.lean)
of arities $0$ through $n$. Each part is finite projective by retraction. Corresponding projections are adjoint, so the
[restricted pairing](GlobalResolutions/CEArityPair.lean) is perfect on
each arity summand of a fixed weight, including the empty word.

### Multiplication

[Positions](GlobalResolutions/CEWordIndex.lean) distinguish even equal
input letters. Each [Boolean assignment](GlobalResolutions/CEWordCuts.lean)
chooses an [ordered pair of subwords](GlobalResolutions/CEWordProducts.lean)
$L,R$. Let $I$ sum $d_i d_j$ over positions $i\lt j$ with $i$ sent right
and $j$ left, where $d_i$ is the suspended degree at position $i$.
Write $|L|,|R|$ for the sums of suspended degrees in the two subwords.
For homogeneous $f,g$ with $g$ of weight $q$, the
[unshuffle argument](GlobalResolutions/CEUnshuffle.lean)
gives the [product formula](GlobalResolutions/CEPairingUnshuffle.lean)

$$
P(fg,w)=\sum_{L,R}(-1)^{I+q|L|}P(f,L)P(g,R).
$$

The [real input formula](GlobalResolutions/CERealConvolution.lean)
keeps the two signs separate. Every assignment contributes a summand.
For an [even letter](GlobalResolutions/CEEvenPairing.lean) repeated $r$ times
the multiplicity in its pairing with the corresponding power is $r!$.

For [mixed cochains](GlobalResolutions/CEMixedUnshuffle.lean), use $|R|$
for $q$. The [restricted dual](GlobalResolutions/CEFiniteDual.lean) consists
of $A$-linear maps $C\to A$ supported in finitely many weights. It has the
[unique convolution product](GlobalResolutions/CEConvolution.lean)
with this formula and augmentation as unit. The algebra isomorphism
[preserves and reflects weight](GlobalResolutions/CEGradedDual.lean).
Among real-linear maps $C_{\mathbb R}\to A$,
[finite weight support](GlobalResolutions/CERealPairing.lean) and slotwise $A$-linearity
characterize the image of $B$. In
[one prescribed weight](GlobalResolutions/CEGeometricCochains.lean),
slotwise $A$-linearity suffices. The [tensor evaluation](GlobalResolutions/CETensorEvaluation.lean)
recovers the earlier split map on every element of $B$ under this identification.

## The real unshuffle coalgebra

Take any family $G_i$ of real vector spaces, indexed by $i\ge0$.
Write $C$ here for the real input algebra $C_{\mathbb R}$ above.
A letter in $G_i$ has suspended weight $i+1$. All tensor products
in this construction are over $\mathbb R$.

### Coproduct

Let $K_d$ act by the [weight sign](GlobalResolutions/CEWeightSign.lean)
$(-1)^{dp}$ in weight $p$. A [first letter](GlobalResolutions/CECutAction.lean)
$X$ of weight $d$ acts on $C\otimes C$ by

$$
L_X(u\otimes v)=Xu\otimes v+K_d(u)\otimes Xv.
$$

The operators satisfy the signed relations. Thus they give an
[action of the quotient](GlobalResolutions/CESignedAction.lean).
Acting on $1\otimes1$ defines the
[coproduct](GlobalResolutions/CECoproduct.lean) $\Delta$.
The operator that [appends a letter](GlobalResolutions/CECutAppend.lean)
commutes with every $L_X$. Each assignment of positions to two ordered
subwords $L,R$ contributes $(-1)^I L\otimes R$ to the
[cut formula](GlobalResolutions/CECoproductWords.lean).
Here $I$ sums the products of the suspended weights over all pairs of a
right letter and a later left letter. Distinct assignments can give the same tensor.

The [total weights](GlobalResolutions/CETensorWeight.lean) split the
tensor square as an internal direct sum. Simultaneous dilation acts
on the total weight-$`d`$ space by the scalar $2^d$, including when
that space is zero.
The [coproduct preserves weight](GlobalResolutions/CECoproductGrading.lean),
so $\Delta K_d=(K_d\otimes K_d)\Delta$.
This [identity](GlobalResolutions/CECoproductSigns.lean) gives a common
[action on three factors](GlobalResolutions/CETripleAction.lean)
for the two iterates. Induction by first letters proves
[coassociativity](GlobalResolutions/CECoassociative.lean).
The [constant term](GlobalResolutions/CECounit.lean) is a counit.
Scalar inclusion is the coaugmentation of the
[resulting coalgebra](GlobalResolutions/CESuspendedCoalgebra.lean).
The [graded flip](GlobalResolutions/CEGradedSwap.lean) multiplies
the ordinary flip on bidegree $(p,q)$ by $(-1)^{pq}$.
It [fixes the coproduct](GlobalResolutions/CEGradedCocomm.lean).

### Cogenerators

In the [iterated coproduct](GlobalResolutions/CEConilpotent.lean)
with $n+1$ outputs, project away the empty word in every factor.
The result vanishes in weights $d\lt n+1$. Every input therefore
has a finite bound beyond which these projected iterates vanish.

[Multiplying the two outputs](GlobalResolutions/CEFoldCoproduct.lean)
acts by $2^k$ on words of length $k$.
Conversely, $m\Delta z=2^k z$ [characterizes](GlobalResolutions/CEFoldArity.lean)
the arity-$`k`$ summand. The
[cogenerator projection](GlobalResolutions/CECogenerators.lean)
takes values in $\bigoplus_i G_i$ and splits the inclusion.
The [primitive elements](GlobalResolutions/CEPrimitives.lean) are
precisely the elements of the included direct sum. A primitive $z$
satisfies $m\Delta z=2z$, and each letter is primitive.

### Tensor evaluation

For cochains $f,g$ with values in a real algebra, the
[signed evaluation](GlobalResolutions/CESignedEvaluation.lean) on
$u\otimes v$ in bidegree $(p,q)$ is $(-1)^{pq} f(u)g(v)$.
If $g$ is supported in weight $r$, one can use $(-1)^{pr}$.
For the normalized pairing over a commutative real algebra with
compatible scalar actions,
[evaluation after the coproduct](GlobalResolutions/CERealProduct.lean)
gives the product on all real inputs. This product identity holds
for arbitrary modules. The identification with all geometric
cochains of finite weight support above uses degreewise finite
projectivity.

## Coderivations of the real suspension

Let $V=\bigoplus_i G_i$ with $G_i$ in weight $i+1$. Write $j:V\to C$
for the inclusion and $\pi:C\to V$ for the cogenerator projection.
A linear map $D:C\to C$ of integer degree $a$ sends weight $d$ to
weight $d+a$. Its [coderivation law](GlobalResolutions/CECoderivation.lean) is

$$
\Delta D=(D\otimes 1+K_a\otimes D)\Delta .
$$

Here $1$ denotes the identity map. The [degree condition](GlobalResolutions/CECoderivationWeight.lean)
can be checked on words. The [slot test](GlobalResolutions/CECogeneratorWeight.lean)
for $jv$ in weight $d$ says that $v_i=0$ whenever $i+1\ne d$.

### Extension and uniqueness

For a real linear $F:C\to V$ with $jF$ of degree $a$, set

$$
D_F=m(jF\otimes 1)\Delta .
$$

Each [cut of a word](GlobalResolutions/CECoderivationWords.lean) contributes
its crossing sign times $jF(L)R$. The [right counit](GlobalResolutions/CECoderivationProjection.lean)
gives $\pi D_F=F$. The graded swap exchanges the two terms in the
[coderivation law on a cocommutative coproduct](GlobalResolutions/CECoderivationSwap.lean).
Applying this to multiplication by one letter, then using linearity and
[coassociativity](GlobalResolutions/CECoderivationCoproduct.lean),
proves the [law for the lift](GlobalResolutions/CECoderivationExtension.lean).
In particular $D_F(1)=jF(1)$.

[Uniqueness](GlobalResolutions/CECoderivationUnique.lean) follows by induction
on weight. For two maps satisfying the same signed law and agreeing
in lower weights, the counit identities make their difference at the
current weight primitive. Its projection determines it.
Thus when $F(1)=0$, $D_F$ is the [unique coderivation](GlobalResolutions/CECoderivationCharacterization.lean)
of degree $a$ killing the empty word with projection $F$.
Equivalently, the [word components](GlobalResolutions/CECoderivationComponents.lean)
are real multilinear, satisfy adjacent suspended symmetry, vanish on
the empty word and have only the output slot $i+1=d+a$ on inputs of
total weight $d$.

### The odd square

Let $D$ be a coderivation of odd degree $a$. Then $K_a D=-D K_a$.
The mixed terms in the
[tensor square](GlobalResolutions/CECoderivationSquare.lean) cancel, so
$D^2$ is a coderivation of degree $2a$.
Its [projection for the lift](GlobalResolutions/CEComponentSquare.lean)
on a word $w$ is

$$
\pi D_F^2(w)=\sum_{(L,R)}(-1)^I F(jF(L)R).
$$

The [square vanishes](GlobalResolutions/CECoderivationCriterion.lean)
exactly when these sums vanish for all words. In
degree $-1$ the empty word maps to zero
[by degree alone](GlobalResolutions/CEMinusOneCoderivation.lean). The sum then runs over nonempty
left subwords, including the whole word.

## Décalage and Jacobi

A [bracket family](GlobalResolutions/CEBracketInputs.lean) assigns a real
multilinear operation $l_n$ on the full direct sum to each positive arity.
The operations are graded antisymmetric, with the sign $`-(-1)^{d_ad_{a+1}}`$
for an interchange of adjacent inputs. The operation $l_n$ has degree $n-2$,
so on inputs of degrees $d_1,\ldots,d_n$ the output has degree
$\sum_a d_a+n-2$. No Jacobi identity is assumed.
The [arity comparison](GlobalResolutions/CEBracketArity.lean) identifies these
list operations with multilinear maps on finite tuples. It suffices to test
[antisymmetry and degree](GlobalResolutions/CEBracketSlots.lean) on homogeneous
tuples.

For the [exponent](GlobalResolutions/CEDecalage.lean)
$A_n(d)=\sum_a(n-a)d_a$, set

```math
b_n(sx_1\cdots sx_n)=(-1)^{A_n(d)}s\,l_n(x_1,\ldots,x_n).
```

On [mixed inputs](GlobalResolutions/CEDecalageInputs.lean) the sign acts
linearly in each slot. The resulting [involution](GlobalResolutions/CEDecalageValues.lean)
interchanges [graded antisymmetry and suspended symmetry](GlobalResolutions/CEDecalageSymmetry.lean).
The [suspended component](GlobalResolutions/CESuspendedComponent.lean)
extends uniquely to the signed quotient. Its
[coderivation](GlobalResolutions/CEBracketCoderivation.lean) has degree $-1$.
[Desuspension](GlobalResolutions/CEBracketRecovery.lean) recovers the
original operations. This gives a bijection with all coderivations of that degree.

The [permutation identity](GlobalResolutions/CEDecalagePerm.lean) gives
the ordinary permutation signature times the [Koszul sign in the original
degrees](GlobalResolutions/CEBracketPermutation.lean). Each positional cut
gives a unique [unshuffle permutation](GlobalResolutions/CEUnshufflePerm.lean).
Its [weighted inversions](GlobalResolutions/CEUnshuffleCross.lean) give the
crossing exponent. Grouping the [positive cuts](GlobalResolutions/CEUnshuffleSum.lean)
by inner arity $i$ yields the two sums in the
[Jacobiator](GlobalResolutions/CEJacobiator.lean).
For outer arity $j$, the [two suspension signs](GlobalResolutions/CEBracketInsertion.lean)
leave the factor $(-1)^{i(j-1)}$ after extracting the common sign.
Summing the [termwise identity](GlobalResolutions/CEJacobiCut.lean) gives the
[projected square](GlobalResolutions/CEJacobiSquare.lean)

```math
\pi b^2(sx_1\cdots sx_n)=(-1)^{A_n(d)}s\,J_n(x_1,\ldots,x_n).
```

With the [convention](GlobalResolutions/CEBracketDifferential.lean) $l_1=-\partial$, the
[arity-one expression](GlobalResolutions/CEJacobiUnary.lean) is $\partial^2$.
Thus $b^2=0$ [exactly when](GlobalResolutions/CEDecalageJacobi.lean)
$\partial^2=0$ and $J_n=0$ for every $n\ge2$.

## The anchor on real cochains

Let $`C=\mathrm{Sym}_{\mathbb R}(G[1])`$ and let $A$ be a commutative
real algebra. A [cochain](GlobalResolutions/CECochainDegree.lean) of degree $p$
vanishes on each weight other than $p$. For real cochains with values in
vector spaces, [convolution](GlobalResolutions/CESignedCup.lean) uses
a bilinear operation $\mu$ on the coefficients. A right factor of degree
$q$ contributes [the sign](GlobalResolutions/CESignedCupDegree.lean)
$(-1)^{q|c_{(1)}|}$. Graded cocommutativity absorbs this sign by
exchanging the outputs of the signed unshuffle coproduct. Thus

$$
(f\star_\mu g)(c)=\sum_{(c)}\mu\big(f(c_{(2)}),g(c_{(1)})\big).
$$

The [bilinear map](GlobalResolutions/CESignedCupBilinear.lean) and its
[iterations](GlobalResolutions/CESignedCupIteration.lean) are defined on
arbitrary real cochains. Composition gives the product of endomorphism
values and evaluation gives their [action](GlobalResolutions/CECochainAction.lean).

The [anchor cochain](GlobalResolutions/CEAnchorCochain.lean) $\vartheta$
projects to the letters, takes slot zero and applies
$`\rho:G_0\to\mathrm{Der}_{\mathbb R}(A,A)`$. Each value acts by
a derivation. The [action on products](GlobalResolutions/CECochainLeibniz.lean)
uses the graded swap on the last two factors of the iterated coproduct.
Write $W(c)=(-1)^{|c|}c$ for homogeneous inputs. The
[precomposition term](GlobalResolutions/CECochainPrecomposition.lean)
$d_0 f=f b W$ is $(-1)^{p+1}f b$ for a cochain of degree $p$.
The [coderivation law](GlobalResolutions/CESignedCupDifferential.lean)
gives the same product rule for $d_0$. Thus the
[operator](GlobalResolutions/CECochainOperator.lean)
$Q f=d_0 f+\vartheta\star f$ is a
[derivation of degree one](GlobalResolutions/CECochainProduct.lean).

Before imposing any Jacobi or anchor identity the
[square](GlobalResolutions/CECochainSquare.lean) on all real cochains is

$$
Q^2 f=-f b^2+K\star f,\qquad
K=d_0\vartheta+\vartheta\star\vartheta.
$$

A [coefficient](GlobalResolutions/CEFunctionCochain.lean) $a$ represents
the cochain $c\mapsto\epsilon(c)a$. The
[counit](GlobalResolutions/CECoderivationCounit.lean) kills $b$, so on this
[cochain](GlobalResolutions/CECochainFunctionTest.lean) $(Q^2a)(c)=K(c)a$.
The [normalized pairing](GlobalResolutions/CEAnchorFunctions.lean)
sends each coefficient to exactly this degree-zero cochain.

The curvature has [weight two](GlobalResolutions/CECochainWeightTwo.lean).
On two letters from slot zero the [composition term](GlobalResolutions/CEAnchorComposition.lean)
is the negative commutator. The
[one- and two-letter values](GlobalResolutions/CEAnchorCurvature.lean)
are therefore $-\rho\partial$ and
$\rho l_2(x,y)-[\rho(x),\rho(y)]$, respectively.
For the [anchor extended by zero](GlobalResolutions/CEAnchorBracket.lean),
the binary identity on slot zero suffices on the full direct sum.
The anchor automatically kills all higher brackets.
These two anchor identities are
[equivalent](GlobalResolutions/CEAnchorCriterion.lean) to $Q^2a=0$
for all functions. Together with the unary square and Jacobi identities,
they give $Q^2=0$ for the [operator](GlobalResolutions/CEAnchorOperator.lean).

For the brackets and the anchor of an L∞-algebroid with finitely generated projective homogeneous
parts, [CochainBrackets](GlobalResolutions/CochainBrackets.lean) shows that $Q$ maps the slotwise
$A$-linear cochains of finite weight to cochains of this kind. Together with the product of cochains
they are the Chevalley–Eilenberg algebra ([CochainSplit](GlobalResolutions/CochainSplit.lean)).
Conversely, operations $l_n$ and an anchor that satisfy the laws of Section 2 come from exactly one
L∞-algebroid on the sum of the modules
([HomologicalAlgebroids](GlobalResolutions/HomologicalAlgebroids.lean)). This needs no finiteness or
projectivity.

## Geometric inputs

Applying these results to the full manuscript still requires the smooth algebroid and cobar
constructions, the localization as an ∞-category and descent, the internal Kan replacement of
simplicial sheaves, the superconnection transport argument, the construction of the full MC pullback
on jointly smooth relative forms, the identification of its operators and maps with the projected
model, changes of free presentation, smooth gluing of the endpoint maps and the integration functors
of Theorem 9.7 on total parameter simplices. The theorems on homotopy inverses, the localization,
the polynomial dictionary, geometric resolutions, cohesive modules and full smooth integration are
about modules over A and derivations of A. On a finite-dimensional Hausdorff manifold without
boundary the derivations of the smooth functions are the vector fields
([vectorFieldEquiv](GlobalResolutions/VectorFieldDerivations.lean)). If the manifold is also
σ-compact, the sections of a vector bundle of constant finite rank are a finitely generated
projective module ([module_finite_sections,
module_projective_sections](GlobalResolutions/BundleSections.lean)). It is not proved here that
every finitely generated projective module over the smooth functions is a module of sections.

The quadratic-orbit bundles and the comparison over varying bases in the December 2026
paper are not treated in this library. The [resolution project](../resolution/README.md)
proves that the exterior powers of a vector bundle resolve the quadratic-orbit foliation of a
family of symmetric forms of corank at most one on the fibres. If the base is a finite-dimensional
σ-compact Hausdorff manifold, this resolution is a dg Lie algebroid and a universal L∞-algebroid
of the foliation.

## Errata and deviations

The [version 0.4.0 scope record](docs/ERRATA-AND-DEVIATIONS.md) lists the choices of model and proof
in that version. Two items that it calls open are proved in the present version. They are the
vanishing of the integral on [degenerate simplices](#normalization-of-the-integral) and the
[finite word identity](#the-graded-equation-with-insertions) on faces of dimension at least two. The
record contains eight grouped deviations for the December paper and two for each September draft,
with zero reported errata for the covered passages of each source. In version 0.4.0
the comparison of resolutions uses a strict presentation; the theorem on geometric resolutions,
which was added later, does not. The theorems on homotopy inverses, the localization, the polynomial
dictionary, resolutions by vector bundles, cohesive modules, representations on vector bundles, the
Hom-sheafified category, the integration functor, its homotopy invariance, higher prisms, the
comparison with the L∞-algebroids of Section 2, the signed transport, the categories of fibrant
objects and the local fibrations of simplicial sheaves were added later too. The edge proof sums
ordered integrals directly and derives composition on subintervals from the ODE.

Cite the paper and the commit of the formalization used. The morphism unit, simplex pullback,
integral normalization, marked time calculations, word equation for functions, path regularization,
ordered Stokes formula, differentiation of the kernel word, the ordered wedge expansion, the
collision formula, both height and time face calculations, the scalar equation, the graded equations
in a common frame, the closed zero-form identities, the simultaneous change of frame, the curvature
comparison, the local frames for finite projective modules, the calculation on a moving image, the
maps on graded tensor fibers, the relative differential, the right-linear morphisms on projected
columns, the balanced extension of dg modules, the scalar algebras of slices and families, the
geometric anchor equation, the split CE presentation, the tensor realization of smooth fields, the
simplicial sheaf of split dg maps, the normalized CE pairing, the real unshuffle coalgebra, its
coderivations, the décalage lemma, the anchor action on real cochains, the coherent uniqueness of
geometric resolutions, the resolutions of singular foliations by vector bundles, the invariance of
cohesive modules, the representations up to homotopy on vector bundles and their Hom-sheafified
category, full smooth integration as a simplicial functor and its homotopy invariance, the
simplicial categories of simplicial presheaves and of simplicial sheaves, the integrations of the
tangent and of the zero algebroid, the higher prism identities, the higher naturality, the comparison
with the L∞-algebroids of Section 2, the signed transport, the categories of fibrant objects, the
germ points and the local fibrations of simplicial sheaves extend version 0.4.0.

The code and this guide are released under the [Apache License 2.0](../LICENSE). The
pinned third-party dependencies have their own licenses.
