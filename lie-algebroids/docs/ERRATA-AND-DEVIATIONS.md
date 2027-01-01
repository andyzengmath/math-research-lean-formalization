# Errata and deviations

This record compares GlobalResolutions 0.4.0 with Qingyun Zeng’s December
2026 paper (revision 16, with the same numbering in revision 17) and the
two dated working drafts below. Locations use each manuscript’s numbering.
We count a gap as an erratum only for a false assertion. A change of
model, a narrower result or a different proof counts as a deviation.
We group related changes at one location and omit editorial slips.
We report zero errata in the passages covered here. The resolution
comparison, the framed edge isomorphism and the affine results use only
`propext`, `Classical.choice` and `Quot.sound` as axioms.

The current library proves more than version 0.4.0, so some entries below no
longer describe the code. It proves the vanishing of the kernel on
degenerate pullbacks ([series_pull_zero](../GlobalResolutions/BarDegenerateSeries.lean)),
the finite word identity in every simplex dimension
([inserted_word](../GlobalResolutions/InsertedWords.lean)), and the flat
correction with a constructed primitive
([MCSimplex.flat_solution](../GlobalResolutions/AffineMC.lean)). For a given
split source with a differential it constructs the simplicial sheaf of
Lemma 4.1 ([simplicialSheaf](../GlobalResolutions/SplitSimplicialSheaf.lean)).
The [proof guide](../README.md) describes the current state.

| Source | Errata | Deviations |
| --- | ---: | ---: |
| Global resolutions, December 2026 | 0 | 8 |
| Homotopy theory, September 9, 2026 | 0 | 2 |
| Affine integration, September 10, 2026 | 0 | 2 |
| Total | 0 | 12 |

Declaration names below start inside `GlobalResolutions`.

## Global L∞-Algebroid Resolutions: Homotopy Invariance and Smooth Coefficient Integration

### Errata

None reported.

### Deviations

1. **Lemma 2.3.** [Smooth.body_anchor](../GlobalResolutions/BodyAnchor.lean)
   takes the derivation into degree-one coefficients in a chart. A segment
   integral and a cutoff give its coordinate formula. For arbitrary generator
   sets [Smooth.freeSectionAnchor_eq_fderiv](../GlobalResolutions/FiniteAnchor.lean)
   uses finite supports. Passing from bundles to these local CE data and
   checking frame changes remain geometric steps.
2. **Lemma 3.1 and Theorem 5.2.** The linear lifting test uses complexes
   in an abelian category. [Poly.resolutions_of_cells](../GlobalResolutions/CellComparison.lean)
   uses a strict presentation with faithful pullback-preserving sections.
   It constructs matching objects and proves contractibility given the cells,
   anchors, augmented resolutions, cofibrant representatives and mapping-space
   identifications in the [comparison](../README.md#matching-over-a-common-anchor).
   Later versions prove [Theorem
   5.2](../GlobalResolutions/GeometricResolutions.lean) for geometric
   resolutions over a commutative algebra. They also prove Proposition 3.3 and
   Theorem 3.9 in the [HolFol
   package](../../hol-fol/HolFol/StrictLocalization.lean), with the
   ordinary localization in place of the localization as an ∞-category.
   [Lemma 3.10](../GlobalResolutions/SignedTransport.lean) and the comparison
   of the [L∞-algebroids of Section
   2](../GlobalResolutions/HomologicalAlgebroids.lean) and of the
   [∞-morphisms of Section
   3.1](../GlobalResolutions/HomologicalMorphisms.lean) with those of HolFol
   are proved for modules in nonnegative degrees over a commutative real
   algebra without a differential.
3. **Sections 4 and 5.** [Integration.enriched](../GlobalResolutions/EnrichedAction.lean)
   works at one test object with a functor on real simplices.
   Later versions construct full smooth integration as a
   [functor](../GlobalResolutions/CochainIntegration.lean) from the
   L∞-algebroids over the smooth functions to simplicial sheaves. They
   prove [Theorem 5.3](../GlobalResolutions/SimplicialIntegration.lean) and
   the homotopy invariance of Int in
   [Theorem 4.5](../GlobalResolutions/IntegrationInvariance.lean) for
   L∞-algebroids with modules over the smooth functions. For Lemma 4.4 and
   Theorem 4.5 single homotopies with polynomial coefficients are sufficient,
   because the mapping spaces are Kan complexes. Of Section 4.2 they prove
   the statements on germ points, [matching
   objects](../GlobalResolutions/MatchingObjects.lean) and [local
   fibrations](../GlobalResolutions/LocalFibrations.lean). The axioms of a
   category of fibrant objects in Theorem 4.2 are proved for [Kan
   complexes](../GlobalResolutions/KanComplexes.lean) and for the categories
   that are detected by functors to Kan complexes. The parts of Proposition
   4.7 and Theorem 4.8 that hold for an arbitrary category of fibrant objects
   are in the file on [fibrant
   slices](../GlobalResolutions/FibrantSlices.lean). That the locally Kan
   simplicial sheaves satisfy these axioms, the internal Kan replacement,
   descent and the localization of these categories as an ∞-category still
   require proofs.
4. **Theorem 6.1.** [Time transport](../GlobalResolutions/LinearTransport.lean)
   uses a fixed Banach algebra. The [cylinder](../GlobalResolutions/Cylinder.lean)
   uses continuous linear differentials. Applying these arguments to
   superconnections requires the anchor derivatives on sections. Later
   versions prove Theorem 6.4 for modules over a commutative real algebra
   with [polynomial homotopies](../GlobalResolutions/CohesiveInvariance.lean)
   and without parallel transport.
5. **Sections 7 and 8.** [Normalized cochains](../GlobalResolutions/Normalized.lean)
   use a fixed graded ring with parity and a lower degree bound.
   [Framed plots](../GlobalResolutions/Plots.lean) test endpoint regularity.
   The comparison uses an enriched action respecting the plots and fixing
   constant vertices. The bundles at the two endpoints vary in the paper.
   Later versions treat [graded vector
   bundles](../GlobalResolutions/BundleCochains.lean), [simplicial
   presheaves](../GlobalResolutions/SheafRepresentations.lean) and the
   [Hom-sheafified
   category](../GlobalResolutions/SheafifiedRepresentations.lean) of Section
   7.3. Homotopy invariance is proved there for given homotopies relative to
   the constant simplices. For the Hom-sheafified category they also have to
   preserve the base maps. [Corollaries 8.4 and
   8.5](../GlobalResolutions/IntegrationInvariance.lean) construct these
   homotopies for weak equivalences of L∞-algebroids. The rank of a bundle in
   each degree is constant.
   The paper also admits ranks that depend on the component of the manifold.
6. **Section 7.2 and Lemma 9.5.** The [framed equations](../GlobalResolutions/BarFramedEquations.lean)
   use a common graded frame and joint smooth extensions. Lean extends the
   uncorrected series by zero on noninjective simplices of the standard
   simplex. Each object adds its projector on every edge. Vanishing of the
   actual kernel on degenerate pullbacks remains open. The [finite word
   identity](../GlobalResolutions/BarEdgeWords.lean) follows on edges by
   slicing and integration. Higher faces still require it. To identify
   inverse transport, the proof sums [ordered integrals](../GlobalResolutions/OrderedTransport.lean)
   against forward transport and bounds the remainder. For flat inputs
   [Kernel.Bar.FramedAt.edge_isomorphism](../GlobalResolutions/BarEdgeComplex.lean)
   gives a chain isomorphism from the last vertex to the first.
7. **Lemma 9.8 and Theorem 9.9.** In version 0.4.0
   [the coherence proof](../GlobalResolutions/HigherCoherence.lean) works on
   lists of suspended homogeneous letters and takes the higher prism
   identities as hypotheses. Later versions [prove](../GlobalResolutions/HigherPrism.lean)
   these identities for cochains on a product of two simplicial sets with
   values in a fixed graded ring. The paper uses smooth cochains with values
   in bundles. [HigherNaturality](../GlobalResolutions/HigherNaturality.lean)
   proves the identities of Theorem 9.9 for an arbitrary functor with values
   in one common ring. Its Maurer–Cartan equation, strict unitality and
   normalization, the invertibility of the vertical transport and the
   coderivation identity of the source are hypotheses. The functors of
   Theorem 9.7 and the statement on a pointed $H$ still require proofs.
8. **Lemma 10.1 and Corollary 10.2.** These results were added later. The
   [resolutions by vector bundles](../GlobalResolutions/BundleResolutions.lean)
   have bundles of constant rank. The paper also admits ranks that depend on
   the component of the manifold. For constant ranks the hypothesis that the
   manifold is compact or that the bundles are pulled back from a compact
   manifold is not needed. Of Corollary 10.2 the statements on the
   integration diagram and on coefficient integration still require proofs.

## Homotopy Theory of L∞-Algebroids and Higher Smooth Groupoids

### Errata

None reported.

### Deviations

1. **Lemma 3.1.** [Smooth.body_anchor](../GlobalResolutions/BodyAnchor.lean)
   uses the same local derivation and coordinate argument as in Lemma 2.3
   of the December paper.
2. **Proposition 9.1, Lemma 9.3 and Proposition 14.5.**
   [Affine.Duskin.horn_projection](../GlobalResolutions/AffineDuskinHorn.lean)
   uses the distinguished vertex as root in every dimension.
   [Affine.manifold_flat_correction](../GlobalResolutions/AffineManifold.lean)
   takes a primitive $du=\beta$ as input. [Affine.scalarCohomology](../GlobalResolutions/AffineCohomology.lean)
   computes the ring by restriction to $x=0$ modulo $yu$.
   The comparison map and scalar integration require further proofs.

## Full Maurer–Cartan Integration and Regular Coefficients for an Affine Singular Foliation

### Errata

None reported.

### Deviations

1. **Section 2.1.** [Smooth.body_anchor](../GlobalResolutions/BodyAnchor.lean)
   treats the ordinary-body argument in a chart with the derivation supplied.
2. **Proposition 8.1, Lemma 8.3 and Proposition 12.5.** These passages
   share the affine calculations of the September 9 draft. Lean uses
   [rooted horn charts](../GlobalResolutions/AffineDuskinHorn.lean), a
   [given primitive](../GlobalResolutions/AffineManifold.lean) and
   [restriction](../GlobalResolutions/AffineCohomology.lean) modulo $yu$.
   The scalar comparison and reconstruction of regular coefficients
   remain open in Lean.
