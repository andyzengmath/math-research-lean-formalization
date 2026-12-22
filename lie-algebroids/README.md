# Lie algebroids

This project contains a partial Lean 4 formalization of three papers by
Qingyun Zeng. They share a library called `GlobalResolutions`. The smooth
coordinate-anchor argument is common to all three papers, and the two
September manuscripts use the same affine example.

| Manuscript | Results formalized in Lean |
| --- | --- |
| *Homotopy Theory of L∞-Algebroids and Higher Smooth Groupoids* | The [coordinate anchor](GlobalResolutions/BodyAnchor.lean) on arbitrary open charts, [section coefficients and fiberwise linearity](GlobalResolutions/FiniteAnchor.lean) for arbitrary generator sets, and the affine results below. |
| *Full Maurer–Cartan Integration and Regular Coefficients for an Affine Singular Foliation* | The [exact section resolution](GlobalResolutions/AffineResolution.lean), [square-zero CE differential](GlobalResolutions/AffineCE.lean), [graded cohomology](GlobalResolutions/AffineGrading.lean), [crossed module and smooth horn maps](GlobalResolutions/AffineSource.lean), [Kan fillers](GlobalResolutions/AffineKan.lean), [rank-uniform flat correction](GlobalResolutions/AffineManifold.lean), and [edge holonomy](GlobalResolutions/AffineHolonomy.lean) with smooth manifold parameters. |
| *Global L∞-Algebroid Resolutions: Homotopy Invariance and Smooth Coefficient Integration* | [Comparison of resolutions](#resolution-comparison), [framed cochain equations](#from-the-bar-sums-to-the-framed-equations), [variable edge transport](#the-edge-as-inverse-transport), and [morphism units in a fixed frame](#morphism-units-in-a-fixed-frame). In a fixed graded frame the flat edge and its inverse give a chain isomorphism of the endpoint complexes on the chosen summand. |

In the affine example the scalar cohomology ring is

$$
H^\bullet \cong C^\infty(\mathbb R_y)[u]/(yu),\qquad |u|=2.
$$

The [ring equivalence](GlobalResolutions/AffineCohomology.lean) sends the
class of $\eta$ to $u$. Every odd cohomology group vanishes. The smooth
potential theorem permits any prescribed initial value and applies to
families passing through the singular origin.

## Closed two-forms and the full affine equations

[The primitive theorem](GlobalResolutions/AffinePrimitive.lean) takes a smooth
closed relative two-form on a parameter manifold times a closed ordered
simplex. The weighted integral gives one smooth one-form with
$du=\beta$ and zero pullback on the incident edges. The
[ordered face proof](GlobalResolutions/AffineRootEdge.lean) covers the
center at either endpoint. [MCSimplex.flat_solution](GlobalResolutions/AffineMC.lean)
uses this primitive to construct a flat matrix and a unique potential
from the original five Maurer–Cartan equations.

The [triangle example](examples/LeanAffinePrimitive.lean) computes the
primitive of $3kR\,dR\wedge dT$ on $0\le T\le R\le 1$. Its period on the
opposite edge is $k$. A smooth family crosses the origin with nonzero
two-form data and identity corrected potential.

The [edge holonomy example](examples/LeanAffineHolonomy.lean) uses
$L=R+T$, base $(r\exp L,0)$ and $\beta=2\,dR\wedge dT$. The original
transport from $(1,0)$ to $(1,1)$ has scale $e$ and translation $e^2r$.
At $r=0$ its base is the singular origin and its scale is still $e$.

## Remaining formalization

The full affine comparison needs the signed triangle and tetrahedron
Stokes identities and compatible boundary lifts. The regular-coefficient
reconstruction remains open. The general theory requires
[geometric inputs](#geometric-inputs), including higher-dimensional
identities, changes of frame and descent.

## Build and check

Use Git and [elan](https://github.com/leanprover/elan) with the supplied
toolchain and manifest. From `lie-algebroids/` run

```sh
lake exe cache get
lake --wfail build
lake env lean -j1 Audit.lean
```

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

The [Lean workflow review](docs/LEAN-WORKFLOW-REVIEW.md) covers source
checks, independent review and compact progress reports. The optional
[specialist workflow](docs/LEAN-WORKFLOW-REVIEW.md#optional-lean-specialists)
supports M365 and the current host's native agent API.

The [edge holonomy proof](https://github.com/andyzengmath/singularfol/commit/464139f66094c7b93023a13768596aa88dde80c6)
and its [independent review](https://github.com/andyzengmath/singularfol/commit/10023a62e5b5f0d15f31f8de1634d73b6f15d796)
cover the original left matrix equation, uniqueness, smooth parameter
families, and the signed gauge product. This version also includes the
[fixed-frame unit laws](https://github.com/andyzengmath/singularfol/commit/942291c71300140e7cede97e9ea2e3f11e895b05).

The current library has **340 modules**. The build passed with warnings
treated as errors using the pinned dependencies and matching build
caches. The axiom guard examined 6,709 entries and printed 595 named
theorem reports. It found only `propext`, `Classical.choice` and
`Quot.sound`. The direct and Lake reports matched the report from
this project. Both dependency-ordered kernel replays checked 6,703 safe
total entries and matched 46 repeated theorem declarations. The axiom
guard covers the six generated helpers described below.

The five modules for [edge holonomy](GlobalResolutions/AffineHolonomy.lean)
and the root passed replay against their imports. The signed triangle
application passed its own kernel check. All nine application files
compiled and printed 90 named axiom reports. The Lean snippet above
also compiled.

### Earlier two-form check

The [closed two-form update](https://github.com/andyzengmath/singularfol/commit/b00c6244e14067a7f4ed7b7ec43f72ced68a6c54)
adds eight proof modules and a seventh application file. The direct and Lake
builds each passed the axiom guard on **6,584 entries in 327 modules**, with
524 named results. Both kernel replays checked 6,578 safe total entries,
including 42 identical repeated theorem entries. The same six generated
helpers are covered by the axiom guard. The two-form application passed
a separate kernel replay. All seven example files compiled and printed
44 named dependency reports. A [source review](https://github.com/andyzengmath/singularfol/commit/48e4fe2cd169b34fe70b59e19e93b891e0179c8b)
checked the differential, its regularity through faces, the parameter
families, both edge orientations and the full MC application.

### The 0.4.0 baseline

The [three-paper source revision](https://github.com/andyzengmath/singularfol/commit/f54858ee9c8ae407da470a6a51c78e98040ad2bc)
added 32 anchor and affine modules to the existing work. The starting point was
[GlobalResolutions 0.4.0](https://github.com/andyzengmath/singularfol/commit/9e4d3b0e1fbee57b52e612cdfedf67c20c25dd43)
with the same proof files. Numbered references in the guide below follow
the December 2026 paper.

| Check at the 0.4.0 source revision | Result |
| --- | --- |
| Lake build | 319 library modules |
| Axiom audit | 6,467 declaration entries and 509 named reports |
| Axioms used | `propext`, `Classical.choice`, `Quot.sound` |
| Two dependency-ordered kernel replays | 6,461 safe total entries each, including 41 identical repeated declarations |
| Application checks | Six files with 37 named reports |
| Proof placeholders | Zero `sorry` or `admit` placeholders |

Lean's replay primitive skips five generated recursion helpers and one
unsafe constructor-index implementation. The axiom audit covers all six.
An independent source review checked the parameter domains, chart changes,
flat potential and conditional correction in the September lemma.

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
  $\mathbb R^2\times\mathrm{Aff}_+(1)^n\times\mathbb R^{\binom n2}$.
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
uniqueness applies to every solution of $dg\,g^{-1}=A'$ on the domain.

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

$$
u_z(w) = \int_0^1 t\,\beta_{o+t(z-o)}(z-o,w)\,dt.
$$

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

$$
g(q)\exp\!\left(Z_m\int_{[p,q]}u\right)g(p)^{-1}.
$$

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
unit to one. It also treats the zero space of forms and gives the kernel splitting for a
general anchor. [Frame.ofDiagram](GlobalResolutions/Matching.lean) represents maps from
simplices and boundaries by strict maps using Yoneda and limits over the categories of
elements of the test simplicial sets.

[coherent_resolutions](GlobalResolutions/Resolutions.lean) proves the implications of Theorem
5.2 for a nonempty simplicial category with the stated strict presentation. It assumes a
faithful carrier with a natural anchor, the linear description of the target cotensors, the
mapping-space identifications, cofibrant representing objects and preservation of strict
trivial fibrations by relative cotensors. From the augmented quasi-isomorphisms it derives the
lifting property, compatibility with the augmentations, Kan contractions of the homs, inverse
edges and a Kan contraction of the coherent nerve.
[The nerve argument](GlobalResolutions/CoherentNerve.lean) fills boundaries directly by gluing
flags of paths on proper faces and across composition cuts.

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

The geometric application still requires a simplicial diagram with degree-zero constants,
the products of forms and algebroid operations on polynomial cells, and the augmented resolutions with
cofibrant representing objects. It assumes a nonempty simplicial category and identifications
of its mapping spaces with the represented ones. The augmentation identity is for represented
postcomposition. Its identification with geometric composition requires the algebroid model.

## Evaluation and coefficients

[The real simplex functor](GlobalResolutions/Barycentric.lean) and
[enriched evaluation](GlobalResolutions/EnrichedAction.lean) give the parameter calculation of
Theorem 5.3 at a test object, given a category with binary products and a functor on the real
simplices. [Theorem 6.1](GlobalResolutions/LinearTransport.lean) is treated for time-dependent
elements in a fixed real Banach algebra. The proofs construct transport on a compact interval,
give the finite Dyson formula for a closed nilpotent filtration and derive intertwining from
the commutator equation. The [interval contraction](GlobalResolutions/Cylinder.lean) uses
continuous linear differentials.

[Normalized cochains](GlobalResolutions/Normalized.lean) implement the signed product, inner
faces, twisted differential, prism, finite gauge inverse and Hom-complex homotopy equivalence
of Sections 7 and 8. The model uses a fixed graded coefficient ring with parity and a lower
degree bound. [Framed plots](GlobalResolutions/Plots.lean) test regularity at the two
vertices. [The matrix specialization](GlobalResolutions/MatrixComparison.lean) uses finite
graded matrices and entrywise smoothness on real charts. Closed idempotents select mixed Hom
summands.
[comparison_on_Homs and comparison_on_objects](GlobalResolutions/ResolutionCoefficients.lean)
use the local extension conclusion of Theorem 5.2 and an enriched action respecting plots and
fixing constant vertices. They give chain homotopy equivalences and closed isomorphisms for
strictly unital twisting cochains in this model.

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

[HigherCoherence](GlobalResolutions/HigherCoherence.lean) derives the equation of Theorem 9.9
for every positive parameter dimension on lists of suspended homogeneous letters. Inputs
include the higher prism identities of Lemma 9.8 and the family Maurer–Cartan equation. The
bar inverse uses a length-zero inverse and a coderivation law for closedness.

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
then adds its projector on every edge, including degenerate ones. With the chart
hypotheses above and flatness, the [object and Taylor equations](GlobalResolutions/BarFramedEquations.lean)
follow from `FaceWordIdentities` on these inputs. This hypothesis asks for the
finite identities specified above on every positive-dimensional face,
including the whole simplex when $p>0$. For the bundled Hom differential,
supply the corresponding hypotheses for the object at every position.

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
kills the identity whenever the object word identities give the framed
twisting. For a flat framed input, the unary vertex value induces the
[identity chain map](GlobalResolutions/BarUnitValues.lean) on each
object complex. On the auxiliary object cochain the projector occurs
on degenerate edges.

The [unit examples](examples/UnitChecks.lean) exercise a nonzero
zero-form in an interior slot, a proper summand on an edge, the role
of the structure form, and two copies of a graded summand. The
[fixed-frame review](https://github.com/andyzengmath/singularfol/commit/f56ad49c678475a5c45ef13da703b24aa01d7c28)
records the common-frame hypothesis and the individual checks.

Higher-dimensional finite word identities, normalization of the actual
integral on degenerate pullbacks and gluing across frames remain open.

## Geometric inputs

Applying these results to the full manuscript still requires the smooth algebroid and cobar
constructions, the polynomial and NQ dictionaries, localization and descent, the bundle and
sheaf models of coefficients, the superconnection transport argument, higher de Rham
kernel identities, frame changes and higher shuffles. The examples and the varying-base
comparison still require their own proofs in Lean.

## Errata and deviations

The [scope record](docs/ERRATA-AND-DEVIATIONS.md) lists the choices of
model and proof. It records seven grouped deviations for the December
paper and two for each September draft, with zero reported errata for
the covered passages of each source. The comparison of resolutions uses
a strict presentation. The edge proof sums ordered integrals directly
and derives composition on subintervals from the ODE.

Cite the paper and the version of the formalization used. The two-form,
holonomy and morphism unit proofs extend version 0.4.0. The project
imports the pinned third-party dependencies
under their respective licenses.
