# Normal models and resolutions in Lean 4

This package proves the results of Qingyun Zeng's paper *Normal models and geometric resolutions of
smooth singular foliations* over a chart of the parameter manifold: Euler homogenization, the
realization of homogeneous normal models, their Lie ∞-algebroids, the resolution of quadratic-orbit
families with its dg Lie algebroid, and the examples. For vector bundles over finite-dimensional
σ-compact Hausdorff manifolds the package also constructs the dg Lie algebroid of a quadratic-orbit
family and proves its uniqueness, its exactness and its universal property. It uses Lean 4.37.1 and
mathlib v4.37.1. Run the following commands in this directory.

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
have no rows of their own.
Theorem I is contained in Theorems 4.3, 6.4, 6.8 and 7.2 and Corollary 6.5, and Theorem II is
Theorem 3.1. The global resolution of Theorem III and its dg Lie algebroid are in Proposition 9.3
for vector bundles; the groups Tor and the projective dimension are in Theorem 9.1. The question in
Remark 8.2 is open.

| Manuscript | Lean |
| --- | --- |
| Definition 2.1, geometric resolutions by vector bundles | [IsGeometricResolution](Resolution/Perfection/Bundles.lean) |
| Lemma 2.2, change of the generators in a finite resolution | [Resolvable.exists_kernel, Resolvable.of_mul_eq](Resolution/Perfection/Syzygies.lean), [isFiniteFree_hasFiniteResolutionOfLength_ker](Resolution/Algebra/Schanuel.lean) |
| Lemma 2.3, the normal Taylor map | [taylor_surjective, taylorEquivTube, taylorSlotsEquiv, GradedComplex.SheafExact.exact_completion, GradedComplex.exact_completion_of_summands](Resolution/Analysis/Taylor.lean) |
| Theorem 3.1, Euler homogenization | [euler_homogenization](Resolution/Euler/Homogenization.lean), [exists_polynomial_coefficients](Resolution/Euler/Polynomial.lean), [exists_homogeneous_anchor](Resolution/Euler/Anchor.lean) |
| Corollary 3.4, spectrum of the Euler field | [euler_residue_spectrum](Resolution/Euler/Spectrum.lean) |
| Corollary 3.5, prescribed weights | [prescribed_euler_weights](Resolution/Euler/Spectrum.lean) |
| Proposition 4.2, uniform degree bound for kernels | [exists_kernel_weight_le](Resolution/Algebra/FiniteTest.lean) |
| Theorem 4.3, relative graded resolution | [relative_graded_resolution](Resolution/Main.lean), [GradedComplex.hreal](Resolution/Relative.lean) |
| Corollary 4.4, finite test for (H-real) | [exists_hreal_of_forall_le](Resolution/Algebra/FiniteTest.lean) |
| Lemma 5.1, homogeneous generators of modules with weights | [weighted_euler_homogenization, exists_homogeneous_matrix](Resolution/Euler/Weighted.lean) |
| Proposition 5.2, homogeneous smooth resolutions | [exists_homogeneous_resolution](Resolution/Perfection/Homogeneous.lean) |
| Theorem 5.3, perfection and realization | [GradedComplex.locallyPerfect_tfae, GradedComplex.torIndependent_of_smoothExact](Resolution/Perfection/Main.lean) |
| Theorem 6.4, constant internal ranks | [GradedComplex.smoothExact_of_rank, GradedComplex.smoothExact_term](Resolution/Realization.lean) |
| Corollary 6.5, local freeness off the zero section | [GradedComplex.smoothExact_of_puncturedFree](Resolution/Freeness.lean) |
| Corollary 6.6, constant rank of the anchor | [GradedComplex.smoothExact_of_anchor](Resolution/Freeness.lean) |
| Proposition 6.7, the upper resolving degrees | [GradedComplex.smoothExact_upper](Resolution/Freeness.lean), [GradedComplex.constantSphereRank_upper, GradedComplex.isZero_tor_upper, isZero_tor_of_hreal](Resolution/Perfection/Upper.lean) |
| Theorem 6.8, normal codimension at most two | [puncturedFree_of_le_two](Resolution/Freeness.lean), [normal_model_realization](Resolution/Main.lean) |
| Corollary 6.11, resolution of Euler-invariant modules | [euler_realization, euler_projectiveDimensionLE](Resolution/Euler/Anchor.lean), [InvolutiveAt.eulerInvariantAt](Resolution/Euler/Basic.lean), [GradedComplex.StartsWith.exists_homogeneous_structure](Resolution/Higher/Main.lean) |
| Corollary 6.12, Euler-invariant modules at a point | [euler_point_resolution](Resolution/Euler/Point.lean) |
| Lemma 6.13, lifting neighborhoods | [exists_seminorm_lift](Resolution/Analysis/OpenMapping.lean) |
| Theorem 6.14, realization from an annulus | [annular_realization](Resolution/Analysis/Annular.lean) |
| Theorem 7.2, normal codimension at most three | [GradedComplex.smoothExact](Resolution/Realization.lean), [normal_model_realization](Resolution/Main.lean) |
| Proposition 8.1, homogeneous higher structure | [GradedComplex.exists_homogeneous_structure, GradedComplex.universal_structure](Resolution/Higher/Main.lean) |
| Corollary 8.3, linear weights | [GradedComplex.exists_strictDGLieAlgebroid](Resolution/Higher/Main.lean) |
| Theorem 9.1, quadratic-orbit families | [quadratic_orbit_resolution, quadratic_tor, quadratic_projectiveDimension](Resolution/Quadratic/Main.lean), [quadratic_isGeometricResolution](Resolution/Quadratic/Geometric.lean) |
| Remark 9.2, the module of all tangent fields | [quadraticHomologyEquiv, mem_quadraticModule_iff, quadraticModule_eq_quadraticTangentModule_tfae](Resolution/Quadratic/Kernel.lean) |
| Proposition 9.3, exterior dg model | [existsUnique_isQuadraticModel, IsQuadraticModel.exact](Resolution/Quadratic/Calculus.lean), [QuadraticData.algebroid](Resolution/Quadratic/Identities.lean), [QuadraticData.changeFrame_bracket](Resolution/Quadratic/Frames.lean), [IsQuadraticModel.mem_range_anchor, IsQuadraticModel.universal](Resolution/Quadratic/Universal.lean) |
| Proposition 9.3 over an open subset of the tube | [existsUnique_isQuadraticModelOn, IsQuadraticModelOn.exact, IsQuadraticModelOn.mem_range_anchor, IsQuadraticModelOn.universal](Resolution/Quadratic/Sections.lean), [IsQuadraticModelOn.isMap_germ](Resolution/Quadratic/Germs.lean) |
| Proposition 9.3 over a vector bundle | [existsUnique_isBundleModel](Resolution/Bundle/Unique.lean), [IsBundleModel.exact, IsBundleModel.exact_near, IsBundleModel.mem_range_anchor](Resolution/Bundle/Exact.lean), [IsBundleModel.universal](Resolution/Bundle/Universal.lean) |
| The example after Proposition 9.3, brackets of higher syzygies | [IsQuadraticModel.bracket_diagonal, IsQuadraticModel.bracket_diagonal_mem_vanishingIdeal_iff, IsQuadraticModel.exists_bracket_notMem](Resolution/Quadratic/Bracket.lean) |
| Proposition 9.5, a twisted syzygy | [twisted_quadratic_resolution](Resolution/Quadratic/Twisted.lean) |
| Proposition 9.6, a family of corank two | [degenerateForm_not_finitePresentation](Resolution/Quadratic/Corank.lean), [degenerateForm_not_isGeometricResolution](Resolution/Quadratic/Obstruction.lean), [degenerateForm_isWhitneyStratification](Resolution/Quadratic/Whitney.lean) |
| Theorem A.1, separated smooth monics | [exists_quotient_of_monicFamily, exists_quotient_mul_of_monicFamily, eq_zero_of_monicFamily_mul](Resolution/Monics/Separated.lean) |
| Lemma B.1, analytic coordinate annihilators | [analytic_coordinate_monics](Resolution/Monics/Analytic.lean) |

| Example | Lean |
| --- | --- |
| Example 3.6, a resonance in the matrix of the Euler weights | [resonance_resolution, resonanceDefect_identities, eulerDerivative_resonanceDefect, resonance_no_gauge, resonanceShear_gauge, resonance_not_constantSphereRank](Resolution/Examples/Resonance.lean), [existsUnique_resonance_algebroid, resonanceData_weight, resonanceData_exact, resonanceData_homotopy_derivation](Resolution/Examples/ResonanceAlgebroid.lean), [existsUnique_resonance_algebroidOn, resonanceDataOn_weight, resonanceDataOn_exact, resonanceData_universal, resonanceDataOn_universal](Resolution/Examples/ResonanceSections.lean) |
| Example 5.4, a coefficient ring not given by normal coordinates | [curve_koszul, nonempty_curveImage_equiv, isZero_tor_curveIdeal, nonempty_ker_curveRealization_equiv](Resolution/Examples/ExponentialCurve.lean) |
| Example 6.9, an anchor whose rank drops | [anchorDrop_resolution, anchorDrop_tor, anchorDrop_values_of_relations](Resolution/Examples/AnchorDrop.lean) |
| Example 6.10, an image that is not closed | [flatForm_free, flatForm_image_not_closed_near](Resolution/Examples/Nonclosed.lean) |
| Example 7.3, the bound in codimension three is sharp | [coordinate_resolution, coordinate_tor, coordinate_projectiveDimension](Resolution/Examples/SharpBound.lean) |
| Example 7.4, independent monic radial families | [monicPair_resolution, monicPair_hilbertSeries, cubicPair_relation](Resolution/Examples/MonicPairs.lean) |
| Example 9.4, a Lie–Poisson contraction | [liePoisson_resolution, liePoisson_tor, hasIsotropy_liePoisson_of_pos, hasIsotropy_liePoisson_of_neg, hasIsotropy_liePoisson_of_zero, not_hasIsotropy_liePoisson](Resolution/Examples/LiePoisson.lean), [exists_liePoisson_cantor](Resolution/Examples/CantorLocus.lean), [poissonBracket_jacobi, quadraticModule_eq_span_hamiltonianField](Resolution/Examples/Poisson.lean) |
| Remarks after Proposition 9.6, isotropy of the degenerate family | [hasIsotropy_degenerateForm, degenerateForm_cotangent, hasIsotropy_degenerateForm_zero](Resolution/Examples/HeisenbergIsotropy.lean) |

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
| Build | The 146 modules of this package (34,964 lines) build with Lean 4.37.1 and mathlib v4.37.1, without warnings. |
| Axiom audit | The 4,129 compiled declarations, private ones included, use only the three standard axioms. |
| Source scan | There is no `sorry` or `admit`, and no new axiom. |

Claude Opus 5.6 wrote the Lean code and this README in Claude Code. GPT-6.3 Astra translated the
main definitions and statements back into mathematics, and separate Claude agents compared the
statements in the index with the paper. An independent review by a human expert has not taken place.

The Lean files are those of revision `cc0b9bb3` of the private source repository, which also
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
  `LocallyFinitelyGenerated` says that finitely many smooth fields generate it at all points near
  a given one.

### Preliminaries

Lemma 2.2 is proved in two forms. `isFiniteFree_hasFiniteResolutionOfLength_ker` is about modules
over a local ring, such as the stalks at the point of the lemma. `Resolvable.exists_kernel` is about
matrices of smooth functions and gives the resolution on a neighborhood: `Resolvable k M p` says
that the relations between the columns of `M` have a free resolution near `p` with at most `k`
terms.

`taylor` is the normal Taylor map from the smooth functions on an open neighborhood of the zero
section in the tube over `V` to the formal power series in the normal variables whose coefficients
are smooth functions on `V`. Its kernel consists of the normally flat functions, those whose normal
derivatives of all orders vanish on the zero section, and it is surjective. `taylorEquivTube` is the
resulting isomorphism for a product `V × W`. For the second part of Lemma 2.3,
`GradedComplex.SheafExact` says that every homogeneous component of a complex is exact at the terms
after `F₀` as a complex of sheaves on `V`: a cycle over an open subset of `V` has primitives near
every point of this subset.

### Normal models

In `normal_model_realization` the complex that starts with the given matrix `A` has at most `c + 1`
terms after `F₀`. The resolution with at most `c` such terms starts with another homogeneous matrix
that has the same smooth image. The theorem also states the bound `c - 1` for the projective
dimension of the stalks, and that the smooth image is the base change of the polynomial image.

The theorems on a given complex, such as Theorem 6.4 and its corollaries, assume that it is exact
in every real fibre, as the complex of `relative_graded_resolution` is. By `GradedComplex.hreal`
its matrices then satisfy (H-real). In Theorem 4.3 this expresses that the syzygies form a vector
bundle in each weight. `ConstantSphereRank D` says that the real matrix `D(s, y)` has the same rank
for all `s` in `V` and all `y` on the unit sphere, and `PuncturedFree A` that the image of `A(s)`
over the real polynomials is free after localization at every real `y ≠ 0`.

In `euler_homogenization` the tube is a product `V × ball 0 ε`. The module is locally finitely
generated and tangent to the zero section; it need not be involutive or finitely presented.
`euler_realization` assumes (H-real) for the homogeneous matrix of generators, as in the paper.
`euler_residue_spectrum` gives one finite list of weights near a compact set of parameters.

`LocallyPerfect A s₀ y₀` says that on a neighborhood of `(s₀, y₀)` the smooth image of `A` has a
finite resolution by free modules of finite rank whose maps are matrices of smooth functions.
By `GradedComplex.locallyPerfect_tfae` this property at a point of the zero section is equivalent
to exactness of a given polynomial resolution over the smooth germs near the point. Then the
resolution is exact on the whole tube over a neighborhood in the parameter space.
`exists_homogeneous_resolution` does not start from a polynomial resolution. From a homogeneous
matrix whose image is locally perfect at a point of the zero section it constructs a complex of
homogeneous matrices that begins with this matrix and is exact over the smooth germs on such a tube.

The integers `D` in `exists_kernel_weight_le` and `N` in `exists_hreal_of_forall_le` depend only on
the number of variables, the size of the matrix and the weights. The first theorem holds over fields
of every characteristic; the paper states it in characteristic zero.

`annular_realization` assumes that two homogeneous matrices are exact over the formal power series
in the normal variables whose coefficients are smooth functions on `V`, and on smooth germs at the
points with `1/4 < |y| < 4`, where `|y|` is the Euclidean norm. Then they are exact on smooth germs
at every point of the tube, and a normally flat cycle near a point has a normally flat primitive
near this point.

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
every `L∞`-algebroid on graded projective modules in negative degrees, of any rank and of any
length, with an anchor that takes values in the image of the given one, has an `L∞`-morphism to the
structure over `U`. These morphisms are the vertices of a simplicial set, whose `m`-simplices have
coefficients in the polynomial forms on the `m`-simplex, and this is a contractible Kan complex. So
any two of the morphisms are homotopic.

The dg Lie algebroid of Proposition 9.3 has this property over the smooth germs at a point, over an
open subset of the tube and, if the base is σ-compact, over the total space of a vector bundle
(`IsQuadraticModel.universal`, `IsQuadraticModelOn.universal`, `IsBundleModel.universal`). In all
three cases the forms have rank at least `n - 1` at every parameter. The dg Lie algebroid of Example
3.6 has the property over the smooth germs at a point and over an open subset of the tube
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
modules agree at all points if and only if the nondegenerate parameters are dense.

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

`HasIsotropy F p L` says that the Lie algebra `L` is the isotropy of the module `F` of vector fields
at `p`: the members of the stalk that vanish at `p`, modulo the product of the stalk with the ideal
of the functions that vanish at `p`, with the bracket of vector fields.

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
  unit normal sphere. This proves Theorem 6.14. The paper uses the open mapping theorem here;
  Lemma 6.13 is proved separately.
* [Monics](Resolution/Monics) proves Theorem A.1 for two functions `P` and `Q`, each monic along one
  direction and constant along the direction of the other. If `P α + Q β = 0`, then the quotient
  `β / P = -α / Q` is locally bounded, and it extends continuously to the zeros of `P` and `Q`. Its
  difference quotients are quotients of the same kind, so it is smooth. In three normal variables
  such a pair is found among the combinations of the minors with smooth coefficients. This step is
  algebraic and does not use the analytic Lemma B.1. That lemma is proved by a division with
  remainder for convergent power series.
* Three files combine these results. [Relative.lean](Resolution/Relative.lean) constructs the
  resolutions of Theorem 4.3 and bounds their length.
  [Realization.lean](Resolution/Realization.lean) proves Theorem 6.4 and the exactness in Theorem
  7.2. [Freeness.lean](Resolution/Freeness.lean) proves Corollaries 6.5 and 6.6 and the exactness in
  Theorem 6.8 and Proposition 6.7: at a point where the image is locally free a splitting gives a
  homotopy, so the complex of real matrices at this point is exact.
  [Projective.lean](Resolution/Projective.lean) bounds the projective dimension of the stalks, and
  [Main.lean](Resolution/Main.lean) states Theorems 4.3 and 7.2.
* [Euler](Resolution/Euler) proves Theorem 3.1. The paper brings the matrix equation of the
  generators to a normal form. The Lean proof uses the Taylor coefficients of the rescaled
  generators along the rays: the coefficients are homogeneous fields, a contraction argument for a
  singular linear equation expresses the remainder by them, and a Vandermonde matrix expresses
  them by the generators. Corollaries 3.4 and 3.5 follow from the homogeneous generators. Lemma 5.1
  is reduced to Theorem 3.1: a vector function with weights becomes a vector field on a tube with
  more parameters and one more normal variable.
* [Perfection](Resolution/Perfection) proves Proposition 5.2 and Theorem 5.3. The relations between
  the columns of a homogeneous matrix are generated by homogeneous columns, by Lemma 5.1, and this
  step is repeated until the projective dimension is at most one. For Theorem 5.3 the finite free
  resolution is transported, term by term, to the matrices of the given polynomial resolution. So
  the cycles at a point of the zero section are finitely generated. Up to boundaries they are flat,
  hence products of a function that vanishes at the point with other cycles, and Nakayama's lemma
  gives exactness.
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
  theorem on the spaces of morphisms in `holFol`.
* [Quadratic](Resolution/Quadratic) treats the quadratic-orbit families of Section 9. For Theorem
  9.1 a suitable frame is chosen, in which all components of the covector `B(ξ, ·)` except the last
  have independent differentials. Where one of them does not vanish, the contraction has a homotopy.
  At the other points they form a regular sequence of germs, and the contraction is exact in the
  exterior degrees at least two, whatever the last component is. The same argument for real
  polynomials at each parameter gives (H-real). For Proposition 9.3 the bracket is first defined
  without derivatives, on all exterior powers over a commutative ring. The anchors then act by
  derivations on the coefficients, and one Leibniz rule for the contraction with `B(ξ, ·)` gives the
  identities for arbitrary coefficients. If the nondegenerate parameters are dense, the last
  component of the covector also belongs to the regular sequence, and the foliation consists of all
  tangent fields. If the forms are degenerate near a parameter, the rows of the adjugate matrix of
  `B` give tangent fields, and at the points of the zero section over this parameter at least one of
  them does not belong to the foliation. For Proposition 9.5 the homology of a resolution
  on the zero section is given by explicit derivatives, and the determinants of the holonomies are
  compared by the sign of one continuous determinant. For Proposition 9.6 a finite presentation
  would make an ideal of smooth germs finitely generated, and Nakayama's lemma gives a
  contradiction.
* [Bundle](Resolution/Bundle) treats Proposition 9.3 over vector bundles. The dg Lie algebroid on a
  fibre is the one over an open subset of a tube with a point as parameter space, and the values of
  the operations on the fibres are smooth in the trivializations. So they define operations on the
  sections over the total space, and all identities can be checked on the fibres. For the
  uniqueness, sections of `W` that are supported in a trivialization generate the module locally.
  Exactness follows from exactness in the trivializations by a partition of unity. The module of
  sections is projective because `W` is a direct summand of a trivial bundle.
* [Examples](Resolution/Examples) contains the examples. For Example 3.6 the dg Lie algebroid is
  constructed over a commutative ring with two elements `x`, `y` and two commuting derivations that
  act on them as in the example. For Example 9.4 and the remarks after Proposition 9.6 the folder
  contains the Poisson bracket of a family of quadratic forms on `ℝ³`, the isotropy of a module of
  vector fields at a point, and the three-dimensional Lie algebras that occur.

## Results that are not included

* **Global statements.** Proposition 9.3 is proved for vector bundles over manifolds, and
  Proposition 9.5 is about a bundle over the circle. All other results are stated over one chart:
  for matrices, for modules of germs of vector fields, for modules over the smooth functions on an
  open set or, in `IsGeometricResolution`, for bundles over an open set. In particular the groups
  Tor of Theorem 9.1 are determined at the points of the zero section of a tube, not as bundles over
  the parameter manifold. The gluing of local resolutions and sheaves of `L∞`-algebroids are not
  treated. For matrices, `GradedComplex.exact_toSmooth` deduces exactness over the smooth functions
  on an open set from exactness on germs ([Gluing.lean](Resolution/Higher/Gluing.lean)).
* **Tensor products and groups Tor.** The tensor products with the smooth functions in Theorems 5.3
  and 7.2 and the groups Tor over the polynomials in Theorem 5.3 and Proposition 6.7 are formed over
  `Poly V' c` for all open sets `V' ⊆ V` that contain the parameter, not over the stalks of the
  sheaf of polynomials.
* **Auxiliary lemmas.** Lemma 2.2 is not stated for sheaves of modules over a general sheaf of
  rings. In the second part of Lemma 2.3 the terms are graded direct summands of graded free modules
  of finite rank. It is not proved that a finite graded locally free module on `V` has this form;
  this holds if `V` has finitely many connected components. Lemmas 3.2, 3.3, 6.1 to 6.3, 7.1, A.2
  and A.3 are steps in proofs of the paper; the Lean proofs use the arguments described above
  instead.
* **Higher structures.** The projections to nonzero weights, the total Euler field and the formula
  for the obstructions are not used for the results of Section 8. For Example 3.6 the action of the
  total Euler field is the operator `weightOperator`. Universality is proved over the smooth germs
  at one point, over the functions on one open set or, for Proposition 9.3, over the functions on
  the total space, not for sheaves.
* **Quadratic-orbit families.** The formula in Remark 9.2 for the first homology in terms of the
  Schur complement is not proved. In Proposition 9.5 the class of the bundles in the real K-theory
  of the circle is not considered, and in Proposition 9.6 the strata are given by formulas, without
  a proof that they are semialgebraic.
* **Examples.** For Example 9.4 the description of the leaves and the comparison with analytic
  foliations are omitted. The bivector and the cotangent Lie algebroid are not defined; the files
  treat the Poisson bracket of functions and its linear part at the points of the zero section
  (`fderiv_poissonBracket_diagonal`). The locus with a Cantor set is treated for one real parameter.
* **Convergent series.** Lemma B.1 is stated for the ring of convergent real power series. It is not
  proved that this ring consists of the germs of the real analytic functions.
* **Remarks.** Some remarks of the paper are not included: the Taylor parts after Corollary 3.5, the
  matrix `X = PY` after Example 3.6, the kernel of the realization map after Proposition 6.7, the
  Hilbert series in the proof of Theorem 9.1 and the control data after Proposition 9.6.
