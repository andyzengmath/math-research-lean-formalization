# Normal models and resolutions in Lean 4

This package proves the three main theorems of Qingyun Zeng's paper *Normal models and geometric
resolutions of smooth singular foliations* over a chart of the parameter manifold: the realization
of homogeneous normal models, Euler homogenization, and the resolution of quadratic-orbit families
with its dg Lie algebroid. It uses Lean 4.37.1 and mathlib v4.37.1. Run the following commands in
this directory.

```sh
lake exe cache get
lake build
```

[Resolution.lean](Resolution.lean) imports the library. The package
[submersion](../submersion/README.md) in this repository supplies the relative Borel
lemma, the division by flat functions and a lemma on smooth dependence on parameters.

## Main theorem index

The declarations are in the `Resolution` namespace. The numbers are those of the paper.

| Manuscript | Lean |
| --- | --- |
| Theorem 3.1, Euler homogenization | [euler_homogenization](Resolution/Euler/Homogenization.lean), [exists_polynomial_coefficients](Resolution/Euler/Polynomial.lean), [exists_homogeneous_anchor](Resolution/Euler/Anchor.lean) |
| Corollary 3.4, spectrum of the Euler field | [euler_residue_spectrum](Resolution/Euler/Spectrum.lean) |
| Corollary 3.5, prescribed weights | [prescribed_euler_weights](Resolution/Euler/Spectrum.lean) |
| Proposition 4.2, uniform degree bound for kernels | [exists_kernel_weight_le](Resolution/Algebra/FiniteTest.lean) |
| Theorem 4.3, relative graded resolution | [relative_graded_resolution](Resolution/Main.lean) |
| Corollary 4.4, finite test for (H-real) | [exists_hreal_of_forall_le](Resolution/Algebra/FiniteTest.lean) |
| Theorem 5.3, perfection and realization | [GradedComplex.locallyPerfect_tfae, GradedComplex.torIndependent_of_smoothExact](Resolution/Perfection/Main.lean) |
| Theorem 6.4, constant internal ranks | [GradedComplex.smoothExact_of_rank, GradedComplex.smoothExact_term](Resolution/Realization.lean) |
| Corollary 6.5, local freeness off the zero section | [GradedComplex.smoothExact_of_puncturedFree](Resolution/Freeness.lean) |
| Corollary 6.6, constant rank of the anchor | [GradedComplex.smoothExact_of_anchor](Resolution/Freeness.lean) |
| Proposition 6.7, exactness in the upper resolving degrees | [GradedComplex.smoothExact_upper](Resolution/Freeness.lean) |
| Theorem 6.8, normal codimension at most two | [puncturedFree_of_le_two](Resolution/Freeness.lean), [normal_model_realization](Resolution/Main.lean) |
| Corollary 6.11, resolution of Euler-invariant modules | [euler_realization, euler_projectiveDimensionLE](Resolution/Euler/Anchor.lean) |
| Theorem 7.2, normal codimension at most three | [GradedComplex.smoothExact](Resolution/Realization.lean), [normal_model_realization](Resolution/Main.lean) |
| Theorem 9.1, quadratic-orbit families | [quadratic_orbit_resolution, quadratic_tor, quadratic_projectiveDimension](Resolution/Quadratic/Main.lean) |
| Remark 9.2, the module of all tangent fields | [mem_quadraticModule_iff](Resolution/Quadratic/Kernel.lean) |
| Proposition 9.3, exterior dg model | [existsUnique_isQuadraticModel, IsQuadraticModel.exact](Resolution/Quadratic/Calculus.lean), [QuadraticData.algebroid](Resolution/Quadratic/Identities.lean), [QuadraticData.changeFrame_bracket](Resolution/Quadratic/Frames.lean) |
| Proposition 9.6, a family of corank two | [degenerateForm_not_finitePresentation](Resolution/Quadratic/Corank.lean) |
| Theorem A.1, separated smooth monics | [exists_quotient_of_monicFamily, exists_quotient_mul_of_monicFamily](Resolution/Monics/Separated.lean) |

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
| Build | The 61 modules of this package (14,696 lines) build with Lean 4.37.1 and mathlib v4.37.1. |
| Axiom audit | The 1,591 compiled declarations, private ones included, use only the three standard axioms. |
| Source scan | There is no `sorry` or `admit`, and no new axiom. |

Claude Opus 5.6 wrote the Lean code and this README in Claude Code. GPT-6.3 Astra translated the
main definitions and statements back into mathematics, and a separate Claude agent compared the
statements in the index with the paper. An independent review by a human expert has not taken place.

The Lean files are those of revision `b51df9bb` of the private source repository, which also
contains the paper.

## How the statements are expressed

[Basic.lean](Resolution/Basic.lean) contains the definitions for the homogeneous models.

* **The tube.** The theorems are local on the parameter manifold. It is represented by an open set
  `V` of a finite-dimensional real normed space `E`, and the normal space by `Coord c`, the
  functions `Fin c → ℝ`. The conclusions about a polynomial matrix hold at every point `(s, y)`
  with `s` in a smaller open set `V'` and `y` arbitrary, not only near the zero section.
* **Matrices.** `Poly V c` is the polynomial ring in `c` normal variables over the smooth
  functions on `V`. `Homogeneous w₀ w₁ A` says that the entry `A a b` has degree
  `w₁ b - w₀ a`. The weights are arbitrary integers.
* **(H-real).** `HReal w₁ A` says that in each total weight the image of the real matrix `A(s)`
  has the same dimension for all `s` in `V`.
* **Resolutions.** A `GradedComplex` has the terms `F₀ ← F₁ ← ⋯`, and `length` is the number of
  terms after `F₀`. If the first differential is `A`, these terms resolve the image of `A`.
  `FibreExact`, `PolynomialExact` and `SmoothExact` are exactness over the real polynomials at one
  parameter, over `Poly V' c` for every open `V' ⊆ V`, and over the smooth germs at one point.
  In all three cases the matrices are the same.
* **Smooth modules.** Sheaves are expressed by their stalks. `SmoothGerm p` is the ring of germs of
  smooth functions at `p`, and `imageAt A s y` is the stalk of the smooth image of `A`.
  A `FieldModule` gives a module of germs of vector fields at each point of the tube;
  `LocallyFinitelyGenerated` says that finitely many smooth fields generate it at all points near
  a given one.

In `normal_model_realization` the complex that starts with the given matrix `A` has at most `c + 1`
terms. The resolution with at most `c` terms starts with another homogeneous matrix that has the
same smooth image. The theorem also states the bound `c - 1` for the projective dimension of the
stalks, and that the smooth image is the base change of the polynomial image.

In `euler_homogenization` the tube is a product `V × ball 0 ε`. The module is locally finitely
generated and tangent to the zero section; it need not be involutive or finitely presented.
`euler_realization` assumes (H-real) for the homogeneous matrix of generators, as in the paper.

`LocallyPerfect A s₀ y₀` says that on a neighborhood of `(s₀, y₀)` the smooth image of `A` has a
finite resolution by free modules of finite rank whose maps are matrices of smooth functions.
By `GradedComplex.locallyPerfect_tfae` this property at a point of the zero section is equivalent
to exactness of a given polynomial resolution over the smooth germs near the point. Then the
resolution is exact on the whole tube over a neighborhood in the parameter space.

The integers `D` in `exists_kernel_weight_le` and `N` in `exists_hreal_of_forall_le` depend only on
the number of variables, the size of the matrix and the weights. The first theorem holds over fields
of every characteristic; the paper states it in characteristic zero. `euler_residue_spectrum` gives
one finite list of weights near a compact set of parameters.

In `quadratic_orbit_resolution` the bundle is `V × ℝⁿ`, and the forms are a symmetric matrix `B` of
smooth functions on `V`. `CorankLEOne B` says that its rank is at least `n - 1` at every parameter;
the rank may vary. `gradient B` is the covector `B(ξ, ·)`, and `contract` is the contraction with a
covector on the exterior powers of `Rⁿ`, where `R` is the ring of smooth germs at a point of the
tube. `quadraticModule B` is generated by the fields `B(ξ, eᵢ) ∂ⱼ - B(ξ, eⱼ) ∂ᵢ`. The complex has
its polynomial matrices in `quadraticComplex B`. `quadratic_tor` gives an isomorphism at each point
of the zero section in each degree; it does not state that these isomorphisms are natural.

`StrictDGLieAlgebroid` is the usual definition over a commutative ring of functions: a graded module
with a differential, a graded Lie bracket and an anchor that satisfy the Jacobi and Leibniz rules
and are compatible with each other. `IsQuadraticModel B s y` contains the conditions of
Proposition 9.3 over the smooth germs at a point: the term of degree `-i` is `⋀ⁱ⁺²`, the
differential is the contraction with `B(ξ, ·)`, the anchor is the one of the quadratic-orbit fields,
and the brackets of products of sections that are constant along the fibres have the values given in
the paper.
`existsUnique_isQuadraticModel` says that every symmetric `B` has exactly one such dg Lie algebroid,
and `IsQuadraticModel.exact` that it resolves the foliation if the rank of `B` is at least `n - 1`.
By the theorems in [Frames.lean](Resolution/Quadratic/Frames.lean) the anchor, the differential and
the bracket do not depend on the frame of the bundle.

## Structure of the proofs

* [Algebra](Resolution/Algebra) treats homogeneous matrices one weight at a time, constructs the
  kernels under (H-real) and proves the bound on the length. It also contains the minors, the
  generalized inverses and the generic ranks of the differentials. For the uniform degree bound it
  considers one matrix with indeterminate coefficients. A comparison of leading terms shows that
  its specializations have the same ranks in all weights as long as a certain polynomial in the
  coefficients does not vanish. Noetherian induction treats the other specializations.
* [Analysis](Resolution/Analysis) proves exactness on germs. Off the zero section it follows from
  constant ranks or from two separated monics. At the zero section a cycle is corrected to one that
  is flat, divided by a flat radial function, and solved in polar coordinates.
* [Monics](Resolution/Monics) proves Theorem A.1 for functions that are monic along two directions,
  and finds such a pair among the combinations of the minors with smooth coefficients in three
  normal variables. This step is algebraic and replaces the analytic Lemma B.1 of the paper.
* [Euler](Resolution/Euler) proves Theorem 3.1. The paper brings the matrix equation of the
  generators to a normal form. The Lean proof uses the Taylor coefficients of the rescaled
  generators along the rays: the coefficients are homogeneous fields, a contraction argument for a
  singular linear equation expresses the remainder by them, and a Vandermonde matrix expresses
  them by the generators. Corollaries 3.4 and 3.5 follow from the homogeneous generators.
* [Perfection](Resolution/Perfection) proves Theorem 5.3. The paper constructs a homogeneous smooth
  resolution from a finite free one. The Lean proof transports the finite free resolution, term by
  term, to the matrices of the given polynomial resolution. So the cycles at a point of the zero
  section are finitely generated. Up to boundaries they are flat, hence products of a function that
  vanishes at the point with other cycles, and Nakayama's lemma gives exactness.
* [Quadratic](Resolution/Quadratic) treats the quadratic-orbit families of Section 9. For Theorem
  9.1 a suitable frame is chosen, in which all components of the covector `B(ξ, ·)` except the last
  have independent differentials. Where one of them does not vanish, the contraction has a homotopy.
  At the other points they form a regular sequence of germs, and the contraction is exact in the
  exterior degrees at least two, whatever the last component is. The same argument for real
  polynomials at each parameter gives (H-real). For Proposition 9.3 the bracket is first defined
  without derivatives, on all exterior powers over a commutative ring. The anchors then act by
  derivations on the coefficients, and one Leibniz rule for the contraction with `B(ξ, ·)` gives the
  identities for arbitrary coefficients. Remark 9.2 assumes that the nondegenerate parameters are
  dense. Then the last component of the covector also belongs to the regular sequence. For
  Proposition 9.6 a finite presentation would make an ideal of smooth germs finitely generated, and
  Nakayama's lemma gives a contradiction.

## Results that are not included

The package contains neither statements on nontrivial bundles nor the gluing of local resolutions.
It also omits the homogeneous smooth resolutions constructed in Lemma 5.1 and Proposition 5.2, the
vanishing of Tor in Proposition 6.7, Corollary 6.12, the Lie ∞-algebroids of Section 8 with the
corresponding part of Corollary 6.11, the twisted family of Proposition 9.5, the Whitney
stratification in Proposition 9.6, Lemma B.1, and the examples. For Proposition 9.6 it proves that
the module is not finitely presented; the consequence that no resolution by bundles of finite rank
exists is not stated separately. The paper deduces the universality of the dg Lie algebroid in
Proposition 9.3 from the literature; this package does not contain it.

Theorem 6.14 is not stated either. It extends exactness from an annulus to the zero section by the
open mapping theorem. The Lean proof uses `exactNear_zero` in
[Origin.lean](Resolution/Analysis/Origin.lean) in its place: exactness on germs extends to the zero
section if it holds at all other points, also in the presence of one additional parameter.
