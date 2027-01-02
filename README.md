# Mathematical research in Lean

## Normal models and resolutions of singular foliations

The [resolution project](resolution/) proves the results of the paper *Normal
models and geometric resolutions of smooth singular foliations*, most of them
over a chart of the parameter manifold. If the images of a homogeneous normal
model have the same dimension in each weight at all parameters, and the normal
codimension is at most three, then near each parameter the model has a finite
resolution by polynomial matrices that stays exact over smooth germs. A locally
finitely generated module of vector fields that is tangent to the zero section
and invariant under the Euler field has finitely many homogeneous generators
near each point of the zero section. The quadratic-orbit foliation of a family
of symmetric forms of corank at most one on the fibres of a vector bundle has a
resolution by the exterior powers of the bundle. If the base is a
finite-dimensional σ-compact Hausdorff manifold, the resolution is a strict dg
Lie algebroid over the smooth functions on the total space and a universal
L∞ algebroid of the foliation. The same holds over the smooth germs at each
point of a chart. No human has reviewed the project.
[Theorem index](resolution/README.md#main-theorem-index) ·
[Verification](resolution/README.md#verification) ·
[Results that are not included](resolution/README.md#results-that-are-not-included)

```sh
cd resolution
lake exe cache get
lake build
```

## Global Dolbeault L∞ algebroid resolutions of singular holomorphic foliations

The [holomorphic foliations project](hol-fol/) formalizes the algebraic form of
the main theorem of a paper in preparation by Jonathan Block, Zhaoting Wei and
Qingyun Zeng. An adapted resolution of a dg Lie algebroid carries an L∞
algebroid structure for which the resolution is a strict morphism. The space of
these structures is contractible, and so is the space of comparisons between two
of them. The geometric input enters as hypotheses. A separate part is about a
commutative algebra over a field of characteristic zero. It proves that every
module of derivations that is closed under the commutator has a resolution by an
L∞ algebroid, and that the space of L∞ morphisms to this resolution from any L∞
algebroid on projective modules in negative degrees with anchor in the module is
contractible. An L∞ morphism between two L∞ algebroids on projective modules in
negative degrees has a homotopy inverse exactly when its linear part is a
quasi-isomorphism. The homotopy category of these L∞ algebroids is the
localization at the quasi-isomorphisms of the category of all L∞ algebroids in
negative degrees and strict morphisms. On a module in negative degrees the L∞
algebroids are also described by symmetric brackets with an anchor. No human has
reviewed the project.
[Theorem index](hol-fol/README.md#main-theorem-index) ·
[Verification](hol-fol/README.md#verification) ·
[Results that are not included](hol-fol/README.md#results-that-are-not-included)

```sh
cd hol-fol
lake exe cache get
lake --wfail build
```

## Banach rings, endpoint matrices and H-unital algebras

The [Banach ring project](banach-ring-ktheory/) has six libraries. The
[first](banach-ring-ktheory/BanachK/README.md) proves two theorems of
Ko Aoki. The inclusion of the constant functions induces an isomorphism
$K_{-1}(E)\to K_{-1}(C([0,1];E))$ of algebraic $K$-groups for every Banach
ring $E$. For a filtered colimit of Banach rings, the canonical map from the
colimit of the groups $K_{-1}$ to $K_{-1}$ of the colimit is injective. The Lean proof is
elementary and different from Aoki's. It compares Laurent polynomials with
absolutely summable Laurent series.

The [second library](banach-ring-ktheory/EndpointMatrices/README.md) lifts matrices
of formal power series at the endpoints of intervals to matrices of smooth
functions. Every invertible matrix lifts to an invertible matrix, and an idempotent
matrix lifts to an idempotent matrix exactly when its ranks at the two endpoints of
each interval agree. The
[third library](banach-ring-ktheory/HUnital/README.md) proves criteria for H-unital
algebras and excision for the bar complex. Ideals of flat functions and the algebra
of rapidly decreasing matrices are H-unital. The
[fourth library](banach-ring-ktheory/SmoothKernels/README.md) proves that algebras of
smooth kernels are H-unital: the kernels with compact support on the line, the smooth
families of kernels over a circle with a common bound for the supports, the ideal of
the families which are flat over a given closed subset of the circle, and the quotient
by this ideal. The
[fifth library](banach-ring-ktheory/KernelJets/README.md) proves Borel's lemma with
parameters and common support. For a given finite set of points of a circle, it
identifies the algebra of smooth families of kernels with a common bound for the
supports, modulo the families which are flat at these points, with a product of
algebras of formal power series of kernels with a common bound for the supports. The
[sixth library](banach-ring-ktheory/KernelKZero/README.md) computes the groups $K_0$,
relative to the scalars, of four algebras: the smooth kernels with compact support on
the line, the smooth kernels on a circle, the smooth families over a closed arc of a
circle of kernels on the line with a common bound for their supports, and the Taylor
series of such families at the two endpoints of the arc.
The first three groups are infinite cyclic, and the last one is free abelian of rank two.
No human has reviewed the project.
[Aoki's preprint](https://arxiv.org/abs/2409.09651v1) ·
[Results and verification](banach-ring-ktheory/README.md#results-and-verification)

```sh
cd banach-ring-ktheory
lake exe cache get
lake --wfail build
```

## Positive sectional curvature on S² × S²

The [rotation commutator project](s2xs2-positive-curvature/) constructs
a smooth metric on the standard product of two unit spheres with positive
sectional curvature on every tangent two-plane. Lean proves the uniform
minimum estimate for both signs of the second deformation. At the first
stage the zero planes are precisely the tangent planes of one flat,
totally geodesic torus.
[Preprint](https://hexagonmath.org/2612.04966v1) ·
[Results and verification](s2xs2-positive-curvature/README.md#results-and-verification)

```sh
cd s2xs2-positive-curvature
lake exe cache get
lake build Hopf
```

## Smooth submersions, flatness and factorization

The [submersion project](submersion/) formalizes the main results of four
papers. For Euclidean coordinate projections with positive-dimensional
fibers, pullback on smooth real functions is flat exactly in base dimensions
zero and one. The same criterion holds for germs. The library also proves
the four-square theorem and the rank-one factorization results.
[Proof guide and verification](submersion/README.md#results-and-verification)

```sh
cd submersion
lake exe cache get
lake build
```

## Lie algebroids

The [Lie algebroids project](lie-algebroids/) is a partial formalization of
three papers on homotopy theory, affine integration, and global resolutions. The
Lean library proves the local anchor formula, the affine cohomology computation
and smooth flat correction. In a common graded frame it proves the comparison
with edge transport and, for flat inputs, the object and Taylor equations of the
iterated integrals on simplices of every dimension. It constructs the full
smooth integration of the L∞-algebroids over a manifold as a simplicial functor
to simplicial sheaves. For L∞-algebroids in negative degrees whose modules are
finitely generated and projective in each degree, this functor maps weak
equivalences to homotopy equivalences over the manifold. Over the reals it
proves that a coderivation of degree $-1$ squares to zero exactly when its unary
bracket is a differential and its brackets satisfy the Jacobi identities. For a
module of derivations of a commutative algebra over a field of characteristic
zero it proves the coherent uniqueness of its geometric resolutions by
L∞-algebroids: the mapping spaces between them and the homotopy-coherent nerve
of their simplicial category are contractible Kan complexes. The global sections
of a resolution of a singular foliation by vector bundles of constant rank have
the structure of such a resolution. Over a commutative real algebra a weak
equivalence between L∞-algebroids on projective modules in negative degrees
induces a quasi-equivalence of the dg categories of cohesive modules. These
parts use the [HolFol package](hol-fol/). The representations up to homotopy of
a simplicial presheaf over a manifold, on graded vector bundles, form a dg
category, and a second one with sheafified complexes of morphisms. The pullback
along a homotopy equivalence over the manifold whose homotopies fix the vertices
is a quasi-equivalence of these categories. The localization as an ∞-category,
the internal Kan replacement of simplicial sheaves and descent are not
formalized.
The [proof guide](lie-algebroids/README.md#results-and-verification) gives
the verified scope and [remaining constructions](lie-algebroids/README.md#remaining-formalization).

```sh
cd lie-algebroids
lake exe cache get
lake --wfail build
```

## Homotopy descent through shifted Banach completions for curved modules

The [Hom descent project](hom-descent-paper/) constructs a continuous chain
homotopy inverse to scalar extension on Hom complexes from the coefficient
estimates and smooth module presentations. It recovers both maps of a supplied equivalence
up to homotopy at the same level. The project README gives the hypotheses,
[verification results](hom-descent-paper/README.md#results-and-verification)
and [scope of the formalization](hom-descent-paper/README.md#scope-and-assumptions).

```sh
cd hom-descent-paper
lake exe cache get
lake --wfail build
```

## Topological K-theory of cohesive modules

The [dgc-ktheory project](dgc-ktheory/) contains a partial Lean 4 formalization of
Qingyun Zeng’s paper *Topological K-theory of cohesive modules*. It proves the
Morita equivalence of Proposition 2.3, the ordinary localization comparison
in §2.4, and the ordinary Grothendieck group calculation over a point.

### Build

With Git and [elan](https://github.com/leanprover/elan) installed, run these commands
from the repository root. The project pins Lean 4.37.1 and Mathlib v4.37.1.

```sh
cd dgc-ktheory
lake exe cache get
lake --wfail build CohesiveK.SecondKind CohesiveK.Ordinary
```

To inspect the main declarations, use these imports in a Lean file in the project.

```lean
import CohesiveK.SecondKind
import CohesiveK.Ordinary

#check CohesiveK.Dga.projective_retract
#check CohesiveK.Dga.morita
#check CohesiveK.Dga.secondKindEquivalence
#check CohesiveK.Dga.regularImage
#check CohesiveK.point_ordinary
```

### Proof guide

The §2 constructions work for a unital, nonnegatively graded, uncurved
differential graded algebra $A$ over a field. The degree-zero algebra $A^0$
can be noncommutative.

| Paper | Result checked in Lean | Source |
| --- | --- | --- |
| §2, proof of Proposition 2.3 | A curvature correction makes the doubled free module flat. Closed maps exhibit the original projective module as a retract. | [ProjectiveRetract.lean](dgc-ktheory/CohesiveK/ProjectiveRetract.lean#L140) |
| Proposition 2.3 | Restriction from cohesive modules to finite free twists induces an equivalence of derived categories of right dg modules. | [Morita.lean](dgc-ktheory/CohesiveK/Morita.lean#L54) |
| §2.4, proof of Theorem I | Evaluation at the regular module and the Hom tests give inverse functors on the ordinary localizations. The rank-one representable maps to the regular right module. | [SecondKind.lean](dgc-ktheory/CohesiveK/SecondKind.lean#L65) |
| §4, over a point | The coefficient complex detects homotopy equivalences. Exact triangles and truncations give the signed Euler formula. | [Paper.lean](dgc-ktheory/CohesiveK/Paper.lean) |
| Theorem II and §5, over a point | The heart is abelian of finite length. Simple objects give a basis for ordinary $K_0$, and filtrations characterize when the comparison maps are isomorphisms. | [Ordinary.lean](dgc-ktheory/CohesiveK/Ordinary.lean#L43) |
| Example 5.3 | The cubic algebra has ordinary Grothendieck group $\mathbb Z^2$. The unit sends $n$ to $(n,0)$ and augmentation sends $(a,b)$ to $a+b$. | [Cubic example and proof guide](dgc-ktheory/README.md) |

The point calculation assumes $A^0=\mathbb C$ and finite-dimensional $A^1$.
Higher forms can have arbitrary dimensions and degrees. For the category
$\mathcal F_A$ of flat connections and the homotopy category of cohesive
modules, Lean proves

$$
K_0(\mathcal F_A) \cong K_0(\mathsf{Ho}\,\mathcal P_A)
\cong \bigoplus_{[S]\text{ simple in }\mathcal F_A}\mathbb Z[S].
$$

The unit includes the class of the trivial line. Augmentation records the
underlying dimension. Either map is an isomorphism exactly when every
finite-dimensional flat connection has a filtration with trivial
one-dimensional quotients. [Comparison theorem](dgc-ktheory/CohesiveK/Ordinary.lean#L68)

### Verification

This snapshot contains 108 Lean modules. Seven commits in the source project
added 86 modules and 11,051 lines of Lean to the original calculation.
[Source revision 418d3ade](https://github.com/andyzengmath/singularfol/commit/418d3ade3136c62dc547a517da63430a5262e1e6)

| Check on the source snapshot | Result |
| --- | --- |
| Lean kernel replay | 3,229 constants accepted across 108 modules |
| Compiled axiom audit | 2,075 declarations, including 1,193 theorems |
| Axiom dependencies | `propext`, `Classical.choice`, `Quot.sound` |
| Standalone import checks | 52 examples passed, including one over $\mathrm{End}_{\mathbb C}(\mathbb C^2)$ |
| Source scan | Zero `sorry` or `admit` placeholders |

### Remaining formalization

- **Theorem I** requires the enhanced localization, compact generation, the identification of compact objects with perfect modules, and Blanc’s topological K-theory.
- **Theorem II** requires the general finite-dimensional semisimple base, removal of the finite-dimensional one-form assumption, and spectral dévissage giving the wedge of $KU$ spectra.
- **Theorem III** requires the geometric comparisons for the de Rham and Dolbeault algebras.

The manuscript and proof record are in the private source repository.
[Manuscript](https://github.com/andyzengmath/singularfol/blob/418d3ade3136c62dc547a517da63430a5262e1e6/dgc-ktheory/paper/cohesive-k-theory.tex) · [Research graph](https://github.com/andyzengmath/singularfol/blob/418d3ade3136c62dc547a517da63430a5262e1e6/dgc-ktheory/deep-think-transcripts/cohesive-topological-k/research-graph.json)

## License

The Lean code and the documentation in this repository are available under the
[Apache License 2.0](LICENSE). This license does not cover the papers which the
projects formalize. Mathlib and the other dependencies have their own licenses.
