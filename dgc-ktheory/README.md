# Topological K-theory of cohesive modules

This folder contains a partial Lean 4 formalization of Qingyun Zeng’s
*Topological K-theory of cohesive modules*. The two entry points are
[SecondKind.lean](CohesiveK/SecondKind.lean) for the ordinary localization
comparison and [Ordinary.lean](CohesiveK/Ordinary.lean) for the point calculation.

## Build and inspect the proofs

The project pins Lean 4.37.1 and Mathlib v4.37.1. With Git and elan installed,
run these commands in this directory.

```sh
lake exe cache get
lake --wfail build CohesiveK.SecondKind CohesiveK.Ordinary
```

To inspect the main statements in Lean, import the two entry points.

```lean
import CohesiveK.SecondKind
import CohesiveK.Ordinary

#check CohesiveK.Dga.projective_retract
#check CohesiveK.Dga.morita
#check CohesiveK.Dga.secondKindEquivalence
#check CohesiveK.Dga.regularImage
#check CohesiveK.point_ordinary
```

## Results by section

### §2. Cohesive modules and twisted modules

The proofs work over a field and allow a noncommutative degree-zero algebra.

- `Dga.projective_retract` extends finite projective coefficient frames to
  the dg algebra. A curvature correction on the complementary summand gives
  a finite free twist containing the original module as a closed summand.
  [Projective retract](CohesiveK/ProjectiveRetract.lean#L140)
- `Dga.morita` proves Proposition 2.3. Restriction along the inclusion of
  finite free twists induces an equivalence of derived categories of right
  dg modules. [Morita equivalence](CohesiveK/Morita.lean#L54)
- `Dga.secondKindEquivalence` proves the ordinary localization comparison
  used in Theorem I. The left adjoint evaluates at the rank-one free module.
  Its inverse tests Hom complexes from all finite free twists.
  `Dga.regularImage` tracks the rank-one representable through the composite
  equivalence. [Localization and representables](CohesiveK/SecondKind.lean#L65)

### §§4–5. Cohesive modules over a point

Assume $A^0=\mathbb C$ and $A^1$ is finite dimensional. Higher forms can
have arbitrary dimensions and degrees. The proofs cover the coefficient
test for homotopy equivalences, exact triangles, truncations, and the
signed Euler formula. [Coefficient complex and generators](CohesiveK/Paper.lean)

The heart of flat connections is abelian of finite length. The ordinary
part of Theorem II identifies its Grothendieck group with that of the
homotopy category of cohesive modules. Both groups are free abelian on
the simple flat connections. The unit and augmentation are isomorphisms
exactly when every flat connection has a filtration with trivial
one-dimensional quotients. [Heart and ordinary comparison](CohesiveK/Ordinary.lean#L43)

## Verification and remaining work

Seven commits added 86 modules and 11,051 lines of Lean to the original
calculation. The verified source snapshot contains 108 Lean modules.
[Source revision 418d3ade](https://github.com/andyzengmath/singularfol/commit/418d3ade3136c62dc547a517da63430a5262e1e6)

- Kernel replay accepted 3,229 constants.
- The compiled axiom audit covered 2,075 declarations, including 1,193 theorems.
  The only dependencies on axioms were `propext`, `Classical.choice`, and `Quot.sound`.
- All 52 standalone examples passed, including a noncommutative example
  over $\operatorname{End}_{\mathbb C}(\mathbb C^2)$.
- The source scan found zero `sorry` or `admit` placeholders.

The remaining steps for Theorem I include enhanced localization, compact
generation, the comparison with perfect modules, and Blanc’s topological
K-theory. Theorem II still requires the full semisimple case, arbitrary
one-forms, and spectral dévissage. The de Rham and Dolbeault comparisons
of Theorem III remain open in Lean. The private source repository records
the scope and evidence for each stage.
[Research graph](https://github.com/andyzengmath/singularfol/blob/418d3ade3136c62dc547a517da63430a5262e1e6/dgc-ktheory/deep-think-transcripts/cohesive-topological-k/research-graph.json)

## The cubic example

The two statements for this example over ℂ are in [CohesiveK.lean](CohesiveK.lean).
They concern the associative graded algebra $A=\mathbb{C}[x]/(x^3)$ with $|x|=1$
and $dx=-x^2$ from [Example 5.3](https://github.com/andyzengmath/singularfol/blob/418d3ade3136c62dc547a517da63430a5262e1e6/dgc-ktheory/paper/cohesive-k-theory.tex#L1030).

- `CohesiveK.cubic_example` proves that projection to the constants induces
  an isomorphism on cohomology and computes the exact Grothendieck group of
  flat connections.
- `CohesiveK.cubic_triangulated` proves that including flat connections in
  degree zero induces an isomorphism onto the group presented by all
  distinguished triangles of bounded cubic twists. It computes extension
  from the coefficient field and reduction along the augmentation.

With the two lines ordered by eigenvalue 0, 1, both calculations give

$$
\mathbb{Z} \xrightarrow{n\mapsto(n,0)} \mathbb{Z}^2 \xrightarrow{(a,b)\mapsto a+b} \mathbb{Z}.
$$

The second map has kernel generated by the nonzero difference $[L_1]-[L_0]$.
The middle group admits no additive isomorphism with the end group.

## Reading the proofs

The [cubic algebra](CohesiveK/Cubic.lean) is written in the basis $1,x,x^2$.
[Lines](CohesiveK/Lines.lean) derives the signed commutator and computes the
quotients of cycles by boundaries. [Representations](CohesiveK/Representations.lean)
identifies the flatness algebra $k[t]/(t^2-t)$ with $k\times k$ and proves the
classification of simple objects. The [heart calculation](CohesiveK/Heart.lean)
uses all short exact sequences with horizontal arrows. It constructs an inverse
to the map recording the two eigenspace dimensions on the
[free abelian relation quotient](CohesiveK/Presentation.lean).

[Twist](CohesiveK/Twist.lean) stores the total coefficient space, its finitely
supported ℤ-grading and three operators. The homogeneous pieces span. Applying
their projections to a sum of homogeneous vectors separates the summands.
With $S$ the grading sign, the differential on coefficient vectors is

$$
D(v)=\delta v+S(Xv)x+(Yv)x^2,\qquad \delta Y+Y\delta=X-X^2.
$$

The operator $X$ can fail to be idempotent on the coefficient space.
[NormalForm](CohesiveK/NormalForm.lean) recovers these data from any flat
ℤ-connection on a given graded carrier. The carrier may initially have
$\delta=X=Y=0$. The total differential still acts on the forms.
[Generation](CohesiveK/Generation.lean) removes bottom-degree
cycles, or a contractible pair if those cycles vanish. This gives an induction
on total dimension. [Trace](CohesiveK/Trace.lean) and
[Inclusion](CohesiveK/Inclusion.lean) use the traces of $S$ and $SX$ to
prove independence in characteristic zero and recover the coefficient Euler
characteristic.

[Triangle](CohesiveK/Triangle.lean) presents the ordinary triangulated
Grothendieck group directly on representatives. A triangle $B'\to B\to B''$ uses
a cone of a closed map $B''[-1]\to B'$, allowing homotopy-equivalent choices at
all three vertices. [Cone](CohesiveK/Cone.lean) and
[ConeConstruction](CohesiveK/ConeConstruction.lean) allow all form components
in the off-diagonal entry. [Contraction](CohesiveK/Contraction.lean) and
[Homotopy](CohesiveK/Homotopy.lean) verify the null objects and invariance
under change of representatives. The isomorphism `Twist.stalkEquiv` uses
this triangle presentation.

[Coefficients](CohesiveK/Coefficients.lean) presents the ordinary point group
using bounded complexes, short exact sequences and acyclic complexes. It proves
that Euler characteristic is an isomorphism to ℤ. The two maps on
Grothendieck groups come from extending scalars with zero positive-form
operators and taking the coefficient complex. The coefficient
line extends to the regular module with its differential.

## Passage to topological K-theory

[Comparison](CohesiveK/Comparison.lean) proves the group argument from compatible
simple bases in Theorem II and the degree-zero criterion of Corollary 5.1.
For a direct sum indexed by a pointed set with distinguished weight one,
each comparison is bijective exactly when the index set is a singleton.
[Maps](CohesiveK/Maps.lean) contains
`CohesiveK.Cubic.Flat.transport`. Given an isomorphism from the exact heart
group and compatibility on the unit and underlying dimensions, this theorem
transfers the two formulas and their obstructions to the target group.

Applying it to Blanc's theory uses the scalar lemma and Theorem II of the
manuscript. The spectral realization and geometric comparisons remain open
in Lean. [Manuscript](https://github.com/andyzengmath/singularfol/blob/418d3ade3136c62dc547a517da63430a5262e1e6/dgc-ktheory/paper/cohesive-k-theory.tex)
