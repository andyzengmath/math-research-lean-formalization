# Homotopy descent through shifted Banach completions for curved modules

This Lean 4 library proves the Hom comparison and same-level descent in the
December 21, 2026 manuscript. At any `j ≥ b + N`,
scalar extension on the Hom complexes has a continuous chain homotopy
inverse. Given a homotopy equivalence at that level, the proof constructs
one smooth equivalence whose two maps extend to the given homotopy classes.

The construction starts with the homogeneous seminorms, coefficient estimates
and smooth curved modules. It covers finite families of Banach fibers, graded
summands of finite free modules and mixed pairs. The threshold depends only
on the coefficient data.

## Results and verification

| Manuscript result | Lean declaration | Scope |
| --- | --- | --- |
| Theorem 2.3 | [`FormScale.Estimates.cornerComparison`](HomDescent/CornerDescent.lean) | Both continuous homotopies on the chosen Hom complexes |
| Corollary 2.4 | [`FormScale.Estimates.cornerDescent`](HomDescent/CornerDescent.lean) | Descent and recovery of both classes at the supplied level |
| Proposition 4.2 | [`Tower.Lifts.comparison`](HomDescent/Comparison.lean) | Banach towers with closed lifts, homotopies and smoothing data |
| Lemma 6.1 | [`FormScale.cohesiveOfSplit`](HomDescent/Cohesive.lean) | Closed curved splitting from a graded presentation |
| Proposition 9.1 | [`Jets.no_smoothing`](HomDescent/Jets.lean) | Finite-jet obstruction for every common base |

All 115 modules (16,881 lines of Lean) built on Lean and Mathlib 4.37.1
with warnings treated as errors. The transitive axiom check on 5,347
exported declarations found only `propext`, `Classical.choice` and
`Quot.sound`. A fresh kernel replay checked 5,505 safe declarations,
including private proofs. Lean's replay skips three compiler-generated
recursion helpers.

Lean also checked the comparison at `j = b + N` and a mixed pair consisting
of a free module and a cohesive module given by a graded inclusion and
retraction.

An independent M365 review found no defects in eleven checks of the
formalization against the manuscript. It traced the coefficient estimates,
tensor and generator constructions, full completed Hom spaces, strict
splittings, topologies and recovery of both homotopy classes.

## Build and inspect

Lean and Mathlib are pinned to 4.37.1. Run these commands from this directory.

```sh
lake exe cache get
lake --wfail build
```

Import [HomDescent](HomDescent.lean) to inspect the inputs, comparison and descent.

```lean
import HomDescent

open HomDescent

#print FormScale.Estimates
#check FormScale.Estimates.comparison
#check FormScale.Estimates.descent
#check FormScale.FreeObject.asSummand
#check FormScale.cohesiveOfSplit
#check FormScale.Estimates.cornerComparison
#check FormScale.Estimates.cornerDescent
#print axioms FormScale.Estimates.cornerComparison
#print axioms FormScale.Estimates.cornerDescent
#print axioms Tower.Lifts.comparison
#print axioms Jets.no_smoothing
```

## From seminorms to the Hom comparison

### Coefficients

[FormScale](HomDescent/FormScale.lean) records the smooth curved algebra's
continuous grade projections, support in `0,…,N` and increasing continuous
seminorms. The seminorm for grade `q` is evaluated after projection.
[Estimates](HomDescent/ScaleFamily.lean) requires that these seminorms
define the topology, together with the multiplication and differential
bounds, the smooth parametrix identity and bounds, and compatible smoothers
on the individual grade completions with the one-level loss estimate.

* [DenseReading](HomDescent/DenseReading.lean) completes a seminormed
  quotient and extends bounded linear and bilinear maps. The [grade
  isometry](HomDescent/ScaleTopology.lean) identifies the result with the
  completion of the corresponding homogeneous subspace.
* At relative level `n`, the absolute level is `j = b + N + n`. The
  form-`q` index is `j - q`. The [shifted algebra](HomDescent/ShiftedAlgebra.lean)
  carries the extended multiplication, differential, curvature and
  transitions. The finite product uses the maximum norm. The comparison
  permits noninjective completed transitions under the stated smoothing
  estimates.
* The [parametrix](HomDescent/ScaleParametrix.lean) and
  [smoothers](HomDescent/ScaleBlocks.lean) act at these indices.
  The form-`k` generator coefficient is read at index `j`. Multiplying
  it on [either side](HomDescent/ConnectionProducts.lean) of an input
  at relative level `n` gives a [lifted product](HomDescent/LiftedProducts.lean)
  at `n + k`. The projection identities follow by density in both factors.

### Smooth free modules

A [free object](HomDescent/ScaleFamily.lean) consists of a finite family of
integer-graded Banach fibers and a [smooth curved connection](HomDescent/ScaleModule.lean)
on the completed projective tensor. The input specifies the regular action
on pure tensors and the closed spans defining the grades. Lean extracts
the [homogeneous generator maps](HomDescent/GeneratorComponents.lean)
from this connection.

[Regrouping](HomDescent/Regroup.lean) identifies all generator blocks with
the map on the total fiber. The [signed tower](HomDescent/ScaleConnection.lean)
uses the same coefficient projection and balanced extensions at each
level. [Reconstruction](HomDescent/ScaleReconstruction.lean) realizes a
compatible tuple of target vectors and detects its degree. This yields the
[full smooth Hom](HomDescent/LimitRealization.lean) with the topology given
by all projected generator readings. `Estimates.change_eq` identifies
balanced scalar extension with evaluation. For two free modules use
[`Estimates.comparison` and `Estimates.descent`](HomDescent/FreeDescent.lean).

### Summands and mixed pairs

Use [`FreeObject.asSummand`](HomDescent/ScaleSummand.lean) for a free module.
For a cohesive module, give a finite graded free presentation
(`Curved.FiniteFree`) and a [continuous graded `A`-linear inclusion and
retraction](HomDescent/GradedSplit.lean). The kernel of the retraction
gives the complement. The [curved double](HomDescent/Double.lean) produces
a strict enlargement. The [finite tensor equivalence](HomDescent/FiniteTensor.lean)
and [transport of the connection](HomDescent/FiniteTransport.lean) put that
enlargement in free coordinates. [`FormScale.cohesiveOfSplit`](HomDescent/Cohesive.lean)
retains the original module and differential.

At each level, `Estimates.imageAt` realizes the completed summand as the
[closed image of the extended projector](HomDescent/SplitImage.lean).
Insertion and extraction give a [continuous cochain retraction](HomDescent/SplitFamily.lean)
and [commute with scalar extension](HomDescent/SplitExtension.lean). In
each degree, evaluation identifies the cochain subtype topology with the
induced topology on actual homogeneous maps. For fixed source and target
connections this topology is independent of the strict presentation, both
smoothly and at each level. A compatible tuple lies in the smooth corner
exactly when every coordinate lies in its level corner.
[Topology proofs](HomDescent/PresentationTopology.lean)

[`Estimates.cornerComparison` and `Estimates.cornerDescent`](HomDescent/CornerDescent.lean)
use the offset `j - (b + N)`, including zero. The same level works for
both ordered pairs and both endomorphism spaces. For a free object `P`
and a cohesive summand `R`, use `H.cornerDescent P.asSummand R j hj e`
with the bound `hj : b + N ≤ j` and the given completed equivalence `e`.

## Using existing tower data

* Given compatible closed lifts, their homotopies and smoothing operators,
  [`Tower.Lifts.comparison`](HomDescent/Comparison.lean) constructs a continuous
  chain homotopy inverse to evaluation and both continuous homotopies.
  It selects smoothing parameters in operator norm. At each coordinate the
  smooth homotopy is a finite sum plus a convergent series through the
  original evaluation. The construction allows kernels and nondense ranges.
* [`Shifted.comparisonFromGenerators`](HomDescent.lean) applies the tower
  theorem to bounded generator blocks at every `j ≥ b + N`. The
  [signed connection terms](HomDescent/FreeConnection.lean) and
  [form filtration](HomDescent/FormDegree.lean) give a nilpotence bound.
  [Normalization](HomDescent/Normalize.lean) produces the closed lifts.
* [`BalancedFamily.OperatorPair.comparison`](HomDescent.lean) uses a given
  operator presentation. The [smooth chart](HomDescent/SmoothChart.lean)
  and [level chart](HomDescent/LevelChart.lean) give cochain coordinates.
  [`FreePair.square`](HomDescent/OperatorPair.lean) identifies balanced
  extension with the tower coordinate, using density on source vectors.
  [`FreePair.corner`](HomDescent/InducedCorner.lean) transfers the
  comparison to strict splittings with the induced topologies.
* [`BalancedFamily.descentFromOperators`](HomDescent.lean) works with four
  presented pairs. Each may use its own tower with the common `b, N, j`
  and the chosen objectwise projections at that level.

## Signed connection terms

For each form degree `k`, the [component data](HomDescent/Components.lean)
give compatible generator maps and bounded coefficient products in both
orders. The product conditions describe their form degrees, their adjacent
transitions and their projections from level `n + k` to level `n`. The
[target splitting](HomDescent/TargetSplit.lean) follows from the Leibniz
rule on pure tensors.

On an input of cochain degree `d` and form degree `q`, the
[signed column](HomDescent/SignedAction.lean) is
`(-1)^q T - (-1)^d (-1)^(d k) S`, where `T` inserts the target connection
and `S` inserts the source connection. Lean proves the
[degree conditions](HomDescent/SignedDegree.lean) and
[compatibility](HomDescent/SignedCompatibility.lean) before assembling the
matrix. [`Component.generator`](HomDescent/GeneratorAction.lean) proves
its projected action on every homogeneous Hom input. The source calculation
holds the operator fixed and uses density in the source tensor.

## Balanced scalar extension

The [smooth tensor](HomDescent/Reconstruction.lean) is the closure of the
algebraic tensor in the product of its Banach levels. For compatible
dense coefficient projections whose norms define the topology,
[`DefiningProjections.lift`](HomDescent/SmoothLift.lean) extends jointly
continuous bilinear maps uniquely to complete Hausdorff targets defined
by seminorms. The tensor carrier uses the universe of the algebraic tensor.
The library also proves [smooth](HomDescent/SmoothGenerators.lean) and
[Banach](HomDescent/Generators.lean) generator restriction.

At one level, supply a continuous dense cdg projection, bounded multiplication
in Banach coordinates, the smooth free connection and its regular action
and grading. [`freeModel`](HomDescent/TensorBaseChange.lean) constructs
the vector projection, [completed action](HomDescent/RegularAction.lean)
and [induced connection](HomDescent/BalancedConnection.lean).
The [balanced universal property](HomDescent/BaseChange.lean) uses
Banach targets in a common universe. [`onImage`](HomDescent/ScalarSummand.lean)
extends a smooth graded idempotent and realizes the summand on its closed
image. The [canonical identification](HomDescent/BalancedEquiv.lean)
of two realizations preserves grades, action and differential.

In degree `n`, [scalar extension](HomDescent/GradedExtension.lean) sends
`α ⊗ x` to `(-1)^(n q) α ⊗ f(x)` for homogeneous `α` of degree `q`.
The graded pieces span total Hom, so evaluation on projected vectors
determines the whole linear map `BalancedFamily.change`. For a general
coordinate family, [`BalancedFamily.descent`](HomDescent/BalancedProjection.lean)
takes four analytic presentations and continuity of this map as inputs.
The operator-pair construction above proves continuity and builds the
four presentations. [`descentFour`](HomDescent/PairDescent.lean) restricts
the family to the two objects, including both endomorphism spaces.

## Scope and assumptions

Free objects and their coefficient algebra share a Lean
universe. The finite cohesive adapter uses `Type` and a complete Hausdorff
algebra with a topology defined by seminorms. A finite free presentation
uses a chosen homogeneous basis. The corner topology comparison fixes
the source and target connections. For two carriers of the same balanced
extension, [`BalancedConnectionData.gradedIso`](HomDescent/BalancedEquiv.lean)
identifies the realizations and intertwines their differentials.

Section 10 gives the final descent from `Pⱼ ≃ Rⱼ` to `P ≃ R`. Constructing
the cohesive model `R`, exhibiting the completed equivalence and proving
`M ≃ P` at the fiber semi-completion step belong to the broader perfectness
argument in Proposition 2.5.2.
[Antweiler and Block, v1](https://arxiv.org/abs/2610.01945v1)

## Examples

* [Fifth moment and Fourier modes](HomDescent/Examples.lean) give a unit
  vector in the kernel of a completion transition, compatible truncation
  smoothers, and the bound `‖id − down j ∘ T‖ ≥ 1` for every bounded
  lift `T` from weighted Fourier level `j` to level `j + 1`.
* [A nonclosed lift](HomDescent/Nonclosed.lean) has nonzero chain defect.
  The general correction sends it to zero.
* [Finite jets](HomDescent/Jets.lean) prove Proposition 9.1 for every common
  base, including zero. The transitions have finite rank and the error at
  `b + 2` is at least one. The file also checks the integration,
  differentiation, constant-term and product estimates in Corollary 9.2.

These examples use explicit sequence and operator models. Identifying
the Fourier spaces with functions on the circle and equipping all the
examples with their full graded algebra structures remain outside the library.

## Source

The manuscript and verification notes are in the private source repository.
[Manuscript](https://github.com/andyzengmath/singularfol/blob/36477619735db929ac9e199d24f1d9a7959720e5/noncomm/hom-descent-paper/hom-descent.tex) · [Lean revision](https://github.com/andyzengmath/singularfol/tree/36477619735db929ac9e199d24f1d9a7959720e5/noncomm/hom-descent-paper/lean) · [Verification record](https://github.com/andyzengmath/singularfol/blob/175def4470e04630dada6d3e4bcf11ccde413515/noncomm/hom-descent-paper/README.md#lean-formalization)
