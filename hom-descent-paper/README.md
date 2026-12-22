# Homotopy descent through shifted Banach completions for curved modules

This Lean 4 library formalizes the central comparison and descent arguments
of the December 21, 2026 manuscript. For a realized pair of curved modules
and any level `j ≥ b + N`, it constructs a continuous chain homotopy inverse
to extension of scalars and both homotopies. A supplied equivalence at that
level descends to **one smooth equivalence** whose two maps recover the
supplied homotopy classes.

The main proofs use explicit coefficient, generator and module data.
The [remaining constructions](#remaining-constructions) concern the passage
from Assumption 2.1 and Definition 2.2 to these data. The application to
Proposition 2.5.2 of [Antweiler and Block, v1](https://arxiv.org/abs/2610.01945v1)
takes the cohesive model and the completed equivalence as inputs.

## Results and verification

| Manuscript result | Lean declaration | Scope |
| --- | --- | --- |
| Proposition 4.2 | [`Tower.Lifts.comparison`](HomDescent/Comparison.lean) | Graded Banach towers, including noninjective transitions |
| Theorem 2.3 | [`BalancedFamily.OperatorPair.comparison`](HomDescent.lean) | Hom comparison in realized operator coordinates |
| Corollary 2.4 | [`BalancedFamily.descentFromOperators`](HomDescent.lean) | Descent at the supplied level for the four Hom pairs |
| Proposition 9.1 | [`Jets.no_smoothing`](HomDescent/Jets.lean) | Finite-jet obstruction for every common base |

All 72 modules (11,187 lines of Lean) built with warnings treated as errors.
The source contains no `sorry`, `admit` or custom axiom. The transitive
axiom check over 3,725 exported declarations found only `propext`,
`Classical.choice` and `Quot.sound`. A separate kernel replay checked 3,838
safe declarations, including private proofs. Lean's replay skips three
compiler-generated recursion helpers.

An independent M365 source review found no defects in its six checks of
total operators, smooth and completed cochain coordinates, the scalar
extension squares, induced Hom corners and the two conclusions under their
stated realization hypotheses.

## Build and inspect

Lean and Mathlib are pinned to version 4.37.1. From this directory run

```sh
lake exe cache get
lake --wfail build
```

The first command downloads the Mathlib cache. Import
[HomDescent](HomDescent.lean) to use the library. For example, the following
commands display the statements and their axiom dependencies.

```lean
import HomDescent

open HomDescent

#check Tower.Lifts.comparison
#check Shifted.comparisonFromGenerators
#check BalancedFamily.OperatorPair.comparison
#check BalancedFamily.descentFromOperators
#print axioms Tower.Lifts.comparison
#print axioms Shifted.comparisonFromGenerators
#print axioms BalancedFamily.OperatorPair.comparison
#print axioms BalancedFamily.descentFromOperators
#print axioms Jets.no_smoothing
```

## Main results

* [`Tower.Lifts.comparison`](HomDescent/Comparison.lean) proves Proposition 4.2.
  It constructs a continuous inverse and two continuous homotopies for
  evaluation at every level of a Banach tower. The proof selects the smoothing
  parameters in operator norm. At each coordinate the smooth homotopy is a
  finite sum plus a convergent series through the original evaluation. The
  construction allows kernels and nondense ranges.
* [`Shifted.comparisonFromGenerators`](HomDescent.lean) applies the construction to
  all bounded generator blocks at any `j ≥ b + N`. Relative level zero is
  `b + N`. The proof identifies each form-`q` index with `j - q`. The finite
  product carries the maximum norm, equivalent to the sum norm in the paper.
* [`BalancedFamily.OperatorPair.comparison`](HomDescent.lean) proves
  Theorem 2.3 for a pair realized in generator coordinates. It constructs
  the analytic presentation and comparison for balanced extension from
  the signed tower and module data.
* [`BalancedFamily.descentFromOperators`](HomDescent.lean) proves
  Corollary 2.4 from four such pairs and a supplied completed equivalence.
  The two homotopies recover the original classes by extending the maps
  of one smooth equivalence. The argument uses the four selected pairs
  and their ambient generator presentations.

## Identifying balanced extension with tower evaluation

For a free pair, [`VectorTower`](HomDescent/VectorTower.lean) takes the
objectwise balanced extensions into the source and target at each level.
It projects each smooth operator's generator values, then proves that
the resulting block acts by the same extension on every projected vector.

* The [smooth chart](HomDescent/SmoothChart.lean) reconstructs a map
  from compatible blocks. It uses a free smooth source, a graded
  realization of the smooth target by compatible vectors, and the
  topology induced by all block readings. The finite set of degrees
  [spans the full limit](HomDescent/CochainChart.lean).
* The [level chart](HomDescent/LevelChart.lean) uses the chosen algebra
  and module identifications, with the topology induced by the level
  block reading. Conjugating the actual graded maps gives the Banach
  block coordinates.
* [`FreePair.square`](HomDescent/OperatorPair.lean) identifies extension
  with evaluation at the prescribed offset. Density on source vectors
  suffices. For a free pair, `asOperatorPair` uses the identity splittings.
* [`FreePair.corner`](HomDescent/InducedCorner.lean) takes two strict
  module splittings and the Hom topologies induced by insertion. It
  derives continuity of extraction by projecting the ambient operator
  in the [smooth](HomDescent/SmoothCorner.lean) and
  [completed](HomDescent/LevelCorner.lean) generator coordinates.
  The two naturality squares then follow from the module splittings.

The construction requires one set of balanced models for the objects at
the chosen level. The four pairs may use different towers. The common
`b, N, j` fix the same offset, and each free chart must match the chosen
coefficient and vector projections there.

## Inputs and scope

[`Shifted.presentation`](HomDescent.lean) builds the input to the comparison
from the following data.

* [Shifted coefficient spaces](HomDescent/Shifted.lean), projective tensors,
  and compatible coefficient smoothers satisfying the one-level loss estimate.
* [Module coordinates](HomDescent/ModuleLevels.lean) at each Banach level
  and degree, with natural evaluation on projected vectors. Density here
  concerns vectors in the source module. The proof derives the differential
  and its square-zero identity from the two curved connections.
* [Total generator coordinates](HomDescent/TensorAction.lean), the shifted
  [coefficient parametrix](HomDescent/Coefficient.lean), and the
  [connection terms](HomDescent/Connection.lean). The constructor
  [`FreeConnection.terms`](HomDescent/FreeConnection.lean) supplies these
  terms from the two connections on generators. Lean proves the
  [nilpotence bound](HomDescent/FormDegree.lean), and constructs the
  [inverse and closed lifts](HomDescent/Normalize.lean).
* Smooth and completed retractions commuting with projection in both
  directions. [Summand coordinates](HomDescent/Summands.lean) derive these
  squares from compatible module splittings and continuous coordinate maps.
  Descent uses the identification of homogeneous cochains with actual
  module maps.
  [Hom coordinates](HomDescent/Realization.lean) transport the composition
  laws and [module projection](HomDescent/Naturality.lean) preserves them.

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

## Remaining constructions

The remaining step from Assumption 2.1 and Definition 2.2 is to construct
the shifted cdg-algebras and both orders of lifted coefficient products
with their projection squares from the seminorms. The signed tower still
uses the levelwise generator identifications, regrouping, coefficient
parametrix and action data. The smooth target vector model, finite
grading, topology of the generator readings and compatibility of the
selected level with the tower must be realized for the given modules.
For cohesive modules one must assemble the
[strict enlargement](HomDescent/Double.lean) with continuous coordinate
splittings at every level and prove independence of the corner topology.

## Examples

* [Fifth moment and Fourier modes](HomDescent/Examples.lean) give a unit
  vector in the kernel of a completion transition, compatible truncation
  smoothers, and an operator-norm distance of at least one from the identity
  for maps factoring through the next weighted Fourier level.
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
[Manuscript](https://github.com/andyzengmath/singularfol/blob/3f027b30ab09ca093f41662b531a1e52691325d8/noncomm/hom-descent-paper/hom-descent.tex) · [Lean revision](https://github.com/andyzengmath/singularfol/tree/a3c37cc6daa7d32ac833837f9fba3ab642261350/noncomm/hom-descent-paper/lean) · [Verification record](https://github.com/andyzengmath/singularfol/blob/3f027b30ab09ca093f41662b531a1e52691325d8/noncomm/hom-descent-paper/README.md#lean-formalization)
