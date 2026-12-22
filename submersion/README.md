# Smooth submersions, flatness and factorization in Lean 4

For the coordinate projection $\mathbb R^{m+r}\to\mathbb R^m$ with $r\geq 1$,
the pullback on rings of real smooth functions is flat exactly when $m\leq 1$.
The same criterion holds for the rings of smooth germs at the origin.
The proofs use ordinary algebraic tensor products.

## Results and verification

This library formalizes the main results of four papers by Qingyun Zeng.
The declarations below are in the `Submersion` namespace.

| Paper | Results checked in Lean | Entry points |
| --- | --- | --- |
| [Nonflatness of the planar coordinate projection](https://arxiv.org/abs/2612.35466) | A two-generated ideal detects nonflatness for global functions, point germs and germs along the whole fiber. | [Planar.planar_projection](Submersion/Planar.lean#L81), [Obstruction.tensor](Submersion/Relations.lean#L97), [Division.principal_injective](Submersion/Division/Projection.lean#L71) |
| [Nonflatness of Smooth Submersions in Target Dimension at Least Three](https://arxiv.org/abs/2612.02522) | For a smooth submersion with nonempty source, positive-dimensional fibers and base dimension at least three, pullback is nonflat globally and on germs. A four-generated ideal gives nonzero first Tor. Lean also checks parameterized flat division. | [PowerIdeal.Graded.extended_tor](Submersion/PowerIdeal/Graded/Higher.lean#L83), [Division.parameterized](Submersion/Division/Parameterized.lean#L57), [Mfld.submersion_tor](Submersion/Nonflatness.lean#L62) |
| [Smooth sums of squares and rank-one matrix curves](https://hexagonmath.org/2612.05692v1) | Every nonnegative smooth function on an open interval is a sum of four smooth squares. Smooth rank-one matrix curves flat at zero have rapidly decaying first-order factors. For positive rank-one Hilbert–Schmidt curves with C⁶ regularity, smoothness off zero and rapid decay, two C² columns suffice. | [Factorization.Bony.four_squares](Submersion/Factorization/Bony/Theorems.lean#L87), [Factorization.Lift.rapid_vectors](Submersion/Factorization/Lift/Euclidean.lean#L81), [Factorization.Positive.hilbert_schmidt](Submersion/Factorization/Positive/Hilbert.lean#L32) |
| [Ordinary flatness of smooth interval projections](https://hexagonmath.org/2612.05748v1) | Interval and germ flatness, finite relations for the whole parameter set, quantitative smooth and rational factors, and the dimension threshold. | [Interval.interval_flatness](Submersion/Interval/Theorems.lean#L41), [Interval.finite_relation_lifting](Submersion/Interval/Theorems.lean#L37), [Interval.smooth_image_factors](Submersion/Interval/Theorems.lean#L27), [Interval.Fractions.rational_interval](Submersion/Interval/Fractions/FieldRank.lean#L87), [Interval.euclidean_threshold](Submersion/Interval/Theorems.lean#L54) |

| Check | Result |
| --- | --- |
| Build | All 419 modules built with Lean 4.37.1 and Mathlib v4.37.1, spanning 41,632 lines of Lean. |
| Kernel replay | Lean checked 6,126 distinct declarations over the external imports, including every theorem and private proof. |
| Axiom audit | The only axioms found across 6,141 compiled entries were `propext`, `Classical.choice` and `Quot.sound`. |
| Source scan | The library contains zero `sorry` or `admit` placeholders and declares no new axioms. |

Five compiled entries repeat declarations with identical types and values.
Lean’s kernel replay skips ten compiler-generated recursion helpers.
These account for the difference between the audit and replay counts.

### Scope of the proofs

Several arguments differ from the manuscripts. The interval proof establishes
the real rational factorization theorem by direct estimates, including the
degree bounds and equality of images at rank drops. The intermediate
valuation-ring lemmas, the valued factorization theorem and the ultraproduct
transfer remain outside the formalization.

OpenAI Codex wrote the Lean proofs and compared the theorem statements with
the manuscripts. The verification counts come from the source snapshot
`ee4afa3f`. An incomplete Microsoft 365 Copilot review of the correspondence
with the manuscripts was excluded.

## Build and inspect

With Git and [elan](https://github.com/leanprover/elan) installed, run these
commands from this directory. The toolchain and dependency manifest pin the
versions used for verification.

```sh
lake exe cache get
lake build
```

[Submersion.lean](Submersion.lean) imports all four developments. To inspect
the statements and the axioms used by the dimension threshold, put this in a
Lean file in this directory.

```lean
import Submersion

#check Submersion.Planar.planar_projection
#check Submersion.Mfld.submersion_tor
#check Submersion.Factorization.Bony.four_squares
#check Submersion.Interval.interval_flatness
#check Submersion.Interval.euclidean_threshold
#print axioms Submersion.Interval.euclidean_threshold
```

## Planar coordinate projection

[Theorem 1](https://arxiv.org/abs/2612.35466) uses a two-generated ideal.
[Planar.lean](Submersion/Planar.lean) has the three results in
`Submersion.Planar.planar_projection` and the flatness conclusions in
`Submersion.Planar.nonflat`. The base is `ℝ × ℝ` and the source is
`(ℝ × ℝ) × ℝ`. The same pair of smooth maps gives the row and column in all
three cases.

* [Smooth.lean](Submersion/Smooth.lean) realizes point germs with the
  neighborhood filter. The whole-fiber filter pulls back the base filter
  by the first projection. The cutoff in `extend_near` works over an
  entire base neighborhood, including when the fiber is noncompact.
* [Relations.lean](Submersion/Relations.lean) defines `rowTensor` as the
  sum of the chosen ideal generators tensored with the column entries.
  `rowTensor_eq_zero_iff` identifies its vanishing with a single finite
  syzygy presentation. Applying `Obstruction.tensor` to any of the three
  results gives a nonzero class killed by `multiply`.
* [Layers.lean](Submersion/Planar/Layers.lean) and
  [Series.lean](Submersion/Planar/Series.lean) construct nested sets of
  arbitrarily large finite depth and smooth sums with simultaneous weights.
  [Model.lean](Submersion/Planar/Model.lean) realizes all depths directly in
  one row. On the open test set of order `k`, a syzygy satisfies
  `t ^ k * u = δ k z * v` near zero, with `δ k z ≠ 0`.
* [Frames.lean](Submersion/Planar/Frames.lean) takes the leading normal
  derivative on each stratum. Openness of linear independence lets the proof
  retain the higher columns and adjoin one new column at each step. A frame
  of width `N` would yield `N + 1` independent vectors in `Fin N → ℝ`.

The argument uses a single infinite family of strata in place of the paper’s
rescaled finite blocks. [Projection.lean](Submersion/Division/Projection.lean)
proves the sharpness of the global generator count. Multiplication is
injective for every principal ideal. [Tor.lean](Submersion/Tor.lean)
gives the derived `Tor₁` consequence.

## Higher-dimensional nonflatness

[Nonflatness.lean](Submersion/Nonflatness.lean) gives
`Submersion.euclidean_nonflatness` and `Submersion.Mfld.submersion_tor`
for [Theorem I and Corollary 7.7](https://arxiv.org/abs/2612.02522).
The global and stalk conclusions hold from base dimension two on.
The manifold hypothesis is mathlib's `Manifold.IsSubmersion` in smooth
charts modeled on finite-dimensional real normed spaces without boundary.

* [Euclidean.lean](Submersion/Euclidean.lean) uses split inclusions of a plane
  and a line. [Manifold.lean](Submersion/Manifold.lean) implements centered
  chart isomorphisms of smooth germs. [Higher.lean](Submersion/Higher.lean)
  proves the commuting square at each point. [Stalk.lean](Submersion/Stalk.lean)
  multiplies the source column by a cutoff to globalize the same obstruction.
* [Resolution.lean](Submersion/Resolution.lean) compares a projective
  presentation of the quotient with the standard quotient map.
  [Tor.lean](Submersion/Tor.lean) proves `Submersion.Obstruction.tor` for
  the first left derived tensor object. Mathlib names the functor derived in
  the first variable `CategoryTheory.Tor'`. This gives nonzero Tor for the
  planar witnesses as well.
* [Evaluation.lean](Submersion/Evaluation.lean) splits the scalar-extension
  unit on every module and produces one nonzero ideal tensor that all
  fiber evaluations annihilate.

Theorem I has two proofs. The first presents the two-generator ideal by
`a, b, a + b, a - b`. The second uses the paper’s specified four generators
in the namespace `Submersion.PowerIdeal`. Both proofs are unconditional.

* [Row.lean](Submersion/PowerIdeal/Row.lean) gives the normal form
  `X^N, Y^N, Z^N, (X+Y+Z)^N` around every center, with N = n + 2.
  [Distance.lean](Submersion/PowerIdeal/Distance.lean) proves the
  compactwise Łojasiewicz inequality and failure of every fixed real
  exponent across the centers.
* [Membership.lean](Submersion/PowerIdeal/Membership.lean) identifies
  membership with membership in all the polynomial germ ideals.
  [Hadamard.lean](Submersion/PowerIdeal/Hadamard.lean) divides by the
  first three powers and preserves flatness of the coefficients.
  [Closed.lean](Submersion/PowerIdeal/Closed.lean) proves `closed_ideal`
  and the finite-jet test. The topology is induced by the maps to the
  compact-open spaces of all Fréchet derivatives.
* [Lefschetz.lean](Submersion/PowerIdeal/Graded/Lefschetz.lean) proves
  the injective and surjective ranges and the critical kernel dimension N.
  [Injective.lean](Submersion/PowerIdeal/Graded/Injective.lean) commutes
  the lowering map through powers of the raising map on coefficient arrays.
  [Taylor.lean](Submersion/PowerIdeal/Graded/Taylor.lean) proves that the
  actual normalized Taylor coefficients transform by these shifts.
  [Syzygies.lean](Submersion/PowerIdeal/Graded/Syzygies.lean) gives
  homogeneous polynomial lifts. [Detection.lean](Submersion/PowerIdeal/Graded/Detection.lean)
  proves the lower-jet vanishing and the scalar action on the detected jet.
* [Envelope.lean](Submersion/PowerIdeal/Envelope.lean) lifts local
  syzygies to compactly supported ones. [Interpolation.lean](Submersion/PowerIdeal/Interpolation.lean)
  combines them using disjoint scalar bumps. [Witness.lean](Submersion/PowerIdeal/Witness.lean)
  deduces a nonzero ideal tensor annihilated by every fiber evaluation
  and nonzero Tor for this ideal from the local syzygy lower bound `Lower`.
  [Lower.lean](Submersion/PowerIdeal/Graded/Lower.lean) proves that bound,
  `Graded.tensor_witness` and `Graded.closed_nonflat`.
  [Higher.lean](Submersion/PowerIdeal/Graded/Higher.lean) proves
  `Graded.extended_tor` for the pullback along the first three coordinates
  in every dimension of Theorem I.

The parameterized division theorem and its extension to every finite
base dimension are unconditional. The namespace `Submersion.Division`
uses vanishing of all joint Fréchet derivatives for flatness along a set.

* [Parameterized.lean](Submersion/Division/Parameterized.lean) proves
  `parameterized` and `all_powers`. The nonnegative divisor depends on the
  base alone and vanishes exactly on the given closed set. Every natural
  power divides the same input with a jointly smooth flat quotient.
  [Local.lean](Submersion/Division/Local.lean) gives one product
  neighborhood for local data, including finite vectors of functions.
* [Cutoffs.lean](Submersion/Division/Cutoffs.lean) smooths distance
  superlevel sets by convolution with a fixed kernel after rescaling.
  [Divisor.lean](Submersion/Division/Divisor.lean) sums weighted cutoffs.
  [Diagonal.lean](Submersion/Division/Diagonal.lean) chooses the weights
  using compact Taylor estimates on expanding joint balls.
  [Quotient.lean](Submersion/Division/Quotient.lean) differentiates the
  quotients through the entire zero set.
* [Bounds.lean](Submersion/Division/Distance/Bounds.lean) proves
  `Distance.regularized_distance` for every nonempty closed set.
  [Scales.lean](Submersion/Division/Distance/Scales.lean) glues the
  cutoff formulas by equality on overlapping open sets. The result
  lies between the distance d and a fixed multiple of d. Its derivative
  of order k off the set has Fréchet norm bounded by a constant times
  d to the power 1 − k.
* [Projection.lean](Submersion/Division/Projection.lean) proves
  `principal_kernel` and `principal_injective` for the ordinary smooth
  rings. [Principal.lean](Submersion/Division/Principal.lean) gives the
  algebraic argument for arbitrary ring homomorphisms satisfying the
  one-term annihilator condition.

The namespace `Submersion.Formal` treats the base at zero in `Coord d`
and the fiber at zero in a finite-dimensional real normed space.

* [BaseFlat.lean](Submersion/Formal/BaseFlat.lean) proves flatness,
  idempotence and nonpurity of the base-flat ideal and injectivity of
  the map from its tensor product to the joint ring. [Ideal.lean](Submersion/Formal/Ideal.lean)
  obtains one divisor regular in both rings.
* [Vanishing.lean](Submersion/Formal/Homology/Vanishing.lean) proves
  `Homology.formal_tor` and `Homology.quotient_tor` in all positive
  degrees. The first argument of `Tor'` can be any module annihilated by
  the base-flat ideal. [Reduction.lean](Submersion/Formal/Homology/Reduction.lean)
  proves exactness after reducing a projective resolution modulo the
  ideal. [Cycles.lean](Submersion/Formal/Homology/Cycles.lean) lifts
  boundaries using quotient flatness, a common regular divisor and a
  chain homotopy for multiplication by that divisor.
* [Flat.lean](Submersion/Formal/Flat.lean) proves `vector_series_flat`
  over any field for finitely many variables. [Coefficients.lean](Submersion/Formal/Coefficients.lean)
  uses a linear projection onto the admissible coefficient space.
  [Parameters.lean](Submersion/Formal/Parameters.lean) proves
  `parameter_lift` on the original parameter set.
* [Taylor.lean](Submersion/Formal/Taylor.lean) defines normalized
  multivariate Taylor series and proves multiplicativity.
  [Vanishing.lean](Submersion/Formal/Vanishing.lean) checks mixed derivatives
  along the base-zero slice. [Kernel.lean](Submersion/Formal/Kernel.lean)
  identifies the kernel with the extended ideal. [Borel.lean](Submersion/Formal/Borel.lean)
  proves simultaneous realization on a common neighborhood.
* [Quotient.lean](Submersion/Formal/Quotient.lean) proves the ring
  isomorphisms `baseEquiv` and `uniformEquiv` and the theorem
  `quotient_faithfully_flat`. [Colimit.lean](Submersion/Formal/Colimit.lean)
  verifies the universal property with the actual restriction maps.
  [Example.lean](Submersion/Formal/Example.lean) exhibits a nonzero
  quotient class with every coefficient germ zero.
* [Removal.lean](Submersion/Formal/Removal.lean) proves `exact_formal_removal`
  with a minimal list of generators of the Taylor image of the exact base
  relations. [Product.lean](Submersion/Formal/Product.lean) gives all the
  identities and flatness of the remainder on one product neighborhood.
* [Planar.lean](Submersion/Formal/Generators/Planar.lean) proves
  `Generators.planar`. The Taylor image in the plane is finite free.
  Its rank equals `count a` and is at most the row length.
  [Saturation.lean](Submersion/Formal/Generators/Saturation.lean)
  corrects the smooth lifts using a common regular divisor.
  [Kernel.lean](Submersion/Formal/Generators/Kernel.lean) uses Nakayama's
  lemma to show that the kernel of a minimal presentation is zero.
* [Higher.lean](Submersion/Formal/Generators/Higher.lean) proves
  `Generators.unbounded` in every dimension at least three, with rows
  of length four. [Detection.lean](Submersion/Formal/Generators/Detection.lean)
  shows that the jets of any formal generating family span the critical
  kernel of dimension N in the power model.

The comparison results in the namespace `Submersion.Compression` use
`Through` for factorizations with a specified number of columns.

* [Damping.lean](Submersion/Compression/Damping.lean) proves
  `positive_damping` for Banach-valued functions on bounded open sets.
  [Encoding.lean](Submersion/Compression/Encoding.lean) applies it to
  two bounded unions of disjoint boxes, one for the row and one for
  the relation.
* [Extraction.lean](Submersion/Compression/Extraction.lean) proves
  `compress`. One flat germ encodes the entire sequence. Each finite
  factorization of that germ gives global factorizations of the same
  width for every sufficiently late input. The joint column has every
  mixed derivative zero on the full fiber over zero.
* [Comparison.lean](Submersion/Compression/Comparison.lean) proves
  `global_germ`, including independence of the positive fiber dimension.
  The interval theorem gives the explicit width `Interval.width q` in
  every flat case, uniformly in the fiber, row and relation.

[Retraction.lean](Submersion/Graph/Retraction.lean) proves
`Submersion.Graph.graph_retract` for smooth submersions between
finite-dimensional normed real spaces. Restriction to the graph has
a section linear over the smooth functions on the target.
[Charts.lean](Submersion/Graph/Charts.lean) keeps the fiber coordinate
fixed in each submersion chart. [Weights.lean](Submersion/Graph/Weights.lean)
combines the resulting extensions using a single smooth partition of
unity on the closed graph. [Reduction.lean](Submersion/Graph/Reduction.lean)
proves `Graph.one_fiber`, the equivalence for all Euclidean submersions
with a fixed target, and the fixed-width transfer `Graph.submersion_width`.

[Retractions.lean](Submersion/Fiber/Retractions.lean) proves
`Submersion.Fiber.fiber_retractions` in both directions for any finite
positive fiber dimension. [Summand.lean](Submersion/Graph/Summand.lean)
proves `Graph.Summand.transfer` for the same base columns and width.

* [Index.lean](Submersion/Fiber/Index.lean) pairs two integer frequencies
  by a polynomially bounded bijection. [Parameters.lean](Submersion/Fiber/Parameters.lean)
  differentiates the coefficient integral in every base direction.
  [Analysis.lean](Submersion/Fiber/Analysis.lean) checks rapid decay
  of every derivative on compact parameter sets.
* [Synthesis.lean](Submersion/Fiber/Synthesis.lean) proves joint
  smoothness of the single and double series.
  [Reconstruction.lean](Submersion/Fiber/Reconstruction.lean) proves
  exact inversion on the square. [Linearity.lean](Submersion/Fiber/Linearity.lean)
  checks the scalar action through both operations.
* [Slots.lean](Submersion/Fiber/Slots.lean) stores the real and imaginary
  coordinates on disjoint translated intervals. [Fold.lean](Submersion/Fiber/Fold.lean)
  gives matching endpoint germs for arbitrary line data.
  [Plane.lean](Submersion/Fiber/Plane.lean) combines the decoded balls
  using a fixed partition of unity. Merging two coordinates at a time
  gives the stated maps for every fiber dimension.

## Smooth sums of squares and rank-one curves

The namespace `Submersion.Factorization` follows
[the factorization paper](https://hexagonmath.org/2612.05692v1).
Theorems I, II and III are unconditional.

* [Theorems.lean](Submersion/Factorization/Bony/Theorems.lean) proves
  `Bony.four_squares` on open intervals. The same file proves
  `Bony.finite_pairs`, the compact smooth case of the cited two-square
  theorem. Each finite order admits a pair of real factors. A single
  smooth four-tuple then follows from [Four.lean](Submersion/Factorization/Density/Four.lean)
  and [Damping.lean](Submersion/Factorization/Damping.lean).
  [Squares.lean](Submersion/Factorization/Squares.lean) proves the flat-zero
  clause for every finite sum of smooth squares and gives unconditional
  decompositions for positive functions and functions with smooth roots.
* [Roots.lean](Submersion/Factorization/Bony/Roots.lean) pairs the real
  roots of the nonnegative monic factor. [Local.lean](Submersion/Factorization/Bony/Local.lean)
  combines the polynomial lift with the square root of the smooth unit.
  [Atlas.lean](Submersion/Factorization/Bony/Atlas.lean) and
  [Packing.lean](Submersion/Factorization/Bony/Packing.lean) choose
  separated transition centers with a uniform lower bound after rescaling.
  [Rotation.lean](Submersion/Factorization/Bony/Rotation.lean) turns each
  complex lift to the positive real direction near the center.
  [Glue.lean](Submersion/Factorization/Bony/Glue.lean) pastes these lifts
  with their derivative estimates. [Extension.lean](Submersion/Factorization/Bony/Extension.lean)
  extends the pair through every zero of the finite jet.
* [Deflate.lean](Submersion/Factorization/Density/Deflate.lean) removes a
  common polynomial from both components. The derivative loss is bounded
  by the largest multiplicity. [Approx.lean](Submersion/Factorization/Density/Approx.lean)
  smooths the pair by convolution, restores its norm exactly and proves
  uniform approximation through the requested derivative order.
  [Selection.lean](Submersion/Factorization/Density/Selection.lean) chooses
  radii for successive finite-jet zero sets. [Partition.lean](Submersion/Factorization/Density/Partition.lean)
  controls the overlap, and [Terms.lean](Submersion/Factorization/Density/Terms.lean)
  proves the estimates for the smooth series.
* [Isolated.lean](Submersion/Factorization/ScalarAux/Isolated.lean)
  proves `ScalarAux.isolated_upgrade` on the original interval for every
  positive input width. With one component, [Signs.lean](Submersion/Factorization/ScalarAux/Signs.lean)
  handles sign changes at the flat zero. For larger widths the same
  conclusion follows by padding the four squares with zeros.
* [Density.lean](Submersion/Factorization/ScalarAux/Density.lean) proves
  `ScalarAux.finite_zero_density` at the given order `m`, including zero,
  using the complex plane for the two real components. The bound controls
  the sum of the derivative suprema. [Matching.lean](Submersion/Factorization/ScalarAux/Matching.lean)
  matches the available jet with an exact smooth factor.
  [Bridge.lean](Submersion/Factorization/ScalarAux/Bridge.lean) and
  [Transport.lean](Submersion/Factorization/ScalarAux/Transport.lean) join
  it to the original pair at each zero using a reparametrization and a
  unit complex rotation. [Collar.lean](Submersion/Factorization/ScalarAux/Collar.lean)
  fixes these germs during convolution. [Components.lean](Submersion/Factorization/ScalarAux/Components.lean)
  verifies the two-real-component interface `ExactDensity` from
  [Scalar.lean](Submersion/Factorization/Scalar.lean).
* [Gaps.lean](Submersion/Factorization/Gaps.lean) constructs the regularized
  distance to the full flat set. [Weighted.lean](Submersion/Factorization/Weighted.lean)
  and [Cutoffs.lean](Submersion/Factorization/Cutoffs.lean) bound the rescaled
  derivatives. [FiniteJets.lean](Submersion/Factorization/FiniteJets.lean)
  uses one extra vanishing derivative to select the radii.
  [Shells.lean](Submersion/Factorization/Shells.lean) and
  [Gluing.lean](Submersion/Factorization/Gluing.lean) prove the parity
  identity and convergence through every derivative order.
* [Denominator.lean](Submersion/Factorization/Denominator.lean) proves
  `slow_denominator`, also used in the nonflatness paper.
  [Division.lean](Submersion/Factorization/Division.lean) proves
  `flat_division` for a countable family with one divisor for all its
  powers. [RankOne.lean](Submersion/Factorization/RankOne.lean) gives
  the reduction `rapid_of_bounded`.
* [Euclidean.lean](Submersion/Factorization/Lift/Euclidean.lean) proves
  `Lift.rapid_vectors` with the displayed sum of the four Euclidean norms.
  The vectors, their C¹ zero extensions and the tail work for every decay
  power. `Lift.bounded_vectors` allows any positive bound on the sum.
  [Splitting.lean](Submersion/Factorization/Lift/Splitting.lean) proves
  `Lift.bounded_lifts` and `Lift.rapid_splitting` entrywise.
* [Automatic.lean](Submersion/Factorization/Compatibility/Automatic.lean)
  proves `Compatibility.automatic_rank_one` and
  `Compatibility.automatic_radial` for any smooth polar data on the
  punctured interval. [Tests.lean](Submersion/Factorization/Compatibility/Tests.lean)
  bounds scalar contractions by the Frobenius norm.
  [Radial.lean](Submersion/Factorization/Compatibility/Radial.lean)
  eliminates both angular accelerations to obtain the coefficient
  `1/6` on the third derivative. [Acceleration.lean](Submersion/Factorization/Compatibility/Acceleration.lean)
  computes the axial second derivative.
* [Window.lean](Submersion/Factorization/SafeWindows/Window.lean)
  proves `SafeWindows.uniform_safe_windows` with locally Lipschitz
  amplitudes, a C¹ radial variable and almost-everywhere error bounds.
  [Band.lean](Submersion/Factorization/SafeWindows/Band.lean) controls
  `Z (P + Q)` in both directions of time. [Box.lean](Submersion/Factorization/SafeWindows/Box.lean)
  gives the bounds `1/50`, `413/100` and `83/1000` throughout the closed
  window of radius `1/100`.
* [Orientation.lean](Submersion/Factorization/Lift/Orientation.lean)
  glues unit directions by matching signs on overlapping intervals.
  The proof of the bounded lift uses a different choice of amplitudes
  from §3. [Zero.lean](Submersion/Factorization/Lift/Zero.lean) and
  [Window.lean](Submersion/Factorization/Lift/Window.lean) estimate the
  angular derivative using a zero of a matrix entry with dominant derivative.
  [Choice.lean](Submersion/Factorization/Lift/Choice.lean) proves that
  one choice works on each component where the squared speed is large
  compared with the norm. [Slopes.lean](Submersion/Factorization/Lift/Slopes.lean)
  controls both amplitudes through their smooth transition.
* [Example.lean](Submersion/Factorization/Obstruction/Example.lean) proves
  `Obstruction.first_order_obstruction`. A 2 × 2 rank-one matrix has a
  C¹ zero extension and rapidly decaying values and velocities, yet
  admits no pair of C¹ factors on any right neighborhood of zero.
  [Spikes.lean](Submersion/Factorization/Obstruction/Spikes.lean)
  realizes the two gauges with disjoint dyadic spikes.
  [Amplitude.lean](Submersion/Factorization/Obstruction/Amplitude.lean)
  proves the quantitative slope obstruction for signed amplitudes.
  [Loss.lean](Submersion/Factorization/Obstruction/Loss.lean) shows that
  even the first prescribed gauge forces unbounded second derivatives.
* [Hilbert.lean](Submersion/Factorization/Positive/Hilbert.lean) proves
  `Positive.hilbert_schmidt` with the adjoint identity and simultaneous
  estimates through order two on the original interval.
  [HilbertSchmidt.lean](Submersion/Factorization/Positive/HilbertSchmidt.lean)
  represents the input by its square-summable columns in an arbitrary
  Hilbert basis, including uncountable bases.
  [Columns.lean](Submersion/Factorization/Positive/Columns.lean) uses the
  Hilbert sum of two copies of the target for the output.
* [Splitting.lean](Submersion/Factorization/Positive/Splitting.lean)
  proves `Positive.positive_splitting` in operator norm and
  `Positive.signed_splitting` for the positive completion in §5 with both
  range conditions. [Outer.lean](Submersion/Factorization/Positive/Outer.lean)
  converts symmetry, positivity and rank one into a pointwise outer product.
  [Orientation.lean](Submersion/Factorization/Positive/Orientation.lean)
  chooses a smooth root on both sides of zero.
* [FiniteOrder.lean](Submersion/Factorization/FiniteOrder.lean) gives
  rapid derivatives strictly below the available order.
  [Envelope.lean](Submersion/Factorization/Positive/Envelope.lean)
  controls the first five jets by one smooth function.
  [Testing.lean](Submersion/Factorization/Positive/Testing.lean) repairs
  scalar quartic tests in every Hilbert direction.
  [Geometry.lean](Submersion/Factorization/Positive/Geometry.lean) bounds
  the coupling of transverse velocity and radial acceleration.
* [Momentum.lean](Submersion/Factorization/Positive/Momentum.lean)
  and [Selection.lean](Submersion/Factorization/Positive/Selection.lean)
  give a direct formula for the angular momentum. It is smooth even at
  zero transverse speed. [Rotation.lean](Submersion/Factorization/Positive/Rotation.lean)
  bounds both rotated accelerations.
  [Interpolation.lean](Submersion/Factorization/Interpolation.lean)
  proves rapid velocity and C² extension.
* [Theorems.lean](Submersion/Factorization/Compression/Theorems.lean)
  proves `Compression.two_column_compression` and
  `Compression.two_column_existence` in real matrix coordinates.
  The replacement has the same Frobenius norms for its value and first
  derivative and at most the original norm for its second derivative.
  [SignedNorm.lean](Submersion/Factorization/Compression/SignedNorm.lean)
  constructs a C¹ signed speed through simple and accumulated zeros.
  [Circle.lean](Submersion/Factorization/Compression/Circle.lean) attains
  the minimum acceleration of the internal unit curve.
  [Rows.lean](Submersion/Factorization/Compression/Rows.lean) proves the
  comparisons separately for each row. [Endpoint.lean](Submersion/Factorization/Compression/Endpoint.lean)
  transfers a C² extension through zero.
* [Degree.lean](Submersion/Factorization/GramJets/Degree.lean) proves
  `GramJets.fixed_width` for every pointwise positive semidefinite real
  polynomial matrix of size p. A diagonal degree bound 2m suffices for
  a real polynomial Gram factor with 2p columns and degree at most m.
  [Induction.lean](Submersion/Factorization/GramJets/Induction.lean) uses
  Schur reduction. [Denominator.lean](Submersion/Factorization/GramJets/Denominator.lean)
  removes a nonnegative scalar multiplier, including repeated roots.
  [Alignment.lean](Submersion/Factorization/GramJets/Alignment.lean) applies
  real orthogonal reflections to align all the residues with one complex
  structure. [Quadratic.lean](Submersion/Factorization/GramJets/Quadratic.lean)
  then cancels the quadratic with the same number of columns.
* [Polynomial.lean](Submersion/Factorization/GramJets/Polynomial.lean)
  proves `GramJets.polynomial_approximation` with a uniform bound for every
  jet through order m on the unit window.
* [Correction.lean](Submersion/Factorization/GramJets/Correction.lean)
  constructs a smooth local Gram correction. One maximal diagonal pivot
  lowers the rank by one. [Stability.lean](Submersion/Factorization/GramJets/Stability.lean)
  bounds the correction by a rank-dependent constant times the square
  root of the Gram error. The candidate may have larger rank than the target.
  [Continuation.lean](Submersion/Factorization/GramJets/Continuation.lean)
  extends the resulting germ to the entire closed window with the same
  number of columns. [Center.lean](Submersion/Factorization/GramJets/Center.lean)
  proves `GramJets.center_lift` with uniform jet bounds from an order-2m
  Gram error at the center.
* [LocalJets.lean](Submersion/Factorization/GramJets/LocalJets.lean) proves
  `GramJets.local_positive_gram_jets`. The smooth factor on each window
  has exactly 2p real columns. A single constant depending only on p and m
  controls every center derivative through order m, and each decays faster
  than every fixed power. [Energy.lean](Submersion/Factorization/GramJets/Energy.lean)
  uses the Euclidean operator norm and the stated factorial weights.
  [Repair.lean](Submersion/Factorization/GramJets/Repair.lean) proves positivity
  of the repaired Taylor polynomial on the entire real line.
  [Window.lean](Submersion/Factorization/GramJets/Window.lean) returns to
  radius |x|/4 and the Frobenius output norm.

## Interval products and the dimension threshold

[Theorems.lean](Submersion/Interval/Theorems.lean) gives the four main
results of the [interval paper](https://hexagonmath.org/2612.05748v1) in the
namespace `Submersion.Interval`. All four are unconditional.

| Result | Lean declaration |
| --- | --- |
| Theorem 1, ordinary interval and germ flatness | `interval_flatness` |
| Theorem 2, finite relations retaining the full parameter set | `finite_relation_lifting` |
| Theorem 3, quantitative smooth image factors | `smooth_image_factors` |
| Theorem 4, coordinate dimension threshold | `euclidean_threshold` and `dimension_threshold` |
| Theorem 4, submersions globally and at every stalk | `Submersion.Mfld.submersion_tor` |
| §2, rational factors of bounded degree | `Fractions.rational_interval` |

* [Image.lean](Submersion/Interval/Image.lean) states the quantitative
  `SmoothImageFactors d r`, proves the rank-zero case, and deduces the
  qualitative input for d = r. A finite-output Hilbert–Schmidt operator
  is represented by its rows in the continuous dual. The estimates use
  the square root of the sum of squared row norms. For finitely many rows
  this norm and the product norm give the same smoothness condition.
  `JetBound` expresses the estimate for every upper bound on the input
  norm, including the maximum on the closed interval.
* [Families.lean](Submersion/Interval/Windows/Families.lean) proves
  `Windows.unit_orders` and `Windows.finite_order_step` through every
  high-order zero. [Scale.lean](Submersion/Interval/Windows/Scale.lean)
  applies the mean-value inequality down the jet to prove a Lipschitz
  bound. [Atlas.lean](Submersion/Interval/Windows/Atlas.lean) obtains
  uniformly controlled charts by rescaling about fixed centers.
* [Packing.lean](Submersion/Interval/Windows/Packing.lean) chooses
  disjoint intervals. Each component left after removing their centers
  fits in one chart. [Ordinary.lean](Submersion/Interval/Windows/Ordinary.lean)
  glues two groups of columns by a smooth square partition.
  [Deflate.lean](Submersion/Interval/Windows/Deflate.lean) removes the
  first nonzero power at a high-order zero, retaining the rank bound.
  [Fill.lean](Submersion/Interval/Windows/Fill.lean) uses the third
  group of columns on disjoint collars.
  [Extension.lean](Submersion/Interval/Windows/Extension.lean) proves
  genuine finite-order differentiability at every flat point.
* [Assembly.lean](Submersion/Interval/Assembly.lean) proves the rank
  induction from two named steps. [Normalize.lean](Submersion/Interval/Assembly/Normalize.lean)
  restores a finite-order family from the unit input bound.
  [Upgrade.lean](Submersion/Interval/Assembly/Upgrade.lean) assembles it
  into one smooth pair of width Wᵣ. The selected estimate of order m uses
  the input loss for order m + 1. The constants precede the Hilbert space
  and input, and the witnesses precede all admissible upper bounds.
* [Bounds.lean](Submersion/Interval/Assembly/Bounds.lean) proves cutoff
  estimates uniform in the gaps and radii, including the outer shell.
  [Sums.lean](Submersion/Interval/Assembly/Sums.lean) differentiates
  the series at every order. [Banks.lean](Submersion/Interval/Assembly/Banks.lean)
  checks the product and the image of each column, including rank drops.
* [Value.lean](Submersion/Interval/Local/Value.lean) proves the local
  finite-type estimate from the lower-rank theorem when the value at
  the center has a lower bound. [Schur.lean](Submersion/Interval/Local/Schur.lean)
  keeps the original Hilbert domain. [Leading.lean](Submersion/Interval/Local/Leading.lean)
  extends the estimate to a lower bound at the first nonzero jet of
  any order up to D. [LinearDivision.lean](Submersion/Interval/Local/LinearDivision.lean)
  proves Banach-valued division by a real linear factor with one derivative
  of loss and gives the formula for every controlled jet at the center.
* [FiniteType.lean](Submersion/Interval/Local/FiniteType.lean) uses one
  scalar entry of each bad input in the general case. The Hilbert spaces
  can vary along the sequence. [Residual.lean](Submersion/Interval/Local/Residual.lean)
  and [Transport.lean](Submersion/Interval/Local/Transport.lean) prove
  image containment at every point, including the real roots of the monic
  polynomial. [Remainders.lean](Submersion/Interval/Local/Remainders.lean)
  proves `Local.finite_type_step` from the three specified analytic inputs.
* [Division.lean](Submersion/Interval/Monic/Division.lean) proves
  `Local.monic_division` for Banach-valued functions, with loss equal to
  the degree. The divisor is given as a product of real linear and
  conjugate quadratic factors. [Fitting.lean](Submersion/Interval/Monic/Fitting.lean)
  recursively fits the jets and the affine remainder at the real part
  of the root. [Reciprocal.lean](Submersion/Interval/Monic/Reciprocal.lean)
  bounds the inverse at a scale that includes the imaginary part. The
  estimates allow repeated roots and arbitrarily small imaginary parts.
* [Sequence.lean](Submersion/Interval/Preparation/Sequence.lean) proves
  `Local.Preparation.scalar_preparation` directly. The least order of a
  jet recurrently bounded away from zero fixes the degree. The radius
  precedes the derivative order. [Root.lean](Submersion/Interval/Preparation/Root.lean)
  uses a continuous logarithm argument on a small circle.
  [Detection.lean](Submersion/Interval/Preparation/Detection.lean) finds
  a real zero or a nonreal zero of the finite normal Taylor extension.
  [Extraction.lean](Submersion/Interval/Preparation/Extraction.lean)
  proves exact division by the associated positive quadratic with
  uniform estimates. [Factor.lean](Submersion/Interval/Preparation/Factor.lean)
  controls the unit and its inverse throughout the fixed box.
* [FiniteType.lean](Submersion/Interval/Rational/FiniteType.lean)
  proves `Local.Rational.rational_blocks` and
  `Local.Rational.finite_type_step` unconditionally.
  [Compression.lean](Submersion/Interval/Rational/Compression.lean)
  uses at most kp Riesz vectors and returns both factors to the original
  Hilbert domain. [Induction.lean](Submersion/Interval/Rational/Induction.lean)
  removes one linear or quadratic factor at a time.
  [Pivot.lean](Submersion/Interval/Rational/Pivot.lean) proves image
  containment with a common witness for the top and bottom components.
* [Linear.lean](Submersion/Interval/Rational/Linear.lean) projects onto
  the actual range at a real root. [Small.lean](Submersion/Interval/Rational/Small.lean)
  estimates the affine remainder of a multiple of a positive quadratic.
  [Quotient.lean](Submersion/Interval/Rational/Quotient.lean) uses the
  reciprocal derivative estimates to divide small remainders uniformly.
* [Spectral.lean](Submersion/Interval/Rational/Spectral.lean) separates
  small singular values at a conjugate root.
  [Coefficients.lean](Submersion/Interval/Rational/Coefficients.lean)
  and [Identities.lean](Submersion/Interval/Rational/Identities.lean)
  construct real polynomial factors of degree at most two for the
  scalar quadratic times the identity. [Separation.lean](Submersion/Interval/Rational/Separation.lean)
  proves both small-remainder estimates, including arbitrarily close
  conjugate roots. This proof treats the special blocks used by the
  smooth theorem directly.
* [Reduction.lean](Submersion/Interval/Fractions/Reduction.lean) states the
  general rational theorem in §2 as `Fractions.RationalFactors` and proves
  `Fractions.reduction` from the normalized polynomial block estimate.
  [Regular.lean](Submersion/Interval/Fractions/Regular.lean) requires one
  denominator per entry, nonzero on the interval, and local agreement at
  every point including the endpoints. [Norm.lean](Submersion/Interval/Fractions/Norm.lean)
  proves attainment of the full Frobenius jet norm.
  [Minor.lean](Submersion/Interval/Fractions/Minor.lean) selects an invertible
  minor at the maximum real rank. [Clearing.lean](Submersion/Interval/Fractions/Clearing.lean)
  and [Pivot.lean](Submersion/Interval/Fractions/Pivot.lean) normalize all
  replacement minors at once and prove the block identity at every rank
  drop.
* [PolynomialJets.lean](Submersion/Interval/Fractions/PolynomialJets.lean)
  bounds all finite jets of a polynomial by its values on a smaller interval.
  [Chain.lean](Submersion/Interval/Fractions/Chain.lean) and
  [Unit.lean](Submersion/Interval/Fractions/Unit.lean) split off the distant
  factors and control their reciprocal.
  [Splitting.lean](Submersion/Interval/Fractions/Splitting.lean) proves
  `Fractions.of_removal`, reducing the full statement to the estimates for
  a single nearby real linear factor and a single positive quadratic.
  [Iteration.lean](Submersion/Interval/Fractions/Iteration.lean) propagates
  the bounds and images even through repeated roots.
  [Quotients.lean](Submersion/Interval/Fractions/Quotients.lean) gives the
  quotient degree bound away from the zeros and proves the image condition
  at a zero from the complementary projection identities.
* [Lines.lean](Submersion/Interval/Fractions/Lines.lean) proves
  `Fractions.real_lines` for the entire linear family.
  [Secants.lean](Submersion/Interval/Fractions/Secants.lean) controls every
  finite jet of a divided difference up to both endpoints.
  [Cancellation.lean](Submersion/Interval/Fractions/Cancellation.lean) and
  [RealRoot.lean](Submersion/Interval/Fractions/RealRoot.lean) divide at a
  genuine zero, preserving regularity and pointwise images.
  [LinearExpansion.lean](Submersion/Interval/Fractions/LinearExpansion.lean)
  uses repeated division at the closest point for an exterior center.
  [RealCut.lean](Submersion/Interval/Fractions/RealCut.lean) cuts at the
  distance raised to the power m+1. This compensates for the reciprocal
  derivative loss in [Outside.lean](Submersion/Interval/Fractions/Outside.lean).
* [Thin.lean](Submersion/Interval/Fractions/Thin.lean) uses two linear
  removals when the imaginary part is small compared with a fixed power
  of the distance scale. [Shift.lean](Submersion/Interval/Fractions/Shift.lean)
  proves contraction of the affine remainder around the closest point.
  [PairExpansion.lean](Submersion/Interval/Fractions/PairExpansion.lean)
  gives uniform division on the whole closed interval.
  [PairChoice.lean](Submersion/Interval/Fractions/PairChoice.lean) chooses
  the same spectral projection for every column, and
  [Thick.lean](Submersion/Interval/Fractions/Thick.lean) bounds the two
  rational quotients in the complementary case.
* [Factors.lean](Submersion/Interval/Fractions/Factors.lean) proves
  `Fractions.rational_factors` with regular real representatives.
  [FieldRank.lean](Submersion/Interval/Fractions/FieldRank.lean) proves the
  [rational theorem](https://hexagonmath.org/pdf/2612.05748v1) over the
  fraction field of ℝ[X]. Generic rank equals the maximum real rank.
  The product holds in the field, and the same representatives have
  equal pointwise images and the full Frobenius square-root estimate.
  The orders, degrees and constant precede the input.
  [Field.lean](Submersion/Interval/Fractions/Field.lean) uses one polynomial
  quotient per entry, with nonzero denominator on the closed interval.
  Each representative agrees with that quotient near every point, including
  both endpoints. [Norm.lean](Submersion/Interval/Fractions/Norm.lean)
  proves that `fullNorm` is attained by a derivative at an interval point.
* [Coding.lean](Submersion/Interval/Coding.lean) proves
  `whole_parameter_coding`. [Slices.lean](Submersion/Interval/Slices.lean) proves norm-smooth
  dependence on the parameters in the compact sup norm.
  [Sobolev.lean](Submersion/Interval/Sobolev.lean) records an endpoint
  value and the L² class of the derivative on each closed rational
  interval. Integration recovers every value. [Series.lean](Submersion/Interval/Series.lean)
  combines all intervals, rows and derivative orders in one Hilbert sum.
  [Dense.lean](Submersion/Interval/Dense.lean) and
  [Decode.lean](Submersion/Interval/Decode.lean) project onto the closed
  span of the parameter vectors and verify operator-norm smoothness,
  reconstruction, and the kernel equation.
* [Compact.lean](Submersion/Interval/Compact.lean) and
  [Lifting.lean](Submersion/Interval/Lifting.lean) compress the base and
  damp the operator by a positive scalar. The theorem
  `whole_parameter_frames` gives one global frame of width Wq.
  [Frames.lean](Submersion/Interval/Frames.lean) recovers the displayed
  global width 2Wq by zero padding.
* [Sections.lean](Submersion/Interval/Sections.lean) and
  [Germs.lean](Submersion/Interval/Germs.lean) prove Theorem 1 from
  Theorem 2, including the width-Wq presentation of an actual germ
  relation. [Threshold.lean](Submersion/Interval/Threshold.lean)
  proves the zero-dimensional cases and the dimension threshold from
  flatness over the line. The negative submersion assertion of Theorem 4
  follows unconditionally from the higher-dimensional results above.
  The algebraic step uses `Submersion.flat_iff_factors` from
  [Relations.lean](Submersion/Relations.lean). Mathlib also states the
  finitely generated ideal criterion from the paper as
  `Module.Flat.iff_lift_lsmul_comp_subtype_injective`.
