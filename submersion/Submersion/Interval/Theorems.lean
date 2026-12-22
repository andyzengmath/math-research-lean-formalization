module

public import Submersion.Interval.Windows.Families
public import Submersion.Nonflatness

/-!
# Ordinary flatness of smooth interval projections

The finite-type and finite-order steps close the rank induction.
The resulting frames work on the full parameter domain and give
algebraic flatness for the function rings and the smooth germ rings.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Interval

open Module

/-- Theorem 3. Uniform finite loss, width Wᵣ, pointwise image containment
and both factors flat on the full flat set of the input. -/
theorem smooth_image_factors (d r : ℕ) (le : r ≤ d) : SmoothImageFactors d r :=
  Local.Rational.image_of_finite_order Windows.finite_order_step d r le

variable (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- The full parameter family admits a single frame of width Wq. -/
theorem whole_parameter_frames : GlobalFrames P :=
  frames_of_qualitative fun d ↦ (smooth_image_factors d d le_rfl).qualitative

/-- Theorem 2, including the empty relation and the smaller local width. -/
theorem finite_relation_lifting : RelationLifting P :=
  (whole_parameter_frames P).lifting

/-- Theorem 1. The parameters may range over an arbitrary open set. -/
theorem interval_flatness : IntervalFlatness P :=
  interval_flatness_of_relations (finite_relation_lifting P)

/-- Theorem 4 for finite-dimensional normed spaces. The submersion statement
is `Submersion.Mfld.submersion_nonflat` and its Tor witness is
`Submersion.Mfld.submersion_tor`. -/
theorem dimension_threshold (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (fiber : 1 ≤ finrank ℝ P) :
    ((projection E P).Flat ↔ finrank ℝ E ≤ 1) ∧
    ((pointProjection E P).Flat ↔ finrank ℝ E ≤ 1) :=
  threshold_of_line (finite_relation_lifting P).line fiber

/-- The coordinate form of Theorem 4 in the dimensions of the paper. -/
theorem euclidean_threshold {m k : ℕ} (hk : 1 ≤ k) :
    ((projection (Coord m) (Coord k)).Flat ↔ m ≤ 1) ∧
    ((pointProjection (Coord m) (Coord k)).Flat ↔ m ≤ 1) :=
  coordinate_threshold hk (finite_relation_lifting (Coord k))

end Submersion.Interval
