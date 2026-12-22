module

public import Submersion.Interval.Rational.Separation
public import Submersion.Interval.Preparation.Sequence

/-!
# The uniform block estimate and finite-type rank step

The special blocks in the smooth proof can be treated directly,
without factoring a general rational matrix. The order and both
constants precede the Hilbert space and all input data.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Interval.Local.Rational

theorem rational_blocks (d p : ℕ) : RationalBlocks d p :=
  rational_of_choice (matrix_choice d p)

/-- The local finite-type rank step of the smooth image theorem. -/
theorem finite_type_step : FiniteTypeStep :=
  Preparation.finite_type fun d r _ ↦ rational_blocks d (width r + 1)

theorem image_of_finite_order (order : FiniteOrderStep) (d r : ℕ) (le : r ≤ d) :
    SmoothImageFactors d r :=
  image_induction finite_type_step order d r le

theorem flatness_of_finite_order (order : FiniteOrderStep) (P : Type)
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] :
    IntervalFlatness P :=
  flatness_of_smooth_factors fun d ↦ image_of_finite_order order d d le_rfl

end Submersion.Interval.Local.Rational
