module

public import Submersion.Interval.Coding
public import Submersion.Interval.Assembly.Normalize

/-!
# Rank induction for the smooth image theorem

The two hypotheses of the induction correspond to the finite-type result
and the construction of a three-block family. The smooth assembly and the
deduction of ordinary flatness are verified here.
-/

@[expose] public section

noncomputable section

open Set
open scoped ContDiff

namespace Submersion.Interval

open Assembly

/-- The local finite-type assertion (S.7). The nonvanishing derivative
may depend on the input. Width, interval and all bounds precede the input. -/
def FiniteType (d r n : ℕ) : Prop :=
  ∀ M : ℕ, 1 ≤ M → ∀ D : ℕ, ∀ c : ℝ, 0 < c →
    ∃ s : ℕ, ∃ δ ∈ Ioo (0:ℝ) 1, ∃ K : ℝ, 0 ≤ K ∧
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      (X : ℝ → Rows H d), ContDiffOn ℝ ∞ X (Ioo (-1) 1) →
      (∀ t ∈ Ioo (-1) 1, rowRank (X t) ≤ r) →
      JetBound hsNorm X (Ioo (-1) 1) s 1 →
      (∃ a ≤ D, c ≤ hsNorm (iteratedDeriv a X 0)) →
      ∃ (C : ℝ → Mat d n) (L : ℝ → Rows H n),
        ImageFrame (Ioo (-δ) δ) X C L ∧
        ∃ u v, JetBound frobenius C (Ioo (-δ) δ) M u ∧
          JetBound hsNorm L (Ioo (-δ) δ) M v ∧ u + v ≤ K

/-- The step from lower rank to the current finite-type problem. -/
def FiniteTypeStep : Prop :=
  ∀ d r, r ≤ d → SmoothImageFactors d r → FiniteType (d+1) (r+1) (1 + width r)

/-- Assembly through a prescribed finite order, including high-order zeros. -/
def FiniteOrderStep : Prop :=
  ∀ d r, r ≤ d → FiniteType (d+1) (r+1) (1 + width r) →
    UnitOrders (d+1) (r+1) (3 * (1 + width r))

theorem image_induction (localStep : FiniteTypeStep) (finiteStep : FiniteOrderStep)
    (d r : ℕ) (h : r ≤ d) : SmoothImageFactors d r := by
  induction r generalizing d with
  | zero => exact smooth_image_rank_zero d
  | succ r ih =>
    cases d with
    | zero => omega
    | succ d =>
      have le := Nat.le_of_succ_le_succ h
      have ft := localStep d r le (ih d le)
      exact positive_rank (finiteStep d r le ft).restore

/-- The conclusion for interval products with arbitrary finite-dimensional
parameter spaces using only the equal-dimension instances of the family. -/
theorem flatness_of_unit_orders {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P]
    (families : ∀ r, UnitOrders (r+1) (r+1) (3 * (1 + width r))) :
    IntervalFlatness P := by
  apply flatness_of_smooth_factors
  rintro (_ | r)
  · exact smooth_image_rank_zero 0
  · exact positive_rank (families r).restore

end Submersion.Interval
