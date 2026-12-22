module

public import Submersion.Factorization.GramJets.Decay

/-!
# Local positive Gram jets with exactly 2p real columns

The same constant and the same chosen factor at each center work
simultaneously for all derivative orders through m and every power
of decay. The Gram identity holds on the entire open window.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Factorization.GramJets

open Submersion.Interval Interval.Local Interval.Local.Rational

variable {p m : ℕ} {G : ℝ → Op p} {x y r K : ℝ} {C : ℝ → Mat p (2*p)}

theorem WindowLift.matrix (h : WindowLift G x r m K C) (hy : y ∈ Ioo (x-r) (x+r)) :
    Matrix.of (C y) * (Matrix.of (C y)).transpose = Matrix.of (entries (G y)) := by
  rw [← h.factor y hy]
  rfl

theorem WindowLift.trace (h : WindowLift G x r m K C) (hy : y ∈ Ioo (x-r) (x+r)) :
    frobenius (C y)^2 = (Matrix.of (entries (G y))).trace := by
  rw [← h.factor y hy, Interval.frobenius, Real.sq_sqrt (by positivity)]
  simp [gram, Matrix.trace, sq]

/-- The positive Gram-jet proposition, with the Euclidean operator norm
in the Taylor energy and the Frobenius norm on the output. -/
theorem local_positive_gram_jets (p m : ℕ) (pm : 0 < m) :
    ∃ K : ℝ, 0 < K ∧ ∀ (ε : ℝ) (k : ℕ) (G : ℝ → Op p), Curve ε k G →
      ∃ C : ℝ → ℝ → Mat p (2*p),
        (∀ x : ℝ, 0 < |x| → |x| < ε/2 → WindowLift G x (radiusAt x) m K (C x)) ∧
        ∀ j ≤ m, ∀ N : ℕ, ∀ᶠ x in 𝓝[≠] (0:ℝ),
          frobenius (iteratedDeriv j (C x) x) ≤ |x|^N := by
  obtain ⟨K, pk, get⟩ := window_lift p m pm
  refine ⟨K, pk, fun ε k G h ↦ ?_⟩
  have result (x : ℝ) (px : 0 < |x|) (lt : |x| < ε/2) :=
    get G x (radiusAt x) k (by unfold radiusAt; positivity) h.positive (h.window px lt)
  choose! C factor using result
  refine ⟨C, factor, ?_⟩
  intro j hj N
  have pe := h.radius
  filter_upwards [self_mem_nhdsWithin, h.scaled_decay (2*m) j N pk,
    eventually_nhdsWithin_of_eventually_nhds (small_center (show 0 < ε/2 by positivity))]
    with x ne b lt
  have pos := abs_pos.mpr (show x ≠ 0 from ne)
  exact ((factor x pos lt).jets j hj).trans b

end Submersion.Factorization.GramJets
