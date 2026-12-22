module

public import Submersion.Factorization.Positive.Orientation
public import Submersion.Factorization.Positive.Acceleration

/-!
# Controlling the jet of the oriented root on a punctured neighborhood
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Factorization.Positive

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {I : Set ℝ} {G : ℝ → H →L[ℝ] H} {w : ℝ → H}

theorem windows (op : IsOpen I) (mem : 0 ∈ I) :
    ∀ᶠ x in 𝓝[≠] (0:ℝ), x ∈ I \ {0} ∧ ‖x‖ ≤ 1 ∧ Window (I \ {0}) x := by
  obtain ⟨ε, p, sub⟩ := Metric.mem_nhds_iff.mp (op.mem_nhds mem)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (op.mem_nhds mem),
    mem_nhdsWithin_of_mem_nhds
      (Metric.ball_mem_nhds (0:ℝ) (show 0 < min 1 (ε/2) by positivity))] with x nz hx b
  rw [Metric.mem_ball, dist_zero_right, lt_min_iff] at b
  refine ⟨⟨hx, nz⟩, b.1.le, ?_⟩
  intro t ht
  have small : ‖t‖ < ‖x‖ := by
    rw [Real.norm_eq_abs t]
    exact abs_lt.mpr ht
  constructor
  · apply sub
    rw [Metric.mem_ball, dist_zero_right]
    exact (norm_add_le _ _).trans_lt (by linarith [b.2])
  · intro z
    have e : x = -t := eq_neg_of_add_eq_zero_left z
    rw [e, norm_neg] at small
    exact lt_irrefl _ small

theorem Root.budget (a : Root (I \ {0}) G w) (g : PositiveCurve I G) :
    ∃ L : ℝ → ℝ, ContDiff ℝ ∞ L ∧ Rapid L ∧
      ∀ᶠ x in 𝓝[≠] (0:ℝ), (jet w x).Budget (L x) (deriv L x) := by
  obtain ⟨L, s, f, p, b⟩ := budget_function g.op g.mem g.regular g.rapid
  refine ⟨L, s, f, ?_⟩
  filter_upwards [windows g.op g.mem, b] with x hx h
  have z : x ≠ 0 := hx.1.2
  refine ⟨a.bounds hx.1 hx.2.2 h.2.2 (p x z) z hx.2.1, ?_, h.1⟩
  apply (sq_le_sq₀ (norm_nonneg _) (sq_nonneg _)).mp
  rw [← pow_mul]
  exact (a.size hx.1).trans h.2.1

end Submersion.Factorization.Positive
