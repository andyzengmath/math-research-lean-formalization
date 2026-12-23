import Hopf.LowCurvature

/-!
# The precise alternative if the spatial estimate fails

A single normalized background frame must witness failure at every
scale. The approximating frames can all have noncollinear base points,
and the initial value divided by t⁴ can be required to be less than
the scale, with no assumed lower bound.
-/

open Filter
open scoped Topology

namespace Hopf.Ambient

attribute [local irreducible] baseValue linearValue quadraticValue scaledAt

def LocalFailure : Prop :=
  ∃ z ∈ normalFrames, baseValue 0 z ≤ 0 ∧
    ∀ M ε : ℝ, 0 < M → 0 < ε →
      ∃ t : ℝ, 0 < t ∧ t < ε ∧ ∃ w ∈ normalFrames,
        offDiagonal w.1 ∧ dist w z < ε ∧ baseValue t w < ε*t^4 ∧ ¬ scaledAt M t w

theorem failure_iff : LocalFailure ↔ ¬ LowControl := by
  constructor
  · rintro ⟨z, hz, nonpos, bad⟩ h
    obtain ⟨M, a, hM, ha, near⟩ := h z hz nonpos
    obtain ⟨d, hd, hball⟩ := Metric.eventually_nhds_iff.mp near
    obtain ⟨t, ht, he, w, hw, off, close, low, fails⟩ := bad M (min d a) hM (lt_min hd ha)
    have hm := min_le_left d a
    have hdist : dist (t, w) (0, z) < d := by
      simpa only [Prod.dist_eq, max_lt_iff, Real.dist_eq, sub_zero, abs_of_pos ht] using
        And.intro (he.trans_le hm) (close.trans_le hm)
    exact fails (hball hdist ht hw off
      (low.trans_le (mul_le_mul_of_nonneg_right (min_le_right d a) (by positivity))))
  · intro h
    unfold LocalFailure
    by_contra! good
    apply h
    intro z hz nonpos
    obtain ⟨M, ε, hM, he, near⟩ := good z hz nonpos
    refine ⟨M, ε, hM, he, Metric.eventually_nhds_iff.mpr ⟨ε, he, ?_⟩⟩
    rintro ⟨t, w⟩ hdist ht hw off low
    have ha : t < ε ∧ dist w z < ε := by
      simpa only [Prod.dist_eq, max_lt_iff, Real.dist_eq, sub_zero, abs_of_pos ht] using hdist
    exact near t ht ha.1 w hw off ha.2 low

theorem failure_iff_no_spatial_estimate :
    LocalFailure ↔ ¬ ∃ a m δ : ℝ, Constants a m ∧ 0 < δ ∧ SpatialBounds a m δ := by
  rw [failure_iff, low_control_iff_spatial]

/-- A failure of the signed curvature conclusion would force this obstruction. -/
theorem failure_of_not_conclusion (h : ¬ CurvatureConclusion) : LocalFailure :=
  failure_iff.mpr (fun hc ↦ h (theoremI_of_low_control hc))

end Hopf.Ambient
