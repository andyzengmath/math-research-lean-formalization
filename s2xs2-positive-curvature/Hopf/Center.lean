import Hopf.Theorem

/-!
# The comparison at planes of zero initial curvature

The exterior alternative is impossible at such a plane. Coercivity then
forces the two displacements in the local estimate to vanish. In particular,
the fixed-frame upper estimate also follows from the all-frame hypothesis.
-/

namespace Hopf.Ambient

attribute [local irreducible] sec curve firstCoeff secondCoeff

theorem estimate_at_zero {a m δ t : ℝ} (c : Constants a m) (s : SpatialBounds a m δ)
    (ht : 0 < t) (htδ : t < δ) (he : 2*m*t ≤ 1) (x : Frame ℝ) (hz : sec t 0 x = 0) :
    firstCoeff t x = 0 ∧ |secondCoeff t x - 16*t^3| ≤ m*t^4 := by
  have h := s t ht htδ x
  rw [hz, mul_zero] at h
  rcases h with h | ⟨z, w, d, μ, ν, hw, hd, lo, hi, red, hl, hq⟩
  · exact False.elim ((mul_pos c.pos (pow_pos ht 4)).not_ge h)
  have hcost := coercivity c ht he z lo hi red
  have hpos := c.pos
  have ew : w = 0 := by
    by_contra hn
    have : 0 < a * (w^2 + t^4*d^2) := by positivity
    exact this.not_ge hcost
  have ed : d = 0 := by
    by_contra hn
    have : 0 < a * (w^2 + t^4*d^2) := by positivity
    exact this.not_ge hcost
  rw [Phase.tiltTerm_zero, ew, ed] at hl
  rw [Phase.scalarTerm_eq, ew, ed] at hq
  simp only [Within, mul_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero, sub_zero] at hl hq
  refine ⟨le_antisymm hl.2 hl.1, abs_le.mpr ?_⟩
  exact ⟨by linarith [hq.1], by linarith [hq.2]⟩

theorem coefficients_of_spatial {a m δ : ℝ} (hc : Constants a m) (hd : 0 < δ)
    (hs : SpatialBounds a m δ) : CoefficientEstimates := by
  obtain ⟨D, hD, hz⟩ := axis_zero_and_linear
  have hm : 0 < 2*m := by linarith [hc.large]
  refine ⟨a, m, min δ (min D (1/(2*m))), hc, lt_min hd (lt_min hD (by positivity)),
    fun t ht he ↦ hs t ht (lt_min_iff.mp he).1, ?_⟩
  intro t ht he
  obtain ⟨hδ, hsmall⟩ := lt_min_iff.mp he
  obtain ⟨h₁, h₂⟩ := lt_min_iff.mp hsmall
  have small : 2*m*t ≤ 1 := by
    rw [mul_comm]
    exact ((lt_div_iff₀ hm).mp h₂).le
  exact (estimate_at_zero hc hs ht hδ small axisFrame
    (hz t ((abs_of_pos ht).trans_lt h₁)).1).2

/-- One quantitative input at r = 0 suffices for the full signed statement. -/
theorem theoremI_of_spatial {a m δ : ℝ} (hc : Constants a m) (hd : 0 < δ)
    (hs : SpatialBounds a m δ) : CurvatureConclusion :=
  theoremI_of_estimates (coefficients_of_spatial hc hd hs)

end Hopf.Ambient
