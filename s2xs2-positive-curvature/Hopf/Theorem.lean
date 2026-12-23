import Hopf.Curvature
import Hopf.Equator
import Hopf.Estimate
import Hopf.Regular

/-!
# Remaining geometric inputs for Theorem I

The estimates are evaluated at the specified real metric. The two statements
concern the initial curvature and derivatives at r = 0. No Taylor remainder,
change-of-basis identity or extremum is assumed.
-/

namespace Hopf.Ambient

attribute [local irreducible] sec firstCoeff secondCoeff

def CoefficientEstimates : Prop :=
  ∃ a m δ : ℝ, Constants a m ∧ 0 < δ ∧ SpatialBounds a m δ ∧ CenterBound m δ axisFrame

theorem uniform_of_estimates (h : CoefficientEstimates) : Uniform sec := by
  obtain ⟨a, m, δ, hc, hd, hs, ht⟩ := h
  obtain ⟨d, hd', hz⟩ := axis_zero_and_linear
  apply uniform_of_coefficients (x₀ := axisFrame) hc (lt_min hd hd')
  · exact fun t hp he ↦ hs t hp (lt_min_iff.mp he).1
  · exact fun t hp he ↦ ht t hp (lt_min_iff.mp he).1
  · intro t hp he
    exact hz t ((abs_of_pos hp).trans_lt (lt_min_iff.mp he).2)

/-- Conditional proof of the curvature and uniform minimum conclusions for g. -/
theorem theoremI_of_estimates (h : CoefficientEstimates) : CurvatureConclusion :=
  conclusion_of_uniform (uniform_of_estimates h)

end Hopf.Ambient
