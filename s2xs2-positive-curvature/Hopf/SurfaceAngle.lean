module

public import Hopf.Analysis
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# A real longitude for every horizontal unit vector
-/

namespace Hopf.Ambient.Surface

public theorem circle_angle {u v : ℝ} (h : u ^ 2 + v ^ 2 = 1) :
    ∃ a, Real.cos a = u ∧ Real.sin a = v := by
  have ⟨hl, hu⟩ := abs_le.mp ((sq_le_one_iff_abs_le_one u).mp (by nlinarith [sq_nonneg v]))
  obtain ⟨a, ha, hc⟩ := Real.surjOn_cos (show u ∈ Set.Icc (-1) 1 from ⟨hl, hu⟩)
  have hs : Real.sin a = |v| := by
    rw [Real.sin_eq_sqrt_one_sub_cos_sq ha.1 ha.2, hc,
      show 1 - u ^ 2 = v ^ 2 by linarith, Real.sqrt_sq_eq_abs]
  by_cases hv : 0 ≤ v
  · exact ⟨a, hc, hs.trans (abs_of_nonneg hv)⟩
  · exact ⟨-a, by simpa using hc, by simp [hs, abs_of_neg (lt_of_not_ge hv)]⟩

end Hopf.Ambient.Surface
