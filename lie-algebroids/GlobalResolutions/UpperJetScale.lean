module

public import GlobalResolutions.UpperAxes
public import GlobalResolutions.UpperDirections
public import GlobalResolutions.ScaleJetTop

@[expose] public section

/-!
# The time factors in the coefficient

Keep the original time-first labels even on the product. Each time
occurs once in every assignment, so the combined factor is the
volume factor of this cut. No rearrangement of letters is involved.
-/

namespace GlobalResolutions.Kernel

open TimeShuffle

namespace Upper

theorem chartTangent_axes (l r a b : ℕ) (c : ℝ) :
    chartTangent l r a b c ∘ axes l r a b =
      fun i => rates l r a b c i • direction i := by
  funext i
  cases i with
  | inl i =>
    cases i using Fin.addCases <;>
      simp [chartTangent_front_time, chartTangent_back_time]
  | inr i =>
    cases i using Fin.addCases <;>
      simp [chartTangent_front_height, chartTangent_back_height]

end Upper

open Upper

namespace TimeShuffle.Raw

variable {l r a b d : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {q : Fin (l + r) → ℕ}

/-- The product over all argument positions contributes exactly one chart weight. -/
theorem jetTop_chart (f : ∀ i, Coefficient E A d (q i)) (s : ℕ) (x : E)
    (t : Fin (l + r) → TangentJet (Times (l + r) × Times (a + b)) d) (c : ℝ) :
    jetTop f s x (axes l r a b) (fun i => ((t i).1, (t i).2.comp (chartTangent l r a b c))) =
      Upper.weight l r c • jetTop f s x direction t := by
  rw [← prod_rates, ← jetTop_scale, ← chartTangent_axes]
  rfl

end TimeShuffle.Raw

end GlobalResolutions.Kernel
