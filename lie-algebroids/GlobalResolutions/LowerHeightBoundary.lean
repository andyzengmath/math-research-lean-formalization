module

public import GlobalResolutions.CollisionCancellation
public import GlobalResolutions.InnerFaces

@[expose] public section

/-!
# The signed source sum after removing the pauses

All lower height terms have their simplicial form. The two time
endpoints and upper height traces retain their original integrals.
-/

open Set MeasureTheory

namespace GlobalResolutions.Kernel.TimeShuffle.Raw

variable {n m : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {q : Fin (n + 1) → ℕ} {f : ∀ i, Coefficient E A (m + 1) (q i)}

/-- A function input kills every height trace, at both ends of every height interval. -/
theorem heightBoundary_zero_of_function (p : ℝ × Times (m + 1) → Times (m + 2))
    (f : ∀ i, Coefficient E A (m + 1) (q i)) (r : ℕ) (x : E) (i : Fin (n + 1))
    (hi : q i = 0) : heightBoundary p f r x = 0 := by
  rw [heightBoundary]
  simp [fun j c w => heightTop_zero_of_zero_form p f r x j c w i hi]

variable [CompleteSpace A] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Set E} {x : E} (hf : ∀ i, Bar.SmoothForm P (f i)) (hx : x ∈ P)

include hf hx

/-- With both time endpoints retained, all lower heights give the inner faces. -/
theorem sourceBarSum_eq_endpoints_inner_upper :
    sourceBarSum f x =
      (-1 : ℝ) ^ (wordExponent q + ((n + 1 : ℕ) : ℤ)) •
        ((∫ w, timeTop theta f 0 x 0 w ∂measure n (m + 1)) +
          (-1 : ℝ) ^ (n + 1) •
            ∫ w, timeTop theta f 0 x (Fin.last (n + 1)) w ∂measure n (m + 1)) +
        (innerFaces f x + upperTraces f x) := by
  rw [sourceBarSum_eq_outerBoundary hf hx, outerBoundary, smul_add,
    heightBoundary_eq_inner_add_upper]

/-- For positive endpoint degrees it remains to evaluate the upper traces. -/
theorem sourceBarSum_eq_inner_add_upper (h₀ : 0 < q 0) (h₁ : 0 < q (Fin.last n)) :
    sourceBarSum f x = innerFaces f x + upperTraces f x := by
  rw [sourceBarSum_eq_heightBoundary hf hx h₀ h₁, heightBoundary_eq_inner_add_upper]

/-- An interior function forces the signed source sum to vanish when both endpoints
have positive degree, even when a differentiated or merged integral is nonzero. -/
theorem sourceBarSum_zero_of_function (h₀ : 0 < q 0) (h₁ : 0 < q (Fin.last n))
    (i : Fin (n + 1)) (hi : q i = 0) : sourceBarSum f x = 0 := by
  rw [sourceBarSum_eq_heightBoundary hf hx h₀ h₁,
    heightBoundary_zero_of_function theta f 0 x i hi, smul_zero]

end GlobalResolutions.Kernel.TimeShuffle.Raw
