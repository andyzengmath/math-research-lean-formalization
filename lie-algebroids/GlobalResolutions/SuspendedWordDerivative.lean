module

public import GlobalResolutions.WordDifferential
public import GlobalResolutions.WordExponent

@[expose] public section

/-!
# The signed interior sum of Section 9

The top coefficients here have base exponent zero. The scalar word
signs are written outside the integrals, including for negative prefixes.
-/

open Set MeasureTheory

namespace GlobalResolutions.Kernel.TimeShuffle.Raw

variable {n m : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E} {x : E}
    {q : Fin (n + 1) → ℕ} {f : ∀ i, Coefficient E A (m + 1) (q i)}

/-- Each differentiated word has its own Chen sign and the suspended
prefix sign. Their sum gives the common boundary phase of Section 9. -/
theorem sum_suspended_differentiated (hf : ∀ i, Bar.SmoothForm P (f i)) (hx : x ∈ P) :
    (∑ i, (-1 : ℝ) ^ suspendedPrefix q i •
      (-1 : ℝ) ^ wordExponent (raised q i) •
        ∫ w, topValue (differentiated f i) 0 x w ∂measure (n + 1) (m + 1)) =
      (-1 : ℝ) ^ (wordExponent q + ((n + 1 : ℕ) : ℤ)) • wordBoundary theta f 0 x := by
  rw [← sum_differentiated_eq_wordBoundary hf hx 0, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_smul, wordSign_raised, mul_smul]

end GlobalResolutions.Kernel.TimeShuffle.Raw
