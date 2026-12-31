module

public import GlobalResolutions.CutDifferential
public import GlobalResolutions.CutPositiveCup

@[expose] public section

/-!
# The signed boundary of the height cube

The inner and outer omissions give the full simplicial differential.
The proper cuts with two positive-dimensional faces carry the signs
of the suspended prefixes. The two time endpoints are kept separately.
-/

open Set MeasureTheory

noncomputable section

namespace GlobalResolutions.Kernel.TimeShuffle.Raw

variable {n m : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {q : Fin (n + 1) → ℕ} (f : ∀ i, Coefficient E A (m + 1) (q i)) (x : E)

/-- Proper cuts with both simplex degrees positive, in suspended convention. -/
def positiveCupSum : A :=
  ∑ i : Fin n, (-1 : ℝ) ^ suspendedPrefix q i.succ • positiveCup f x i

/-- Both sums now use the signed word integral at the new ordinary degrees. -/
theorem sourceBarSum_words :
    sourceBarSum f x =
      (∑ i, (-1 : ℝ) ^ suspendedPrefix q i • wordIntegral (differentiated f i) x) +
        ∑ i : Fin n, (-1 : ℝ) ^ suspendedPrefix q i.succ • wordIntegral (mergedWord f i) x := rfl

variable [CompleteSpace A] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Set E} {f x} (hf : ∀ i, Bar.SmoothForm P (f i)) (hx : x ∈ P)

include hf hx

theorem inner_add_upperCuts_eq_full :
    innerFaces f x + upperCuts f x = fullDifferential f x + positiveCupSum f x := by
  simp only [inner_add_upperCuts f x hf hx, heightSum_proper, positiveCupSum]

theorem signed_heightBoundary :
    (-1 : ℝ) ^ (wordExponent q + ((n + 1 : ℕ) : ℤ)) • heightBoundary theta f 0 x =
      fullDifferential f x + positiveCupSum f x := by
  rw [heightBoundary_eq_inner_add_upper, upperTraces_eq_upperCuts hf hx,
    inner_add_upperCuts_eq_full hf hx]

/-- Retain both time endpoint integrals for arbitrary ordinary degrees. -/
theorem sourceBarSum_eq_endpoints_full_cups :
    sourceBarSum f x =
      (-1 : ℝ) ^ (wordExponent q + ((n + 1 : ℕ) : ℤ)) •
        ((∫ w, timeTop theta f 0 x 0 w ∂measure n (m + 1)) +
          (-1 : ℝ) ^ (n + 1) •
            ∫ w, timeTop theta f 0 x (Fin.last (n + 1)) w ∂measure n (m + 1)) +
        (fullDifferential f x + positiveCupSum f x) := by
  rw [sourceBarSum_eq_endpoints_inner_upper hf hx, upperTraces_eq_upperCuts hf hx,
    inner_add_upperCuts_eq_full hf hx]

/-- Interior slots may include functions. -/
theorem sourceBarSum_eq_full_add_cups (h₀ : 0 < q 0) (h₁ : 0 < q (Fin.last n)) :
    sourceBarSum f x = fullDifferential f x + positiveCupSum f x := by
  rw [sourceBarSum_eq_heightBoundary hf hx h₀ h₁, signed_heightBoundary hf hx]

end GlobalResolutions.Kernel.TimeShuffle.Raw
