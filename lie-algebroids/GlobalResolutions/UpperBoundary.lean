module

public import GlobalResolutions.LowerHeightBoundary
public import GlobalResolutions.UpperTrace

@[expose] public section

/-!
# The remaining terms indexed by height and time cut

The factors here are the height and word signs already present
in the upper traces. The two smaller words still have to be evaluated.
-/

open Set

noncomputable section

namespace GlobalResolutions.Kernel.TimeShuffle.Raw

variable {n m : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {q : Fin (n + 1) → ℕ}

/-- Signed two-fold sum of the product integrals, including both extreme cuts. -/
def upperCuts (f : ∀ i, Coefficient E A (m + 1) (q i)) (x : E) : A :=
  ∑ j : Fin (m + 1), (-1 : ℝ) ^ j.val • (-1 : ℝ) ^ wordExponent q •
    ∑ k : Fin (n + 2), upperCut theta f 0 x j k

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E} {x : E}
    {f : ∀ i, Coefficient E A (m + 1) (q i)}
    (hf : ∀ i, Bar.SmoothForm P (f i)) (hx : x ∈ P)

include hf hx

theorem upperTraces_eq_upperCuts : upperTraces f x = upperCuts f x := by
  simp only [upperTraces, upperCuts, integral_upper_height hf hx]

/-- For positive endpoints only the inner faces and these ordered cuts remain. -/
theorem sourceBarSum_eq_inner_add_cuts [CompleteSpace A]
    (h₀ : 0 < q 0) (h₁ : 0 < q (Fin.last n)) :
    sourceBarSum f x = innerFaces f x + upperCuts f x := by
  rw [sourceBarSum_eq_inner_add_upper hf hx h₀ h₁, upperTraces_eq_upperCuts hf hx]

end GlobalResolutions.Kernel.TimeShuffle.Raw
