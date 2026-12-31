module

public import GlobalResolutions.EndpointExponent
public import GlobalResolutions.EndpointIntegral
public import GlobalResolutions.SignedHeightBoundary

@[expose] public section

/-!
# Vertex products in the signed scalar equation

The first time endpoint has sign minus one when the first letter is
a function. At the other end the two time orientations cancel. The
only remaining sign is that of the prefix before the last letter.
-/

open MeasureTheory Filter
open scoped Topology

namespace GlobalResolutions.Kernel.TimeShuffle.Raw.Endpoint

variable {n m : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E} {x : E}
    {q : Fin (n + 1) → ℕ} {f : ∀ i, Coefficient E A (m + 1) (q i)}
    (hf : ∀ i, Bar.SmoothForm P (f i)) (hx : x ∈ P)

include hf hx

theorem signed_first :
    (-1 : ℝ) ^ (wordExponent q + ((n + 1 : ℕ) : ℤ)) •
      (∫ w, timeTop theta f 0 x 0 w ∂measure n (m + 1)) = -firstProduct f x := by
  rw [integral_first hf hx]
  rcases Nat.eq_zero_or_pos (q 0) with h | h
  · rw [first_sign h, neg_smul, firstProduct, wordIntegral, mul_smul_comm]
  · rw [vertexValue_positive _ _ _ h, zero_mul, smul_zero, firstProduct_zero f x h, neg_zero]

theorem signed_last :
    (-1 : ℝ) ^ (wordExponent q + ((n + 1 : ℕ) : ℤ)) • (-1 : ℝ) ^ (n + 1) •
      (∫ w, timeTop theta f 0 x (Fin.last (n + 1)) w ∂measure n (m + 1)) =
      (-1 : ℝ) ^ suspendedPrefix q (Fin.last n) • lastProduct f x := by
  rw [integral_last hf hx, smul_smul]
  rcases Nat.eq_zero_or_pos (q (Fin.last n)) with h | h
  · rw [last_sign h, mul_smul, lastProduct, wordIntegral, smul_mul_assoc]
  · rw [vertexValue_positive _ _ _ h, mul_zero, smul_zero, lastProduct_zero f x h, smul_zero]

variable [CompleteSpace A]

theorem tendsto_signed_first :
    Tendsto (fun l => (-1 : ℝ) ^ (wordExponent q + ((n + 1 : ℕ) : ℤ)) •
      (∫ w, timeTop (smoothTheta l) f 0 x 0 w ∂measure n (m + 1))) atTop
      (𝓝 (-firstProduct f x)) := by
  rw [← signed_first hf hx]
  exact (tendsto_integral_timeTop hf hx 0 0).const_smul _

theorem tendsto_signed_last :
    Tendsto (fun l => (-1 : ℝ) ^ (wordExponent q + ((n + 1 : ℕ) : ℤ)) • (-1 : ℝ) ^ (n + 1) •
      (∫ w, timeTop (smoothTheta l) f 0 x (Fin.last (n + 1)) w ∂measure n (m + 1))) atTop
      (𝓝 ((-1 : ℝ) ^ suspendedPrefix q (Fin.last n) • lastProduct f x)) := by
  rw [← signed_last hf hx]
  exact ((tendsto_integral_timeTop hf hx 0 _).const_smul _).const_smul _

/-- A sum of actual integrals at every natural degree profile. -/
theorem source_with_vertices :
    sourceBarSum f x = fullDifferential f x + positiveCupSum f x - firstProduct f x +
      (-1 : ℝ) ^ suspendedPrefix q (Fin.last n) • lastProduct f x := by
  rw [sourceBarSum_eq_endpoints_full_cups hf hx, smul_add, signed_first hf hx,
    signed_last hf hx, sub_eq_add_neg]
  ac_rfl

end GlobalResolutions.Kernel.TimeShuffle.Raw.Endpoint
