module

public import GlobalResolutions.CutExponent
public import GlobalResolutions.CutProduct
public import GlobalResolutions.InnerFaces

@[expose] public section

/-!
# The signed product on an upper height face

For a nonzero product the front surplus counts the free front heights.
The time crossing then cancels the difference of word signs, leaving
the orientation sign of the height face.
-/

namespace GlobalResolutions.Kernel.TimeShuffle.Raw.Cut

variable {l r a b : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {q : Fin (l + r) → ℕ} (f : ∀ i, Coefficient E A (a + b + 1) (q i)) (x : E)

private theorem front_surplus (h : product l r a b f 0 x ≠ 0) :
    surplus (frontDegree q) = (a : ℤ) :=
  (surplus_eq_iff _ _).mpr (degrees_of_product_ne_zero f 0 x h).1

/-- Distribute the original word sign over the two factors in their given order. -/
theorem signed_product :
    (-1 : ℝ) ^ wordExponent q • product l r a b f 0 x =
      wordIntegral (frontForms a b f) x * wordIntegral (backForms a b f) x := by
  rw [wordIntegral, wordIntegral, smul_mul_assoc, mul_smul_comm, smul_smul]
  by_cases h : product l r a b f 0 x = 0
  · rw [h, smul_zero]
    have hn : (-1 : ℝ) ^ (a * r) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
    rw [product, smul_eq_zero_iff_right hn] at h
    rw [h, smul_zero]
  · rw [product, smul_smul, wordSign_split q (front_surplus f x h)]

/-- The upper-face orientation is the suspended degree sign of the front word. -/
theorem signed_height_product :
    (-1 : ℝ) ^ a • (-1 : ℝ) ^ wordExponent q • product l r a b f 0 x =
      (-1 : ℝ) ^ surplus (frontDegree q) •
        (wordIntegral (frontForms a b f) x * wordIntegral (backForms a b f) x) := by
  rw [← signed_product f x]
  by_cases h : product l r a b f 0 x = 0
  · simp [h]
  · rw [front_surplus f x h, zpow_natCast]

end GlobalResolutions.Kernel.TimeShuffle.Raw.Cut
