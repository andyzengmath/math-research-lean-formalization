module

public import GlobalResolutions.CutProduct
public import GlobalResolutions.EmptyTop

@[expose] public section

/-!
# Cuts with one empty side

An empty factor forces its height block to be empty for a nonzero
product. On that domain it contributes its signed unit.
-/

open MeasureTheory

namespace GlobalResolutions.Kernel.TimeShuffle.Raw.Cut

variable {l r a b : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

theorem empty_front_zero {q : Fin (0 + r) → ℕ}
    (f : ∀ i, Coefficient E A (a + b + 1) (q i)) (s : ℕ) (x : E) (ha : 0 < a) :
    product 0 r a b f s x = 0 := by
  by_contra h
  have := (degrees_of_product_ne_zero f s x h).1
  simp [ha.ne] at this

theorem empty_back_zero {q : Fin (l + 0) → ℕ}
    (f : ∀ i, Coefficient E A (a + b + 1) (q i)) (s : ℕ) (x : E) (hb : 0 < b) :
    product l 0 a b f s x = 0 := by
  by_contra h
  have := (degrees_of_product_ne_zero f s x h).2
  simp [hb.ne] at this

variable [CompleteSpace A]

theorem empty_front {q : Fin (0 + r) → ℕ}
    (f : ∀ i, Coefficient E A (0 + b + 1) (q i)) (s : ℕ) (x : E) :
    product 0 r 0 b f s x =
      (-1 : ℝ) ^ s • ∫ w, topValue (backForms 0 b f) 0 x w ∂measure r b := by
  rw [product, integral_topValue_empty, zero_mul, pow_zero, one_smul, smul_mul_assoc, one_mul]

theorem empty_back {q : Fin (l + 0) → ℕ}
    (f : ∀ i, Coefficient E A (a + 0 + 1) (q i)) (s : ℕ) (x : E) :
    product l 0 a 0 f s x =
      ∫ w, topValue (frontForms a 0 f) s x w ∂measure l a := by
  rw [product, integral_topValue_empty, pow_zero, one_smul, mul_one, mul_zero, pow_zero, one_smul]

end GlobalResolutions.Kernel.TimeShuffle.Raw.Cut
