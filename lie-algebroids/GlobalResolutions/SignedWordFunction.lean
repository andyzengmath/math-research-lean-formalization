module

public import GlobalResolutions.SignedHeightBoundary

@[expose] public section

/-!
# A function slot on a positive-dimensional face

At any cut the slot is in one of the two words. If both faces have
positive dimension, one of the two integrals is therefore zero.
Vertex evaluations require a separate formula.
-/

open GlobalResolutions.Kernel.Upper

namespace GlobalResolutions.Kernel.TimeShuffle.Raw

open Cut

variable {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

theorem wordIntegral_zero_of_function {N d : ℕ} {q : Fin N → ℕ}
    (f : ∀ i, Coefficient E A d (q i)) (x : E) (i : Fin N) (hi : q i = 0) :
    wordIntegral f x = 0 := by
  rw [wordIntegral, integral_topValue_zero f i hi, smul_zero]

theorem faceProduct_zero_of_function {N m : ℕ} {q : Fin N → ℕ}
    (f : ∀ i, Coefficient E A (m + 1) (q i)) (x : E) (i : Fin N) (hi : q i = 0)
    (j : Fin (m + 1)) (k : Fin (N + 1)) : faceProduct f x j k = 0 := by
  have hz : ∃ t, (q ∘ Fin.cast (split_length k)) t = 0 :=
    ⟨Fin.cast (split_length k).symm i, by simp [hi]⟩
  obtain ⟨t, ht⟩ := hz
  rw [faceProduct]
  cases t using Fin.addCases with
  | left t =>
    rw [wordIntegral_zero_of_function (frontFormsOfEq _ _ f) x t ht, zero_mul]
  | right t =>
    rw [wordIntegral_zero_of_function (backFormsOfEq _ _ f) x t ht, mul_zero]

variable {n m : ℕ} {q : Fin (n + 1) → ℕ}
    (f : ∀ i, Coefficient E A (m + 1) (q i)) (x : E) (i : Fin (n + 1)) (hi : q i = 0)

include hi

theorem fullDifferential_zero_of_function : fullDifferential f x = 0 := by
  refine Finset.sum_eq_zero fun v _ => smul_eq_zero_of_right _ ?_
  exact wordIntegral_zero_of_function _ x i hi

theorem positiveCup_zero_of_function (k : Fin n) : positiveCup f x k = 0 := by
  rw [positiveCup]
  split
  · exact faceProduct_zero_of_function f x i hi _ _
  · rfl

theorem positiveCupSum_zero_of_function : positiveCupSum f x = 0 :=
  Finset.sum_eq_zero fun k _ => smul_eq_zero_of_right _ (positiveCup_zero_of_function f x i hi k)

end GlobalResolutions.Kernel.TimeShuffle.Raw
