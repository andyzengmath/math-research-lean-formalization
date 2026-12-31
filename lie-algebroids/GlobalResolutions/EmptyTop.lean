module

public import GlobalResolutions.InnerFaces

@[expose] public section

/-!
# The empty word with no free heights

There is one assignment of the empty argument list to the empty set
of axes. Its product is the unit and its inversion count is zero.
-/

open MeasureTheory

namespace GlobalResolutions.Kernel.TimeShuffle.Raw

variable {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {q : Fin 0 → ℕ} (f : ∀ i, Coefficient E A 0 (q i))

theorem topValue_empty (s : ℕ) (x : E) (w : Times 0 × Times 0) :
    topValue f s x w = (-1 : ℝ) ^ s • (1 : A) := by
  let e : Assignment q 0 := Equiv.equivOfIsEmpty _ _
  have hi : Increasing e := fun i => Fin.elim0 i
  have hz : inversions e = 0 := by simp [inversions]
  rw [topValue, Fintype.sum_eq_single e]
  · rw [shuffleWeight, ite_eq_left hi, hz, add_zero]
    simp [blockProduct, orderedProduct]
  · exact fun u hu => (hu (Subsingleton.elim u e)).elim

variable [CompleteSpace A]

theorem integral_topValue_empty (s : ℕ) (x : E) :
    (∫ w, topValue f s x w ∂measure 0 0) = (-1 : ℝ) ^ s • (1 : A) := by
  simp [topValue_empty, GlobalResolutions.Kernel.measure, measureReal_def, domain_volume]

theorem wordIntegral_empty (x : E) : wordIntegral f x = 1 := by
  simp [wordIntegral, wordExponent, integral_topValue_empty]

end GlobalResolutions.Kernel.TimeShuffle.Raw
