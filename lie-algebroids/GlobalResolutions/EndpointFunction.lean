module

public import GlobalResolutions.SignedTimeEndpoint
public import GlobalResolutions.SignedWordFunction

@[expose] public section

/-!
# Support at a function input

A function can contribute only through its own vertex. A second
function kills the complementary integral on the simplex.
-/

namespace GlobalResolutions.Kernel.TimeShuffle.Raw.Endpoint

variable {n m d : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {q : Fin (n + 1) → ℕ}

section

variable (f : ∀ i, Coefficient E A d (q i)) (x : E) {i : Fin (n + 1)} (hi : q i = 0)

include hi

theorem firstProduct_zero_of_ne (h : i ≠ 0) : firstProduct f x = 0 := by
  obtain ⟨j, rfl⟩ := Fin.exists_succ_eq_of_ne_zero h
  rw [firstProduct, wordIntegral_zero_of_function _ x j hi, mul_zero]

theorem lastProduct_zero_of_ne (h : i ≠ Fin.last n) : lastProduct f x = 0 := by
  cases i using Fin.lastCases with
  | last => exact (h rfl).elim
  | cast j => rw [lastProduct, wordIntegral_zero_of_function _ x j hi, zero_mul]

end

variable [CompleteSpace A] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Set E} {x : E} {f : ∀ i, Coefficient E A (m + 1) (q i)}
    (hf : ∀ i, Bar.SmoothForm P (f i)) (hx : x ∈ P)
    {i : Fin (n + 1)} (hi : q i = 0)

include hf hx hi

theorem source_function :
    sourceBarSum f x = (if i = 0 then -firstProduct f x else 0) +
      (if i = Fin.last n then (-1 : ℝ) ^ suspendedPrefix q i • lastProduct f x else 0) := by
  rw [source_with_vertices hf hx, fullDifferential_zero_of_function f x i hi,
    positiveCupSum_zero_of_function f x i hi, zero_add, zero_sub]
  congr 1
  · split
    · rfl
    · rename_i h
      rw [firstProduct_zero_of_ne f x hi h, neg_zero]
  · split
    · rename_i h
      rw [h]
    · rename_i h
      rw [lastProduct_zero_of_ne f x hi h, smul_zero]

theorem source_interior (hl : i ≠ 0) (hr : i ≠ Fin.last n) :
    sourceBarSum f x = 0 := by
  simp [source_function hf hx hi, hl, hr]

theorem source_two_functions {j : Fin (n + 1)} (hj : q j = 0) (hne : i ≠ j) :
    sourceBarSum f x = 0 := by
  rw [source_function hf hx hi]
  have left : (if i = 0 then -firstProduct f x else 0) = 0 := by
    split
    · subst i
      rw [firstProduct_zero_of_ne f x hj hne.symm, neg_zero]
    · rfl
  rw [left, zero_add]
  split
  · subst i
    rw [lastProduct_zero_of_ne f x hj hne.symm, smul_zero]
  · rfl

end GlobalResolutions.Kernel.TimeShuffle.Raw.Endpoint
