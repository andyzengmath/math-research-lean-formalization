module

public import GlobalResolutions.CutRestrictions
public import GlobalResolutions.CutHeight

@[expose] public section

/-!
# The ordered product of two signed face integrals

For an upper height j the front word is evaluated on vertices 0 through j+1.
The back word starts at j+1. Each word carries its own suspended sign.
-/

open GlobalResolutions.Kernel.Upper

noncomputable section

namespace GlobalResolutions.Kernel.TimeShuffle.Raw

open Cut

theorem wordIntegral_degree {N d : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {q : Fin N → ℕ} {f : ∀ i, Coefficient E A d (q i)} {x : E} (h : wordIntegral f x ≠ 0) :
    surplus q = (d : ℤ) := by
  apply (surplus_eq_iff q d).mpr
  refine degree_of_integral_topValue_ne_zero f 0 x ?_
  intro hz
  exact h (by rw [wordIntegral, hz, smul_zero])

variable {N m : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {q : Fin N → ℕ} (f : ∀ i, Coefficient E A (m + 1) (q i)) (x : E)

/-- Ordered face integrals, allowing either word to be empty. -/
def faceProduct (j : Fin (m + 1)) (k : Fin (N + 1)) : A :=
  wordIntegral (frontFormsOfEq (split_length k) (split_length j) f) x *
    wordIntegral (backFormsOfEq (split_length k) (split_length j) f) x

theorem faceProduct_support {j : Fin (m + 1)} {k : Fin (N + 1)}
    (h : faceProduct f x j k ≠ 0) :
    prefixSurplus q k.val = (j.val : ℤ) ∧
      surplus q - prefixSurplus q k.val = ((m - j.val : ℕ) : ℤ) := by
  constructor
  · rw [prefixSurplus, ← surplus_front_of_eq q (split_length k)]
    exact wordIntegral_degree (f := frontFormsOfEq (split_length k) (split_length j) f)
      (x := x) (left_ne_zero_of_mul h)
  · rw [← surplus_back_cut (split_length k) q]
    exact wordIntegral_degree (f := backFormsOfEq (split_length k) (split_length j) f)
      (x := x) (right_ne_zero_of_mul h)

end GlobalResolutions.Kernel.TimeShuffle.Raw
