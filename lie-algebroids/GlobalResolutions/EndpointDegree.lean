module

public import GlobalResolutions.EndpointValues
public import GlobalResolutions.SignedWordDegree

@[expose] public section

/-!
# Degree support at the vertices

A vertex product requires a function and a top integral of
the complementary letters on the whole simplex. An empty
complement vanishes in dimension at least two.
-/

namespace GlobalResolutions.Kernel.TimeShuffle.Raw.Endpoint

open Cut

variable {n m : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {q : Fin (n + 1) → ℕ} (f : ∀ i, Coefficient E A (m + 1) (q i)) (x : E)

theorem firstProduct_degree (h : firstProduct f x ≠ 0) : surplus q = (m : ℤ) := by
  have hq : q 0 = 0 := Nat.eq_zero_of_not_pos fun hq => h (firstProduct_zero f x hq)
  rw [firstProduct] at h
  have ht := wordIntegral_degree (right_ne_zero_of_mul h)
  rw [surplus_eq] at ht
  rw [surplus_eq, Fin.sum_univ_succ, hq, zero_add]
  omega

theorem lastProduct_degree (h : lastProduct f x ≠ 0) : surplus q = (m : ℤ) := by
  have hq : q (Fin.last n) = 0 :=
    Nat.eq_zero_of_not_pos fun hq => h (lastProduct_zero f x hq)
  rw [lastProduct] at h
  have ht := wordIntegral_degree (left_ne_zero_of_mul h)
  rw [surplus_eq] at ht
  rw [surplus_eq, Fin.sum_univ_castSucc, hq, add_zero]
  omega

private theorem empty {q : Fin 0 → ℕ} (g : ∀ i, Coefficient E A (m + 1) (q i)) :
    wordIntegral g x = 0 := by
  by_contra h
  have ht := wordIntegral_degree h
  simp [surplus] at ht
  omega

theorem unary_products {q : Fin 1 → ℕ} (f : ∀ i, Coefficient E A (m + 1) (q i)) (x : E) :
    firstProduct f x = 0 ∧ lastProduct f x = 0 := by
  simp only [firstProduct, lastProduct, empty, mul_zero, zero_mul, and_self]

end GlobalResolutions.Kernel.TimeShuffle.Raw.Endpoint
