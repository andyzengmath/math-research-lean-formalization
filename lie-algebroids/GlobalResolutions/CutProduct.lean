module

public import GlobalResolutions.CutFactors
public import GlobalResolutions.TopDegreeSupport

@[expose] public section

/-!
# Ordered integrals for the two shorter words

The front word carries the base exponent. The only extra sign here
counts the back times passing the front heights.
-/

open MeasureTheory

noncomputable section

namespace GlobalResolutions.Kernel.TimeShuffle.Raw.Cut

variable {l r a b N m : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

/-- Product of the restricted word integrals in their original order. -/
def product (l r a b : ℕ) {q : Fin (l + r) → ℕ}
    (f : ∀ i, Coefficient E A (a + b + 1) (q i)) (s : ℕ) (x : E) : A :=
  (-1 : ℝ) ^ (a * r) •
    ((∫ t, topValue (frontForms a b f) s x t ∂measure l a) *
      (∫ u, topValue (backForms a b f) 0 x u ∂measure r b))

/-- Product with the original word length and free height count specified. -/
def productOfEq (hn : l + r = N) (hm : a + b = m)
    {q : Fin N → ℕ} (f : ∀ i, Coefficient E A (m + 1) (q i)) (s : ℕ) (x : E) : A := by
  subst N m
  exact product l r a b f s x

theorem productOfEq_rfl {q : Fin (l + r) → ℕ}
    (f : ∀ i, Coefficient E A (a + b + 1) (q i)) (s : ℕ) (x : E) :
    productOfEq (show l + r = l + r from rfl) (show a + b = a + b from rfl) f s x =
      product l r a b f s x := rfl

variable {q : Fin (l + r) → ℕ} (f : ∀ i, Coefficient E A (a + b + 1) (q i))

/-- Each group of letters must fill its own list of times and heights. -/
theorem degrees_of_product_ne_zero (s : ℕ) (x : E) (h : product l r a b f s x ≠ 0) :
    (∑ i, frontDegree q i) = l + a ∧ (∑ i, backDegree q i) = r + b := by
  constructor
  · refine degree_of_integral_topValue_ne_zero (frontForms a b f) s x ?_
    intro hz
    exact h (by rw [product, hz, zero_mul, smul_zero])
  · refine degree_of_integral_topValue_ne_zero (backForms a b f) 0 x ?_
    intro hz
    exact h (by rw [product, hz, mul_zero, smul_zero])

end GlobalResolutions.Kernel.TimeShuffle.Raw.Cut
