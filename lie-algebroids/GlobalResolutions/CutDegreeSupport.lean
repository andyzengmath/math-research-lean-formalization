module

public import GlobalResolutions.CutDegree
public import GlobalResolutions.CutFactorization
public import GlobalResolutions.CutProduct

@[expose] public section

/-!
# The height required by each shorter word

The prefix with l letters can include the whole word. Writing its
suspended degree as an integer accommodates zero-form letters.
-/

namespace GlobalResolutions.Kernel.TimeShuffle.Raw

namespace Cut

variable {l r a b N m : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

/-- The suspended prefix sum at a cut, including the cut after the last letter. -/
def prefixSurplus (q : Fin N → ℕ) (l : ℕ) : ℤ :=
  ∑ i : Fin N with i.val < l, ((q i : ℤ) - 1)

@[simp] theorem prefixSurplus_zero (q : Fin N → ℕ) : prefixSurplus q 0 = 0 := by
  simp [prefixSurplus]

@[simp] theorem prefixSurplus_end (q : Fin N → ℕ) : prefixSurplus q N = surplus q := by
  simp [prefixSurplus, surplus]

theorem prefixSurplus_val (q : Fin N → ℕ) (i : Fin N) :
    prefixSurplus q i.val = suspendedPrefix q i := by
  rw [prefixSurplus, suspendedPrefix, ← Finset.filter_gt_eq_Iio]
  simp only [Fin.lt_def]

/-- A nonzero product determines both numbers of free heights. -/
theorem support_of_product_ne_zero {q : Fin (l + r) → ℕ}
    (f : ∀ i, Coefficient E A (a + b + 1) (q i)) (s : ℕ) (x : E)
    (h : product l r a b f s x ≠ 0) :
    prefixSurplus q l = (a : ℤ) ∧ surplus q - prefixSurplus q l = (b : ℤ) := by
  obtain ⟨h₁, h₂⟩ := degrees_of_product_ne_zero f s x h
  rw [prefixSurplus, ← surplus_front, surplus_split q, add_sub_cancel_left]
  exact ⟨(surplus_eq_iff _ a).mpr h₁, (surplus_eq_iff _ b).mpr h₂⟩

theorem support_of_productOfEq_ne_zero (hn : l + r = N) (hm : a + b = m)
    {q : Fin N → ℕ} (f : ∀ i, Coefficient E A (m + 1) (q i)) (s : ℕ) (x : E)
    (h : productOfEq hn hm f s x ≠ 0) :
    prefixSurplus q l = (a : ℤ) ∧ surplus q - prefixSurplus q l = (b : ℤ) := by
  subst N m
  exact support_of_product_ne_zero f s x h

end Cut

open Cut

/-- A degree mismatch on either side kills the product coefficient pointwise. -/
theorem blockTop_zero_of_degree {l r a b : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {q : Fin (l + r) → ℕ} (f : ∀ i, Coefficient E A (a + b + 1) (q i)) (s : ℕ) (x : E)
    (h : (∑ i, frontDegree q i) ≠ l + a ∨ (∑ i, backDegree q i) ≠ r + b)
    (w : (Times l × Times a) × (Times r × Times b)) : blockTop f s x w = 0 := by
  rw [blockTop_factor]
  rcases h with hf | hb
  · rw [topValue_zero_of_degree _ _ _ hf, zero_mul, smul_zero]
  · rw [topValue_zero_of_degree _ _ _ hb, mul_zero, smul_zero]

end GlobalResolutions.Kernel.TimeShuffle.Raw
