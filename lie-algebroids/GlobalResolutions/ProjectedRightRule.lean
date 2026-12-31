module

public import GlobalResolutions.ProjectedImage

@[expose] public section

/-!
# Crossing a differentiated zero-form

The differentiated factor has ordinary degree one. Its crossing sign
and the Leibniz sign change together.
-/

namespace GlobalResolutions.Kernel.Bar.Projected

variable {p : ℕ} {E R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
    {x : E} {G : Forms E R p}

private theorem crossing (m a : ℤ) :
    (-1 : ℝ) ^ m * (-1 : ℝ) ^ (m - a) = -((-1 : ℝ) ^ (1 - a)) := by
  have hn : (-1 : ℝ) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  rw [← zpow_add₀ hn, ← add_sub_assoc, ← two_mul, zpow_sub₀ hn,
    (even_two_mul m).neg_one_zpow, zpow_sub₀ hn, zpow_one, neg_div, neg_neg]

/-- The signed product with a differentiated zero-form is independent of the left degree. -/
theorem signed_product_differential_right (hz : ZeroFormAt G x) (F : Forms E R p) (m : ℤ) :
    EqOnSlice x ((-1 : ℝ) ^ m • product m F (differential G))
      (-(product 1 F (differential G))) := by
  intro d t ht
  apply ContinuousAlternatingMap.ext
  intro v
  rw [Pi.smul_apply, Pi.smul_apply, smul_apply, Pi.neg_apply, Pi.neg_apply, neg_apply,
    product_eval, product_eval, Finset.smul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hs : s.val.2.val = 1
  · have h : (s.val.2.val : ℤ) = 1 := by rw [hs, Nat.cast_one]
    rw [h, mul_one, mul_one, smul_smul, crossing, neg_smul]
  · simp only [wedge_shuffle, hz.differential_off _ hs ht, zero_apply, mul_zero,
      smul_zero, Finset.sum_const_zero, neg_zero]

end GlobalResolutions.Kernel.Bar.Projected
