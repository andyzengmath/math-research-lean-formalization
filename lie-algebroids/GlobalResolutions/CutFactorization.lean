module

public import GlobalResolutions.CutInversions
public import GlobalResolutions.CutMixed

@[expose] public section

/-!
# Factorization of the top coefficient at a cut

Every nonzero term comes from one pair of shorter assignments.
The argument permutation contributes one sign, independently of
the values of the two ordered products.
-/

open GlobalResolutions.Kernel.Upper

namespace GlobalResolutions.Kernel.TimeShuffle.Raw

open Cut

variable {l r a b : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {q : Fin (l + r) → ℕ} (f : ∀ i, Coefficient E A (a + b + 1) (q i))

/-- The back times cross the front heights. All degrees and both empty blocks are allowed. -/
theorem blockTop_factor (s : ℕ) (x : E)
    (w : (Times l × Times a) × (Times r × Times b)) :
    blockTop f s x w = (-1 : ℝ) ^ (a * r) •
      (topValue (frontForms a b f) s x w.1 * topValue (backForms a b f) 0 x w.2) := by
  let g (e : Assignment q (a + b)) :=
    (List.ofFn (jetFactors f x (axes l r a b) (blockJets w) e)).prod
  change (∑ e, shuffleWeight s e • g e) = _
  have h (e : Assignment q (a + b)) (he : shuffleWeight s e • g e ≠ 0) : Supported q e := by
    apply supported_of_product_ne_zero f x w
    exact fun hz => he (smul_eq_zero_of_right _ hz)
  rw [sum_combine q _ h, topValue, topValue, Finset.sum_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  dsimp only [g]
  rw [combine_weight, combine_product, mul_smul, mul_smul, smul_mul_assoc, mul_smul_comm]

end GlobalResolutions.Kernel.TimeShuffle.Raw
