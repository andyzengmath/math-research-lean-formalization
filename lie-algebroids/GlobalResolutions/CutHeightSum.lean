module

public import GlobalResolutions.CutSignedTrace
public import GlobalResolutions.CutPrefixHeight

@[expose] public section

/-!
# Summing the upper heights at a fixed cut

Reversing the two finite sums groups the contributions by time cut.
The front degree then selects at most one height in each group.
-/

open Set

noncomputable section

namespace GlobalResolutions.Kernel.TimeShuffle.Raw

open Cut

variable {n m : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {q : Fin (n + 1) → ℕ} (f : ∀ i, Coefficient E A (m + 1) (q i)) (x : E)

def heightSum (k : Fin (n + 2)) : A :=
  ∑ j : Fin (m + 1), (-1 : ℝ) ^ j.val • (-1 : ℝ) ^ wordExponent q • upperProduct f 0 x j k

theorem upperCuts_eq_heightSum [CompleteSpace A] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Set E} (hf : ∀ i, Bar.SmoothForm P (f i)) (hx : x ∈ P) :
    upperCuts f x = ∑ k, heightSum f x k := by
  simp only [upperCuts_eq_products hf hx, Finset.smul_sum, heightSum]
  exact Finset.sum_comm

theorem heightSum_single (k : Fin (n + 2)) (j : Fin (m + 1))
    (h : ∀ i, upperProduct f 0 x i k ≠ 0 → i = j) :
    heightSum f x k = (-1 : ℝ) ^ j.val • (-1 : ℝ) ^ wordExponent q • upperProduct f 0 x j k := by
  rw [heightSum]
  apply Fintype.sum_eq_single j
  intro i hi
  have hz : upperProduct f 0 x i k = 0 := by
    by_contra hne
    exact hi (h i hne)
  rw [hz, smul_zero, smul_zero]

theorem heightSum_at (k : Fin (n + 2)) (j : Fin (m + 1))
    (hj : prefixSurplus q k.val = (j.val : ℤ)) :
    heightSum f x k = (-1 : ℝ) ^ prefixSurplus q k.val • faceProduct f x j k := by
  rw [← signed_upperProduct]
  apply heightSum_single
  intro i hi
  exact Fin.ext (Int.ofNat_inj.mp ((upperProduct_support f 0 x hi).1.symm.trans hj))

theorem heightSum_zero (k : Fin (n + 2))
    (h : prefixSurplus q k.val < 0 ∨ (m : ℤ) < prefixSurplus q k.val) :
    heightSum f x k = 0 := by
  refine Finset.sum_eq_zero fun j _ => ?_
  have hz : upperProduct f 0 x j k = 0 := by
    by_contra hne
    have := (upperProduct_support f 0 x hne).1
    omega
  rw [hz, smul_zero, smul_zero]

theorem heightSum_prefixHeight (hq : ∀ i, 0 < q i) (hm : surplus q = (m : ℤ)) (k : Fin (n + 2)) :
    heightSum f x k = (-1 : ℝ) ^ prefixSurplus q k.val •
      faceProduct f x (prefixHeight hq hm k) k :=
  heightSum_at f x k _ (prefixHeight_val hq hm k).symm

end GlobalResolutions.Kernel.TimeShuffle.Raw
