module

public import GlobalResolutions.MergedArguments
public import GlobalResolutions.WordExponent

@[expose] public section

/-!
# The scalar word sign at an adjacent merger

Merging preserves the total ordinary degree. It removes the prefix
between the two letters and adds one to each later suspended prefix.
-/

namespace GlobalResolutions.Kernel.TimeShuffle.Raw

variable {n : ℕ}

theorem sum_mergedDegree_Iio (q : Fin (n + 1) → ℕ) (i j : Fin n) :
    (∑ k ∈ Finset.Iio j, mergedDegree q i k) = ∑ k ∈ Finset.Iio (i.succ.succAbove j), q k := by
  simp_rw [mergedDegree_eq_add]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ← Finset.sum_ite_mem_eq, add_comm]
  conv_rhs => rw [← Finset.sum_ite_mem_eq, Fin.sum_univ_succAbove _ i.succ]
  simp only [Finset.mem_Iio, Fin.succAbove_lt_succAbove_iff,
    Fin.lt_succAbove_iff_lt_castSucc, Fin.succ_lt_succ_iff]

theorem suspendedPrefix_merged (q : Fin (n + 1) → ℕ) (i j : Fin n) :
    suspendedPrefix (mergedDegree q i) j =
      suspendedPrefix q (i.succ.succAbove j) + if i < j then 1 else 0 := by
  rw [suspendedPrefix_eq, suspendedPrefix_eq, sum_mergedDegree_Iio]
  by_cases h : i < j
  · rw [ite_eq_left h, Fin.succAbove_succ_of_lt _ _ h, Fin.val_succ]
    omega
  · rw [ite_eq_right h, Fin.succAbove_succ_of_le _ _ (le_of_not_gt h), add_zero]
    rfl

theorem wordExponent_merged (q : Fin (n + 1) → ℕ) (i : Fin n) :
    wordExponent q - wordExponent (mergedDegree q i) =
      suspendedPrefix q i.succ - ((n : ℤ) - i.val - 1) := by
  have total : (∑ j, (mergedDegree q i j : ℤ)) = ∑ j, (q j : ℤ) := by
    rw [← Nat.cast_sum, sum_mergedDegree, Nat.cast_sum]
  rw [wordExponent, wordExponent, total, Fin.sum_univ_succAbove (suspendedPrefix q) i.succ]
  simp_rw [suspendedPrefix_merged]
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.filter_lt_eq_Ioi, Finset.sum_const,
    Fin.card_Ioi, nsmul_eq_mul, mul_one]
  omega

/-- The oriented collision has the opposite sign from the suspended merger term. -/
theorem wordSign_merged (q : Fin (n + 1) → ℕ) (i : Fin n) :
    (-1 : ℝ) ^ (wordExponent q + ((n + 1 : ℕ) : ℤ)) * (-1 : ℝ) ^ (i.val + 1) =
      -((-1 : ℝ) ^ suspendedPrefix q i.succ * (-1 : ℝ) ^ wordExponent (mergedDegree q i)) := by
  have h : (-1 : ℝ) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have he := wordExponent_merged q i
  rw [← zpow_natCast, ← zpow_add₀ h, ← zpow_add₀ h]
  conv_rhs => rw [← mul_neg_one, ← zpow_add_one₀ h]
  simp only [neg_one_zpow_eq_ite, Int.even_iff]
  exact if_congr (by omega) rfl rfl

end GlobalResolutions.Kernel.TimeShuffle.Raw
