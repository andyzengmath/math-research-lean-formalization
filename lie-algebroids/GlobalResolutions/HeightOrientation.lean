module

public import GlobalResolutions.WordExponent

@[expose] public section

/-!
# Orientation of a height face

In time-first order a height at position j follows the entire
time block. The upper and lower faces have opposite signs.
-/

namespace GlobalResolutions.Kernel.TimeShuffle.Raw

variable {N m : ℕ}

/-- The sign from the time block occurs twice and disappears. -/
theorem wordSign_upperHeight (q : Fin N → ℕ) (j : Fin (m + 1)) :
    (-1 : ℝ) ^ (wordExponent q + (N : ℤ)) * (-1 : ℝ) ^ (N + j.val) =
      (-1 : ℝ) ^ j.val * (-1 : ℝ) ^ wordExponent q := by
  rw [zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_natCast, pow_add,
    mul_assoc, ← mul_assoc ((-1 : ℝ) ^ N), ← pow_add, (Even.add_self N).neg_one_pow,
    one_mul, mul_comm]

/-- For a lower trace the extra minus sign gives the omitted vertex index. -/
theorem wordSign_lowerHeight (q : Fin N → ℕ) (j : Fin (m + 1)) :
    -((-1 : ℝ) ^ (wordExponent q + (N : ℤ)) * (-1 : ℝ) ^ (N + j.val)) =
      (-1 : ℝ) ^ (j.val + 1) * (-1 : ℝ) ^ wordExponent q := by
  rw [wordSign_upperHeight, pow_succ, mul_neg_one, neg_mul]

end GlobalResolutions.Kernel.TimeShuffle.Raw
