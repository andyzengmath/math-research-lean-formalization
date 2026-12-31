module

public import GlobalResolutions.RaisedArguments

@[expose] public section

/-!
# The scalar word sign under differentiation

Raising a degree changes the total by one and each later prefix by one.
Integer exponents also account for degree-zero letters.
-/

namespace GlobalResolutions.Kernel.TimeShuffle.Raw

variable {N : ℕ}

/-- Suspended degree strictly before slot `i`. -/
def suspendedPrefix (q : Fin N → ℕ) (i : Fin N) : ℤ :=
  ∑ j ∈ Finset.Iio i, ((q j : ℤ) - 1)

/-- Total degree plus the suspended degrees of all proper prefixes. -/
def wordExponent (q : Fin N → ℕ) : ℤ :=
  (∑ j, (q j : ℤ)) + ∑ i, suspendedPrefix q i

theorem wordExponent_succ (r : Fin N → ℕ) :
    wordExponent (fun i => r i + 1) = (TimeShuffle.chenExponent r : ℤ) := by
  simp [wordExponent, suspendedPrefix, TimeShuffle.chenExponent_eq_sum_prefix]

theorem suspendedPrefix_eq (q : Fin N → ℕ) (i : Fin N) :
    suspendedPrefix q i = (↑(∑ j ∈ Finset.Iio i, q j) : ℤ) - i.val := by
  simp [suspendedPrefix, Finset.sum_sub_distrib, Fin.card_Iio]

private theorem sum_raised (q : Fin N → ℕ) (i : Fin N) (s : Finset (Fin N)) :
    ∑ j ∈ s, (raised q i j : ℤ) = (∑ j ∈ s, (q j : ℤ)) + if i ∈ s then 1 else 0 := by
  have step (j : Fin N) :
      (raised q i j : ℤ) = (q j : ℤ) + if j = i then 1 else 0 := by
    by_cases h : j = i
    · simp [h]
    · simp [raised_ne q h, h]
  simp_rw [step]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq']

theorem suspendedPrefix_raised (q : Fin N → ℕ) (i j : Fin N) :
    suspendedPrefix (raised q i) j = suspendedPrefix q j + if i < j then 1 else 0 := by
  simp only [suspendedPrefix_eq, Nat.cast_sum, sum_raised, Finset.mem_Iio]
  exact add_sub_right_comm _ _ _

theorem wordExponent_raised (q : Fin N → ℕ) (i : Fin N) :
    wordExponent (raised q i) = wordExponent q + ((N : ℤ) - i.val) := by
  rw [wordExponent, wordExponent, sum_raised, ite_eq_left (Finset.mem_univ i)]
  simp_rw [suspendedPrefix_raised]
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.filter_lt_eq_Ioi, Finset.sum_const,
    Fin.card_Ioi, nsmul_eq_mul, mul_one]
  omega

/-- The two occurrences of the zero-based slot index cancel modulo two. -/
theorem wordSign_raised (q : Fin N → ℕ) (i : Fin N) :
    (-1 : ℝ) ^ suspendedPrefix q i * (-1 : ℝ) ^ wordExponent (raised q i) =
      (-1 : ℝ) ^ (wordExponent q + (N : ℤ)) * (-1 : ℝ) ^ (∑ j ∈ Finset.Iio i, q j) := by
  have h : (-1 : ℝ) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  rw [suspendedPrefix_eq, wordExponent_raised, ← zpow_add₀ h, ← zpow_natCast, ← zpow_add₀ h]
  simp only [neg_one_zpow_eq_ite, Int.even_iff]
  exact if_congr (by omega) rfl rfl

end GlobalResolutions.Kernel.TimeShuffle.Raw
