module

public import GlobalResolutions.CutDegree
import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-!
# The suspended word exponent at a cut

Each back letter has the entire front word in its prefix. Integer
exponents retain the contributions of zero-forms and empty words.
-/

namespace GlobalResolutions.Kernel.TimeShuffle.Raw.Cut

variable {l r : ℕ} (q : Fin (l + r) → ℕ)

theorem suspendedPrefix_front (i : Fin l) :
    suspendedPrefix q (i.castAdd r) = suspendedPrefix (frontDegree q) i :=
  Fin.sum_Iio_castAdd r (fun j => (q j : ℤ) - 1) i

theorem suspendedPrefix_back (i : Fin r) :
    suspendedPrefix q (i.natAdd l) =
      surplus (frontDegree q) + suspendedPrefix (backDegree q) i := by
  have h (j : Fin l) : j.castAdd r < i.natAdd l := j.isLt.trans_le (Nat.le_add_right _ _)
  rw [suspendedPrefix, ← Finset.filter_gt_eq_Iio, Finset.sum_filter, Fin.sum_univ_add]
  simp only [h, ite_true, Fin.natAdd_lt_natAdd_iff, ← Finset.sum_filter, Finset.filter_gt_eq_Iio]
  rfl

/-- The difference of exponents is r times the front surplus. -/
theorem wordExponent_split :
    wordExponent q = wordExponent (frontDegree q) + wordExponent (backDegree q) +
      (r : ℤ) * surplus (frontDegree q) := by
  rw [wordExponent, Fin.sum_univ_add, Fin.sum_univ_add (suspendedPrefix q)]
  simp_rw [suspendedPrefix_front, suspendedPrefix_back]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold wordExponent frontDegree backDegree
  ac_rfl

/-- For a contributing front word, the exponent difference cancels the time crossing. -/
theorem wordSign_split {a : ℕ} (h : surplus (frontDegree q) = (a : ℤ)) :
    (-1 : ℝ) ^ wordExponent q * (-1 : ℝ) ^ (a * r) =
      (-1 : ℝ) ^ wordExponent (frontDegree q) * (-1 : ℝ) ^ wordExponent (backDegree q) := by
  have hn : (-1 : ℝ) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have hc : (r : ℤ) * a = ((a * r : ℕ) : ℤ) := by rw [Nat.cast_mul, mul_comm]
  rw [wordExponent_split, h, hc, zpow_add₀ hn, zpow_natCast, mul_assoc,
    ← pow_add, (Even.add_self (a * r)).neg_one_pow, mul_one, zpow_add₀ hn]

end GlobalResolutions.Kernel.TimeShuffle.Raw.Cut
