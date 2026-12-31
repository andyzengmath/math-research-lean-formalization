module

public import GlobalResolutions.HeightOrientation
import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-!
# Word signs at the two time endpoints

A leading function lowers the suspended prefix of every later
letter by one. A trailing function adds just its own prefix to
the exponent. The last time face also carries its boundary sign.
-/

namespace GlobalResolutions.Kernel.TimeShuffle.Raw.Endpoint

variable {n : ℕ} {q : Fin (n + 1) → ℕ}

theorem first_exponent (h : q 0 = 0) :
    wordExponent q = wordExponent (fun i : Fin n => q i.succ) - (n : ℤ) := by
  have hp (i : Fin n) :
      suspendedPrefix q i.succ = suspendedPrefix (fun j : Fin n => q j.succ) i - 1 := by
    rw [suspendedPrefix, ← Finset.filter_gt_eq_Iio, Finset.sum_filter, Fin.sum_univ_succ]
    simp only [Fin.succ_pos, ite_true, h, Nat.cast_zero, Fin.succ_lt_succ_iff,
      ← Finset.sum_filter, Finset.filter_gt_eq_Iio, suspendedPrefix]
    omega
  have hz : suspendedPrefix q 0 = 0 := by
    simp [suspendedPrefix, ← Finset.filter_gt_eq_Iio]
  rw [wordExponent, wordExponent, Fin.sum_univ_succ, Fin.sum_univ_succ (suspendedPrefix q)]
  simp_rw [hp]
  rw [Finset.sum_sub_distrib]
  simp [h, hz, add_sub_assoc]

theorem last_exponent (h : q (Fin.last n) = 0) :
    wordExponent q = wordExponent (fun i : Fin n => q i.castSucc) +
      suspendedPrefix q (Fin.last n) := by
  have hp (i : Fin n) :
      suspendedPrefix q i.castSucc = suspendedPrefix (fun j : Fin n => q j.castSucc) i :=
    Fin.sum_Iio_castSucc (fun j => (q j : ℤ) - 1) i
  rw [wordExponent, wordExponent, Fin.sum_univ_castSucc,
    Fin.sum_univ_castSucc (suspendedPrefix q)]
  simp only [hp, h, Nat.cast_zero, add_zero, add_assoc]

theorem first_sign (h : q 0 = 0) :
    (-1 : ℝ) ^ (wordExponent q + ((n + 1 : ℕ) : ℤ)) =
      -((-1 : ℝ) ^ wordExponent (fun i : Fin n => q i.succ)) := by
  rw [first_exponent h, Nat.cast_add, Nat.cast_one, ← add_assoc, sub_add_cancel,
    zpow_add_one₀ (neg_ne_zero.mpr one_ne_zero), mul_neg_one]

theorem last_sign (h : q (Fin.last n) = 0) :
    (-1 : ℝ) ^ (wordExponent q + ((n + 1 : ℕ) : ℤ)) * (-1 : ℝ) ^ (n + 1) =
      (-1 : ℝ) ^ suspendedPrefix q (Fin.last n) *
        (-1 : ℝ) ^ wordExponent (fun i : Fin n => q i.castSucc) := by
  have hs := wordSign_upperHeight q (0 : Fin 1)
  simp only [Fin.val_zero, add_zero, pow_zero, one_mul] at hs
  rw [hs, last_exponent h, zpow_add₀ (neg_ne_zero.mpr one_ne_zero), mul_comm]

end GlobalResolutions.Kernel.TimeShuffle.Raw.Endpoint
