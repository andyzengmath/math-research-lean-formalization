module

public import GlobalResolutions.CutRestrictions
public import GlobalResolutions.UpperCut

@[expose] public section

/-!
# The height selected by a positive-degree word

Each letter contributes its ordinary degree minus one. At a cut,
the prefix and suffix therefore determine complementary numbers
of free heights, including when one of the two words is empty.
-/

namespace GlobalResolutions.Kernel.TimeShuffle.Raw.Cut

variable {N m : ℕ} {q : Fin N → ℕ}

theorem prefixSurplus_nonneg (hq : ∀ i, 0 < q i) (t : ℕ) : 0 ≤ prefixSurplus q t :=
  Finset.sum_nonneg fun i _ => sub_nonneg.mpr (Int.ofNat_le.mpr (hq i))

theorem prefixSurplus_le (hq : ∀ i, 0 < q i) (t : ℕ) : prefixSurplus q t ≤ surplus q :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun i _ _ => sub_nonneg.mpr (Int.ofNat_le.mpr (hq i))

/-- Zero-based height index for a cut after the first k slots. -/
def prefixHeight (hq : ∀ i, 0 < q i) (hm : surplus q = (m : ℤ)) (k : Fin (N + 1)) :
    Fin (m + 1) :=
  ⟨(prefixSurplus q k.val).toNat, Nat.lt_succ_of_le
    (Int.toNat_le.mpr ((prefixSurplus_le hq k.val).trans_eq hm))⟩

variable (hq : ∀ i, 0 < q i) (hm : surplus q = (m : ℤ))

@[simp] theorem prefixHeight_val (k : Fin (N + 1)) :
    ((prefixHeight hq hm k).val : ℤ) = prefixSurplus q k.val :=
  Int.toNat_of_nonneg (prefixSurplus_nonneg hq k.val)

@[simp] theorem prefixHeight_zero : prefixHeight hq hm 0 = 0 := by
  apply Fin.ext
  apply Int.ofNat_inj.mp
  simp

@[simp] theorem prefixHeight_last : prefixHeight hq hm (Fin.last N) = Fin.last m := by
  apply Fin.ext
  apply Int.ofNat_inj.mp
  simp [hm]

/-- The common vertex before slot i has index one plus the suspended prefix degree. -/
theorem prefixHeight_vertex (i : Fin N) :
    ((prefixHeight hq hm i.castSucc).val : ℤ) + 1 = 1 + suspendedPrefix q i := by
  rw [prefixHeight_val, Fin.val_castSucc, prefixSurplus_val, add_comm]

theorem prefixHeight_suffix (k : Fin (N + 1)) :
    surplus q - prefixSurplus q k.val = ((m - (prefixHeight hq hm k).val : ℕ) : ℤ) := by
  rw [Nat.cast_sub (prefixHeight hq hm k).is_le, prefixHeight_val, hm]

theorem prefixHeight_front (k : Fin (N + 1)) :
    surplus (frontDegree (q ∘ Fin.cast (Upper.split_length k))) =
      ((prefixHeight hq hm k).val : ℤ) := by
  rw [prefixHeight_val, prefixSurplus, surplus_front_of_eq]

theorem prefixHeight_back (k : Fin (N + 1)) :
    surplus (backDegree (q ∘ Fin.cast (Upper.split_length k))) =
      ((m - (prefixHeight hq hm k).val : ℕ) : ℤ) :=
  (surplus_back_cut (Upper.split_length k) q).trans (prefixHeight_suffix hq hm k)

end GlobalResolutions.Kernel.TimeShuffle.Raw.Cut
