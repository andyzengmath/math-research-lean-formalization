module

public import GlobalResolutions.ScalarEdgeWalls

@[expose] public section

/-!
# Signs of the two contributions to an edge merger

The earlier function lowers the suspended prefix by one. Its
lower trace therefore has exactly the sign of the merged word.
-/

namespace GlobalResolutions.Kernel.TimeShuffle.Raw.Edge

variable {n : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

theorem prefix_step (q : Fin (n + 1) → ℕ) (i : Fin n) :
    suspendedPrefix q i.succ = suspendedPrefix q i.castSucc + ((q i.castSucc : ℤ) - 1) := by
  have h : Finset.Iio i.succ = insert i.castSucc (Finset.Iio i.castSucc) := by
    ext j
    simp only [Finset.mem_Iio, Finset.mem_insert, Fin.lt_def, Fin.ext_iff,
      Fin.val_castSucc, Fin.val_succ]
    omega
  rw [suspendedPrefix, h, Finset.sum_insert (by simp), add_comm]
  rfl

variable {q : Fin (n + 1) → ℕ} (f : ∀ i, Coefficient E A 0 (q i)) (x : E)

/-- The lower bound has the opposite sign when its function is the earlier letter. -/
theorem signed_merger (i : Fin n) :
    (-1 : ℝ) ^ suspendedPrefix q i.succ • wordIntegral (mergedWord f i) x =
      (-1 : ℝ) ^ suspendedPrefix q i.succ • upper f x i.succ -
        (-1 : ℝ) ^ suspendedPrefix q i.castSucc • lower f x i.castSucc := by
  rw [merged_integral, smul_add, sub_eq_add_neg]
  congr 1
  rcases Nat.eq_zero_or_pos (q i.castSucc) with h | h
  · rw [prefix_step, h, Nat.cast_zero, zero_sub, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0),
      zpow_neg_one, inv_neg, inv_one, mul_neg_one, neg_smul]
  · rw [lower_zero_of_positive f x i h, smul_zero, smul_zero, neg_zero]

/-- Each interior merger receives the contributions of its two neighbors. -/
theorem sum_mergers :
    (∑ i : Fin n, (-1 : ℝ) ^ suspendedPrefix q i.succ • wordIntegral (mergedWord f i) x) =
      ∑ i, (-1 : ℝ) ^ suspendedPrefix q i • (upper f x i - lower f x i) := by
  simp only [signed_merger, smul_sub, Finset.sum_sub_distrib]
  rw [Fin.sum_univ_succ (fun i => (-1 : ℝ) ^ suspendedPrefix q i • upper f x i),
    Fin.sum_univ_castSucc (fun i => (-1 : ℝ) ^ suspendedPrefix q i • lower f x i),
    upper_zero, lower_last, smul_zero, smul_zero, zero_add, add_zero]

end GlobalResolutions.Kernel.TimeShuffle.Raw.Edge
