module

public import GlobalResolutions.CutOrder

@[expose] public section

/-!
# Inversions of a joined assignment

The argument order concatenates the two blocks. Count internal pairs
in their original orders, even when a row is unsorted.
-/

namespace GlobalResolutions.Kernel.TimeShuffle.Raw.Cut

variable {N m l r a b : ℕ}

private theorem lex_iff {q : Fin N → ℕ} (x y : Args q) :
    Sigma.Lex (· < ·) (fun _ => (· < ·)) x y ↔
      x.1 < y.1 ∨ x.1 = y.1 ∧ x.2.val < y.2.val := by
  obtain ⟨i, u⟩ := x
  obtain ⟨j, v⟩ := y
  constructor
  · intro h
    cases h with
    | left _ _ h => exact Or.inl h
    | right _ _ h => exact Or.inr ⟨rfl, h⟩
  · rintro (h | ⟨h, h'⟩)
    · exact Sigma.Lex.left _ _ h
    · change i = j at h
      subst j
      exact Sigma.Lex.right _ _ h'

private def pair {q : Fin N → ℕ} (e : Assignment q m) (x y : Args q) : ℕ :=
  if (x.1 < y.1 ∨ x.1 = y.1 ∧ x.2.val < y.2.val) ∧
    finSumFinEquiv (e y) < finSumFinEquiv (e x) then 1 else 0

private theorem inversion_sum {q : Fin N → ℕ} (e : Assignment q m) :
    inversions e = ∑ x, ∑ y, pair e x y := by
  unfold inversions
  rw [Finset.card_filter, Fintype.sum_prod_type]
  simp only [lex_iff, pair]

variable (q : Fin (l + r) → ℕ)

private theorem sum_args (f : Args q → ℕ) :
    ∑ z, f z = (∑ x, f (frontArg q x)) + ∑ y, f (backArg q y) := by
  rw [← (argJoin q).sum_comp f, Fintype.sum_sum_type]
  rfl

variable (u : Assignment (frontDegree q) a) (v : Assignment (backDegree q) b)

/-- The only new inversions pair front heights with back times. -/
theorem combine_inversions :
    inversions (combine q u v) = inversions u + inversions v + a * r := by
  have ff (x y : Args (frontDegree q)) :
      pair (combine q u v) (frontArg q x) (frontArg q y) = pair u x y := by
    simp only [pair, combine_front, frontAxis_lt_iff]
    simp only [frontArg, Fin.castAdd_inj]
    rfl
  have bb (x y : Args (backDegree q)) :
      pair (combine q u v) (backArg q x) (backArg q y) = pair v x y := by
    simp only [pair, combine_back, backAxis_lt_iff]
    simp only [backArg, Fin.natAdd_inj, Fin.natAdd_lt_natAdd_iff]
  have lt (x : Args (frontDegree q)) (y : Args (backDegree q)) :
      (frontArg q x).1 < (backArg q y).1 := x.1.isLt.trans_le (Nat.le_add_right _ _)
  have fb (x : Args (frontDegree q)) (y : Args (backDegree q)) :
      pair (combine q u v) (frontArg q x) (backArg q y) =
        if finSumFinEquiv (backAxis l a (v y)) < finSumFinEquiv (frontAxis r b (u x))
        then 1 else 0 := by
    simp [pair, lt]
  have bf (y : Args (backDegree q)) (x : Args (frontDegree q)) :
      pair (combine q u v) (backArg q y) (frontArg q x) = 0 := by
    simp [pair, (lt x y).not_gt, (lt x y).ne']
  simp only [inversion_sum, sum_args q, ff, bb, fb, bf, Finset.sum_add_distrib,
    Finset.sum_const_zero, zero_add, combine_crossings q u v]
  exact Nat.add_right_comm _ _ _

/-- The sign rule includes zero weights from unsorted rows and both empty cuts. -/
theorem combine_weight (s : ℕ) :
    shuffleWeight s (combine q u v) =
      (-1 : ℝ) ^ (a * r) * (shuffleWeight s u * shuffleWeight 0 v) := by
  by_cases hu : Increasing u <;> by_cases hv : Increasing v <;>
    simp [shuffleWeight, combine_increasing_iff, hu, hv]
  rw [combine_inversions, ← pow_add, ← pow_add]
  congr 1
  omega

end GlobalResolutions.Kernel.TimeShuffle.Raw.Cut
