module

public import GlobalResolutions.CutAssignment

@[expose] public section

/-!
# Order of the axes at a time cut

Each block keeps its own time-first order. A label from the back
precedes one from the front exactly for a back time and a front height.
-/

namespace GlobalResolutions.Kernel.TimeShuffle.Raw.Cut

variable {l r a b : ℕ}

theorem frontAxis_lt_iff (r b : ℕ) (x y : Fin l ⊕ Fin a) :
    finSumFinEquiv (frontAxis r b x) < finSumFinEquiv (frontAxis r b y) ↔
      finSumFinEquiv x < finSumFinEquiv y := by
  cases x <;> cases y <;>
    simp only [frontAxis, Sum.map_inl, Sum.map_inr, finSumFinEquiv_apply_left,
      finSumFinEquiv_apply_right, Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd] <;> omega

theorem backAxis_lt_iff (l a : ℕ) (x y : Fin r ⊕ Fin b) :
    finSumFinEquiv (backAxis l a x) < finSumFinEquiv (backAxis l a y) ↔
      finSumFinEquiv x < finSumFinEquiv y := by
  cases x <;> cases y <;>
    simp only [backAxis, Sum.map_inl, Sum.map_inr, finSumFinEquiv_apply_left,
      finSumFinEquiv_apply_right, Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd] <;> omega

theorem backAxis_lt_frontAxis_iff (x : Fin l ⊕ Fin a) (y : Fin r ⊕ Fin b) :
    finSumFinEquiv (backAxis l a y) < finSumFinEquiv (frontAxis r b x) ↔
      x.isRight ∧ y.isLeft := by
  cases x <;> cases y <;>
    simp only [frontAxis, backAxis, Sum.map_inl, Sum.map_inr, finSumFinEquiv_apply_left,
      finSumFinEquiv_apply_right, Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd] <;>
    simp [Sum.isRight, Sum.isLeft] <;> omega

variable (q : Fin (l + r) → ℕ) (u : Assignment (frontDegree q) a)
    (v : Assignment (backDegree q) b)

/-- Sorting each row is independent of the other block. -/
theorem combine_increasing_iff : Increasing (combine q u v) ↔ Increasing u ∧ Increasing v := by
  rw [Increasing, Fin.forall_fin_add]
  refine and_congr (forall_congr' fun i => ?_) (forall_congr' fun i => ?_)
  · change StrictMono (fun j : Fin (frontDegree q i) =>
      finSumFinEquiv (combine q u v (frontArg q ⟨i, j⟩))) ↔ _
    simp only [StrictMono, combine_front, frontAxis_lt_iff]
  · change StrictMono (fun j : Fin (backDegree q i) =>
      finSumFinEquiv (combine q u v (backArg q ⟨i, j⟩))) ↔ _
    simp only [StrictMono, combine_back, backAxis_lt_iff]

/-- Count the crossing pairs by changing variables from arguments to their labels. -/
theorem combine_crossings :
    (∑ x, ∑ y, if finSumFinEquiv (backAxis l a (v y)) < finSumFinEquiv (frontAxis r b (u x))
      then 1 else 0) = a * r := by
  simp_rw [backAxis_lt_frontAxis_iff]
  calc
    _ = ∑ x : Fin l ⊕ Fin a, ∑ y : Fin r ⊕ Fin b,
        if x.isRight ∧ y.isLeft then 1 else 0 :=
      Fintype.sum_equiv u _ _ fun _ => Fintype.sum_equiv v _ _ fun _ => rfl
    _ = _ := by simp [Fintype.sum_sum_type, Sum.isRight, Sum.isLeft]

end GlobalResolutions.Kernel.TimeShuffle.Raw.Cut
