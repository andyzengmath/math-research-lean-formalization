module

public import GlobalResolutions.AssignedProduct

@[expose] public section

/-!
# Ordered axes on a face

Index the time directions before the heights. On a time face, the first
height moves into the position formerly occupied by the last time. The
comparisons below keep the orientation when a coordinate is omitted.
-/

noncomputable section

namespace GlobalResolutions.Kernel.Stokes

variable {N n d m : ℕ}

/-- The ordered basis from the shuffle definition, indexed by a single ordinal. -/
def axes (N d : ℕ) : Fin (N + d) → Times N × Times d :=
  TimeShuffle.direction ∘ finSumFinEquiv.symm

theorem axes_time (d : ℕ) (i : Fin N) :
    axes N d (i.castAdd d) = (Pi.single i 1, 0) := by
  rw [← finSumFinEquiv_apply_left, axes, Function.comp_apply, Equiv.symm_apply_apply]
  rfl

theorem axes_height (N : ℕ) (i : Fin d) :
    axes N d (i.natAdd N) = (0, Pi.single i 1) := by
  rw [← finSumFinEquiv_apply_right, axes, Function.comp_apply, Equiv.symm_apply_apply]
  rfl

/-- One fewer time and all heights, in their original order. -/
def timeOrder (n m : ℕ) : Fin n ⊕ Fin (m + 1) ≃ Fin (n + 1 + m) :=
  finSumFinEquiv.trans (finCongr (Nat.succ_add n m).symm)

theorem timeOrder_left (m : ℕ) (a : Fin n) :
    (timeOrder n m (.inl a)).val = a.val := rfl

theorem timeOrder_right (n : ℕ) (b : Fin (m + 1)) :
    (timeOrder n m (.inr b)).val = n + b.val := rfl

/-- Basis on the parameter space of a time face. -/
def timeAxes (n m : ℕ) : Fin (n + 1 + m) → Times n × Times (m + 1) :=
  TimeShuffle.direction ∘ (timeOrder n m).symm

theorem timeAxes_apply (a : Fin n ⊕ Fin (m + 1)) :
    timeAxes n m (timeOrder n m a) = TimeShuffle.direction a := by
  simp [timeAxes]

/-- Omit a time in the coordinate expression for the exterior derivative. -/
def omitTime (m : ℕ) (i : Fin (n + 1)) :
    Fin (n + 1 + m) → Times (n + 1) × Times (m + 1) :=
  (i.castAdd (m + 1)).removeNth (axes (n + 1) (m + 1))

theorem omitTime_left (m : ℕ) (i : Fin (n + 1)) (a : Fin n) :
    omitTime m i (timeOrder n m (.inl a)) = (Pi.single (i.succAbove a) 1, 0) := by
  rw [omitTime, Fin.removeNth_apply, ← axes_time (m + 1) (i.succAbove a)]
  congr 1
  by_cases h : a.castSucc < i
  · rw [Fin.succAbove_of_castSucc_lt _ _ h, Fin.succAbove_of_castSucc_lt]
    · apply Fin.ext
      rfl
    · exact h
  · rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt h), Fin.succAbove_of_le_castSucc]
    · apply Fin.ext
      rfl
    · exact le_of_not_gt h

theorem omitTime_right (i : Fin (n + 1)) (b : Fin (m + 1)) :
    omitTime m i (timeOrder n m (.inr b)) = (0, Pi.single b 1) := by
  rw [omitTime, Fin.removeNth_apply, ← axes_height (n + 1) b,
    Fin.succAbove_of_le_castSucc]
  · congr 1
    apply Fin.ext
    simp only [Fin.val_succ, timeOrder_right, Fin.val_natAdd]
    omega
  · change i.val ≤ n + b.val
    omega

/-- Omit one height, preserving all time directions. -/
def omitHeight (N : ℕ) (j : Fin (m + 1)) :
    Fin (N + m) → Times N × Times (m + 1) :=
  (j.natAdd N).removeNth (axes N (m + 1))

theorem omitHeight_left (j : Fin (m + 1)) (a : Fin N) :
    omitHeight N j (a.castAdd m) = (Pi.single a 1, 0) := by
  rw [omitHeight, Fin.removeNth_apply, ← axes_time (m + 1) a,
    Fin.succAbove_of_castSucc_lt]
  · rfl
  · change a.val < N + j.val
    omega

theorem omitHeight_right (N : ℕ) (j : Fin (m + 1)) (b : Fin m) :
    omitHeight N j (b.natAdd N) = (0, Pi.single (j.succAbove b) 1) := by
  rw [omitHeight, Fin.removeNth_apply, ← axes_height N (j.succAbove b)]
  congr 1
  by_cases h : b.castSucc < j
  · rw [Fin.succAbove_of_castSucc_lt _ _ h, Fin.succAbove_of_castSucc_lt]
    · rfl
    · exact Nat.add_lt_add_left h N
  · rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt h), Fin.succAbove_of_le_castSucc]
    · apply Fin.ext
      rfl
    · exact Nat.add_le_add_left (le_of_not_gt h) N

end GlobalResolutions.Kernel.Stokes
