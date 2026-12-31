module

public import GlobalResolutions.ZeroFormSlot

@[expose] public section

/-!
# The marked argument of a differentiated letter

All rows retain their order. The marked row skips one argument,
and every retained label skips one axis in the joint list.
-/

namespace GlobalResolutions.Kernel.TimeShuffle.Raw

variable {N m : ℕ}

/-- Increase the ordinary degree in the differentiated slot. -/
def raised (q : Fin N → ℕ) (i : Fin N) : Fin N → ℕ :=
  Function.update q i (q i + 1)

@[simp] theorem raised_self (q : Fin N → ℕ) (i : Fin N) :
    raised q i i = q i + 1 :=
  Function.update_self _ _ _

theorem raised_ne (q : Fin N → ℕ) {i j : Fin N} (hj : j ≠ i) :
    raised q i j = q j :=
  Function.update_of_ne hj _ _

/-- A shuffle with each row in increasing order. -/
abbrev SortedAssignment (q : Fin N → ℕ) (m : ℕ) :=
  {e : Assignment q m // Increasing e}

variable {q : Fin N → ℕ}

/-- Ordinal label of an argument in the time-first list of vectors. -/
def label (e : Assignment q m) (i : Fin N) (b : Fin (q i)) : Fin (N + m) :=
  finSumFinEquiv (e ⟨i, b⟩)

/-- View a position of the differentiated letter as a position in the new row. -/
def raisedPos (q : Fin N → ℕ) (i : Fin N) (b : Fin (q i + 1)) : Fin (raised q i i) :=
  Fin.cast (raised_self q i).symm b

/-- An old argument skips the new position in row `i`. -/
def retainPos (q : Fin N → ℕ) (i : Fin N) (h : Fin (q i + 1))
    (j : Fin N) (b : Fin (q j)) : Fin (raised q i j) :=
  if hj : j = i then Fin.cast (congrArg (raised q i) hj.symm)
    (raisedPos q i (h.succAbove (Fin.cast (congrArg q hj) b)))
  else Fin.cast (raised_ne q hj).symm b

@[simp] theorem retainPos_self (i : Fin N) (h : Fin (q i + 1)) (b : Fin (q i)) :
    retainPos q i h i b = raisedPos q i (h.succAbove b) := by
  simp [retainPos]

theorem retainPos_ne {i j : Fin N} (h : Fin (q i + 1)) (hj : j ≠ i) (b : Fin (q j)) :
    retainPos q i h j b = Fin.cast (raised_ne q hj).symm b := by
  simp [retainPos, hj]

/-- A marked enlarged assignment adds the missing axis `a` at position `h`. -/
def Inserts (i : Fin N) (a : Fin (N + m + 1)) (e : Assignment q m)
    (u : Assignment (raised q i) (m + 1)) (h : Fin (q i + 1)) : Prop :=
  label u i (raisedPos q i h) = a ∧
    ∀ j b, label u j (retainPos q i h j b) = a.succAbove (label e j b)

end GlobalResolutions.Kernel.TimeShuffle.Raw
