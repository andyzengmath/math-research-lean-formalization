module

public import GlobalResolutions.RaisedArguments
public import GlobalResolutions.BlockShuffle

@[expose] public section

/-!
# Degrees and positions at a merger

Two adjacent rows become one row, including when either has no
arguments. The resulting degree is the full sum.
-/

namespace GlobalResolutions.Kernel.TimeShuffle.Raw

variable {n : ℕ}

/-- Add the ordinary degrees of adjacent letters and keep the other rows in order. -/
def mergedDegree (q : Fin (n + 1) → ℕ) (i j : Fin n) : ℕ :=
  if j = i then q i.castSucc + q i.succ else q (i.succ.succAbove j)

@[simp] theorem mergedDegree_self (q : Fin (n + 1) → ℕ) (i : Fin n) :
    mergedDegree q i i = q i.castSucc + q i.succ :=
  ite_eq_left rfl

theorem mergedDegree_ne (q : Fin (n + 1) → ℕ) {i j : Fin n} (hj : j ≠ i) :
    mergedDegree q i j = q (i.succ.succAbove j) :=
  ite_eq_right hj

theorem mergedDegree_eq_add (q : Fin (n + 1) → ℕ) (i j : Fin n) :
    mergedDegree q i j = q (i.succ.succAbove j) + if j = i then q i.succ else 0 := by
  by_cases h : j = i <;> simp [mergedDegree, h]

/-- View a label of a two-block shuffle as a position in the merged row. -/
def mergedPos (q : Fin (n + 1) → ℕ) (i : Fin n) :
    Fin (q i.castSucc + q i.succ) → Fin (mergedDegree q i i) :=
  Fin.cast (mergedDegree_self q i).symm

theorem strictMono_mergedPos (q : Fin (n + 1) → ℕ) (i : Fin n) :
    StrictMono (mergedPos q i) :=
  Fin.cast_strictMono _

end GlobalResolutions.Kernel.TimeShuffle.Raw
