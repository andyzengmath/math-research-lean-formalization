module

public import GlobalResolutions.StokesAxes

@[expose] public section

/-!
# Axes and slots on a collision face

The shorter time list and all height coordinates use the same ordinal
labels as the arguments on the face. The two adjacent slots share a time.
-/

namespace GlobalResolutions.Kernel.TimeShuffle.Raw

variable {n m : ℕ}

/-- Read the basis on the face in time-first order. -/
def faceAxis (n m : ℕ) : Fin (n + 1) ⊕ Fin m ≃ Fin n ⊕ Fin (m + 1) :=
  finSumFinEquiv.trans (Stokes.timeOrder n m).symm

theorem faceAxis_val (z : Fin (n + 1) ⊕ Fin m) :
    (finSumFinEquiv (faceAxis n m z)).val = (finSumFinEquiv z).val := by
  simp [faceAxis, Stokes.timeOrder]

theorem faceAxis_lt_iff (z w : Fin (n + 1) ⊕ Fin m) :
    finSumFinEquiv (faceAxis n m z) < finSumFinEquiv (faceAxis n m w) ↔
      finSumFinEquiv z < finSumFinEquiv w := by
  rw [Fin.lt_def, faceAxis_val, faceAxis_val]
  rfl

theorem faceAxis_direction (z : Fin (n + 1) ⊕ Fin m) :
    Stokes.timeAxes n m (finSumFinEquiv z) = direction (faceAxis n m z) := rfl

/-- Duplicate slot i at its successor to read the longer word on this face. -/
def foldSlot (i : Fin n) : Fin (n + 1) → Fin n :=
  i.succ.insertNth i (fun j : Fin n => j)

@[simp] theorem foldSlot_right (i : Fin n) : foldSlot i i.succ = i := by
  rw [foldSlot, Fin.insertNth_apply_same]

@[simp] theorem foldSlot_retain (i j : Fin n) : foldSlot i (i.succ.succAbove j) = j := by
  rw [foldSlot, Fin.insertNth_apply_succAbove]

@[simp] theorem foldSlot_left (i : Fin n) : foldSlot i i.castSucc = i := by
  simpa using foldSlot_retain i i

end GlobalResolutions.Kernel.TimeShuffle.Raw
