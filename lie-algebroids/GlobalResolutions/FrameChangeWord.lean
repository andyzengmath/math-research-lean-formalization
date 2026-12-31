module

public import GlobalResolutions.TwistDegrees
public import Mathlib.Data.Fin.Tuple.Basic

@[expose] public section

/-!
# Joining two words at a change of frame
-/

open GlobalResolutions.Kernel.Twist

namespace GlobalResolutions.Kernel.Bar.FrameChange

variable {k : ℕ} {A : Type*}

/-- At position i the primed occurrence is followed by the original
occurrence of the same object. Other objects occur once. -/
def objects (a a' : Fin (k + 1) → A) (i : Fin (k + 1)) (j : Fin (k + 2)) : A :=
  if h : j.val ≤ i.val then a' ⟨j.val, by omega⟩ else a ⟨j.val - 1, by omega⟩

/-- The arrows below i belong to the primed word. Insert g at i. -/
def arrows (a a' : Fin k → A) (g : Fin (k + 1) → A) (i : Fin (k + 1)) :
    Fin (k + 1) → A :=
  i.insertNth (g i) (fun j => if j.castSucc < i then a' j else a j)

/-- The primed prefix, comparison arrow and original suffix, with their structure forms. -/
def word (f f' : Input k → A) (g : Fin (k + 1) → A) (i : Fin (k + 1)) :
    Input (k + 1) → A :=
  Sum.elim (objects (fun j => f (.inl j)) (fun j => f' (.inl j)) i)
    (arrows (fun j => f (.inr j)) (fun j => f' (.inr j)) g i)

/-- The inserted morphism has total degree zero. -/
def degrees (m : Fin k → ℤ) (i : Fin (k + 1)) : Fin (k + 1) → ℤ :=
  i.insertNth 0 m

variable (m : Fin k → ℤ)
    (f f' : Input k → A) (g : Fin (k + 1) → A)

theorem degrees_source : degrees m 0 ∘ Fin.succ = m := by
  funext j
  rw [Function.comp_apply, degrees, ← Fin.succAbove_zero_apply j, Fin.insertNth_apply_succAbove]

theorem degrees_target : degrees m (Fin.last k) ∘ Fin.castSucc = m := by
  funext j
  rw [Function.comp_apply, degrees, ← Fin.succAbove_last_apply j, Fin.insertNth_apply_succAbove]

/-- Dropping the source arrow and its source object leaves the original word. -/
theorem word_source :
    (fun i => word f f' g 0 (Sum.map Fin.succ Fin.succ i)) = f := by
  funext i
  cases i with
  | inl j =>
    simp [word, objects]
  | inr j =>
    simp only [word, Sum.map_inr, Sum.elim_inr]
    rw [arrows, ← Fin.succAbove_zero_apply j, Fin.insertNth_apply_succAbove]
    simp

/-- Dropping the target arrow and its target object leaves the primed word. -/
theorem word_target :
    (fun i => word f f' g (Fin.last k) (Sum.map Fin.castSucc Fin.castSucc i)) = f' := by
  funext i
  cases i with
  | inl j =>
    simp [word, objects, Nat.le_of_lt_succ j.isLt]
  | inr j =>
    simp only [word, Sum.map_inr, Sum.elim_inr]
    rw [arrows, ← Fin.succAbove_last_apply j, Fin.insertNth_apply_succAbove]
    simp

end GlobalResolutions.Kernel.Bar.FrameChange
