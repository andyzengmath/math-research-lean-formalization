module

public import GlobalResolutions.BarChangeCases
public import Mathlib.Data.Fin.Tuple.Basic

@[expose] public section

/-!
# Reading the input chain after a bar operation

A structure change duplicates one object, a change at a morphism
preserves every object, and composition skips the intermediate object.
The formulas act on arbitrary labels and on the integer degree sequence.
-/

open GlobalResolutions.Kernel.Twist

namespace GlobalResolutions.Kernel.Bar.Change

variable {n k : ℕ} {V : Type*}

/-- Acting on one morphism leaves all other labels unchanged. -/
theorem dMap_replace (a : Fin (n + 1)) (f : Input (n + 1) → V) (v : V) :
    (dMap a).replace f v = Function.update f (.inr a) v := by
  funext i
  change Input (n + 1) at i
  cases i with
  | inl i =>
    rw [Function.update_of_ne (by simp)]
    change f (.inl (oldObject (n := n) (c := 1) rfl a i)) = _
    congr 2
    apply Fin.ext
    simp only [oldObject]
    split <;> omega
  | inr i =>
    by_cases h : i = a
    · subst i
      rw [Function.update_self]
      exact (dMap a).1.replace_at _ f v
    · rw [Function.update_of_ne (by simpa using h)]
      change (origin (n := n) (c := 1) rfl a (.inr i)).elim v f = _
      rw [origin, dite_eq_right h, Option.elim_some]
      congr 2
      apply Fin.ext
      simp only [oldMorphism]
      split <;> omega

theorem dMap_degrees (a : Fin (n + 1)) (m : Fin (n + 1) → ℤ) (d : ℤ) :
    (dMap a).degrees m d = Function.update m a d := by
  funext i
  change Fin (n + 1) at i
  change (dMap a).replace (inputDegree m) d (.inr i) = _
  rw [dMap_replace]
  change Function.update (inputDegree m) (.inr a) d (.inr i) = _
  by_cases h : i = a <;> simp [h, inputDegree]

/-- A new letter at object a duplicates that object and occupies morphism rank a. -/
theorem dStruct_replace (a : Fin (k + 1)) (f : Input k → V) (v : V) :
    (dStruct a).replace f v =
      Sum.elim (fun i => f (.inl (a.predAbove i)))
        (a.insertNth (α := fun _ => V) v (fun j => f (.inr j))) := by
  funext i
  change Input (k + 1) at i
  cases i with
  | inl i =>
    change f (.inl (oldObject (n := k) (c := 0) rfl a i)) = f (.inl (a.predAbove i))
    congr 2
    apply Fin.ext
    rcases le_or_gt i a.castSucc with h | h
    · rw [Fin.predAbove_of_le_castSucc _ _ h, Fin.coe_castPred]
      simp [oldObject, show i.val ≤ a.val from h]
    · rw [Fin.predAbove_of_castSucc_lt _ _ h, Fin.val_pred]
      simp [oldObject, (show a.val < i.val from h).not_ge]
  | inr i =>
    rw [Sum.elim_inr]
    change (origin (n := k) (c := 0) rfl a (.inr i)).elim v f = _
    refine Fin.succAboveCases a ?_ (fun j => ?_) i
    · simp [origin]
    · rw [Fin.insertNth_apply_succAbove, origin,
        dite_eq_right (Fin.succAbove_ne _ _), Option.elim_some]
      congr 2
      apply Fin.ext
      simp only [oldMorphism, Fin.succAbove]
      split_ifs <;>
        simp_all only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ, not_true_eq_false] <;> omega

theorem dStruct_degrees (a : Fin (k + 1)) (m : Fin k → ℤ) (d : ℤ) :
    (dStruct a).degrees m d = a.insertNth (α := fun _ => ℤ) d m := by
  funext i
  change Fin (k + 1) at i
  change (dStruct a).replace (inputDegree m) d (.inr i) = _
  rw [dStruct_replace]
  rfl

/-- Composing at rank a discards the intermediate object and updates the lower
of the two old morphism ranks with the composite. -/
theorem mapPair_replace (a : Fin (n + 1)) (f : Input (n + 2) → V) (v : V) :
    (mapPair (k := n + 2) a).replace f v =
      Sum.elim (fun i => f (.inl (a.succ.castSucc.succAbove i)))
        (Function.update (fun i => f (.inr (a.succ.succAbove i))) a v) := by
  funext i
  change Input (n + 1) at i
  cases i with
  | inl i =>
    change f (.inl (oldObject (n := n) (c := 2) rfl a i)) =
      f (.inl (a.succ.castSucc.succAbove i))
    congr 2
    apply Fin.ext
    simp only [oldObject, Fin.succAbove]
    split_ifs <;> simp_all only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] <;> omega
  | inr i =>
    rw [Sum.elim_inr]
    by_cases h : i = a
    · subst i
      rw [Function.update_self]
      exact (mapPair (k := n + 2) a).1.replace_at _ f v
    · rw [Function.update_of_ne h]
      change (origin (n := n) (c := 2) rfl a (.inr i)).elim v f = _
      rw [origin, dite_eq_right h, Option.elim_some]
      congr 2
      apply Fin.ext
      simp only [oldMorphism, Fin.succAbove]
      split_ifs <;> simp_all only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] <;> omega

theorem mapPair_degrees (a : Fin (n + 1)) (m : Fin (n + 2) → ℤ) (d : ℤ) :
    (mapPair (k := n + 2) a).degrees m d = Function.update (m ∘ a.succ.succAbove) a d := by
  funext i
  change Fin (n + 1) at i
  change (mapPair (k := n + 2) a).replace (inputDegree m) d (.inr i) = _
  rw [mapPair_replace]
  rfl

end GlobalResolutions.Kernel.Bar.Change
