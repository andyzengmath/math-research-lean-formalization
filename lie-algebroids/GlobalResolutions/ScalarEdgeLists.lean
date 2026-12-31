module

public import Mathlib.Data.List.OfFn

@[expose] public section

/-!
# The two lists around a marked edge letter

Replacing one letter or merging two neighbors preserves the surrounding
lists. Entries may repeat.
-/

namespace GlobalResolutions.Kernel.TimeShuffle.Raw.Edge

variable {B : Type*} {n : ℕ}

def before (v : Fin (n + 1) → B) (i : Fin (n + 1)) : List B :=
  (List.ofFn v).take i.val

def after (v : Fin (n + 1) → B) (i : Fin (n + 1)) : List B :=
  (List.ofFn v).drop (i.val + 1)

private theorem split_changed {s : ℕ} (v : Fin (n + s) → B) (w : Fin n → B) (i : Fin n)
    (left : ∀ j, j < i → w j = v (j.castAdd s))
    (right : ∀ j, i < j → w j = v (j.addNat s)) :
    List.ofFn w = (List.ofFn v).take i.val ++ w i :: (List.ofFn v).drop (i.val + 1 + s) := by
  have hl : (List.ofFn w).take i.val = (List.ofFn v).take i.val := by
    refine List.ext_getElem (by simp only [List.length_take, List.length_ofFn]; omega)
      fun j hj _ => ?_
    rw [List.getElem_take, List.getElem_take, List.getElem_ofFn, List.getElem_ofFn]
    rw [List.length_take] at hj
    exact left _ (lt_min_iff.mp hj).1
  have hr : (List.ofFn w).drop (i.val + 1) = (List.ofFn v).drop (i.val + 1 + s) := by
    refine List.ext_getElem (by simp only [List.length_drop, List.length_ofFn]; omega)
      fun j _ _ => ?_
    rw [List.getElem_drop, List.getElem_drop, List.getElem_ofFn, List.getElem_ofFn]
    refine (right _ ?_).trans (congrArg v (Fin.ext ?_))
    · exact (Nat.lt_succ_self i.val).trans_le (Nat.le_add_right _ _)
    · exact Nat.add_right_comm _ _ _
  have hi : i.val < (List.ofFn w).length := by simp
  refine (List.take_append_drop i.val (List.ofFn w)).symm.trans ?_
  rw [List.drop_eq_getElem_cons hi, List.getElem_ofFn, hl, hr]

theorem replace_list (v w : Fin (n + 1) → B) (i : Fin (n + 1))
    (h : ∀ j, j ≠ i → w j = v j) :
    List.ofFn w = before v i ++ w i :: after v i :=
  split_changed (s := 0) v w i (fun j hj => h j hj.ne) (fun j hj => h j hj.ne')

theorem merged_list (v : Fin (n + 1) → B) (w : Fin n → B) (i : Fin n)
    (h : ∀ j, j ≠ i → w j = v (i.succ.succAbove j)) :
    List.ofFn w = before v i.castSucc ++ w i :: after v i.succ := by
  refine split_changed (s := 1) v w i ?_ ?_
  · intro j hj
    rw [h j hj.ne, Fin.succAbove_succ_of_le _ _ hj.le]
    rfl
  · intro j hj
    rw [h j hj.ne', Fin.succAbove_succ_of_lt _ _ hj, Fin.addNat_one]

theorem before_succ (v : Fin (n + 1) → B) (i : Fin n) :
    before v i.succ = before v i.castSucc ++ [v i.castSucc] := by
  rw [before, before, Fin.val_succ, List.take_succ_eq_append_getElem
    (by rw [List.length_ofFn]; exact Nat.lt_succ_of_lt i.isLt), List.getElem_ofFn]
  rfl

theorem after_castSucc (v : Fin (n + 1) → B) (i : Fin n) :
    after v i.castSucc = v i.succ :: after v i.succ := by
  rw [after, after, List.drop_eq_getElem_cons
    (by rw [List.length_ofFn]; exact Nat.succ_lt_succ i.isLt), List.getElem_ofFn]
  rfl

theorem before_last (v : Fin (n + 1) → B) :
    before v (Fin.last n) = List.ofFn (v ∘ Fin.castSucc) := by
  rw [before, Fin.val_last, List.ofFn_succ_last, List.take_left' List.length_ofFn]
  rfl

theorem after_zero (v : Fin (n + 1) → B) :
    after v 0 = List.ofFn (v ∘ Fin.succ) := by
  rw [after, Fin.val_zero, List.ofFn_succ, List.drop_succ_cons, List.drop_zero]
  rfl

end GlobalResolutions.Kernel.TimeShuffle.Raw.Edge
