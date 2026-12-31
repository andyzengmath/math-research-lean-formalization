module

public import GlobalResolutions.FunctionInterpose

@[expose] public section

/-!
# One slot in an indexed word

Removing or replacing a marked argument on the index set agrees
with the corresponding operation on the list.
-/

namespace GlobalResolutions.Kernel.Bar.FunctionWord

variable {B : Type*} {n : ℕ}

private theorem erase_ofFn (v : Fin (n + 1) → B) (i : Fin (n + 1)) :
    List.ofFn (v ∘ i.succAbove) = (List.ofFn v).eraseIdx i.val := by
  refine List.ext_getElem (by simp [List.length_eraseIdx]; omega) fun j hj _ => ?_
  rw [List.getElem_eraseIdx, List.getElem_ofFn, Function.comp_apply]
  split
  · rename_i h
    rw [Fin.succAbove_of_castSucc_lt i _ (by exact h), List.getElem_ofFn]
    rfl
  · rename_i h
    rw [Fin.succAbove_of_le_castSucc i _ (by exact le_of_not_gt h), List.getElem_ofFn]
    rfl

/-- One indexing supports both deletion of the slot and replacement of its value. -/
theorem index_slot (l r : List B) (a : B) :
    ∃ (n : ℕ) (i : Fin (n + 1)) (v : Fin (n + 1) → B),
      i.val = l.length ∧ List.ofFn v = l ++ a :: r ∧ v i = a ∧
      List.ofFn (v ∘ i.succAbove) = l ++ r ∧
      ∀ b, List.ofFn (Function.update v i b) = l ++ b :: r := by
  have hn : ∃ (m : ℕ) (v : Fin m → B), List.ofFn v = l ++ a :: r :=
    ⟨_, _, List.ofFn_get _⟩
  obtain ⟨m, v, hv⟩ := hn
  have hm := congrArg List.length hv
  simp only [List.length_ofFn, List.length_append, List.length_cons] at hm
  cases m with
  | zero => omega
  | succ n =>
    let i : Fin (n + 1) := ⟨l.length, by omega⟩
    have hi : i.val = l.length := rfl
    have ha : v i = a := by
      have h := getElem_congr hv hi (by rw [List.length_ofFn]; exact i.isLt)
      rw [List.getElem_ofFn, List.getElem_append_right le_rfl] at h
      simp only [Nat.sub_self, List.getElem_cons_zero] at h
      exact h
    have hdrop : (List.ofFn v).drop (i.val + 1) = r := by
      rw [hi, hv, ← List.drop_drop, List.drop_left, List.drop_succ_cons, List.drop_zero]
    refine ⟨n, i, v, hi, hv, ha, ?_, fun b => ?_⟩
    · rw [erase_ofFn, List.eraseIdx_eq_take_drop_succ, hdrop, hi, hv, List.take_left]
    · rw [split_ofFn v _ i (fun _ h => Function.update_of_ne h _ _),
        Function.update_self, hdrop, hi, hv, List.take_left]

end GlobalResolutions.Kernel.Bar.FunctionWord
