module

public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-!
# Slots in the twisted Taylor expansion

Read the blocks from object `k` down to object `0`. A structure slot is
`false`, and a morphism slot is `true`. At each position the morphisms in
the suffix determine the object index or the source index of the morphism.
-/

namespace GlobalResolutions.Kernel.Twist

/-- The skeleton of the word in the twisted Taylor formula, including
the object case when the arity is zero. -/
def blocks : {k : ℕ} → (Fin (k + 1) → ℕ) → List Bool
  | 0, j => List.replicate (j 0) false
  | k + 1, j => List.replicate (j (Fin.last (k + 1))) false ++
      true :: blocks (fun i : Fin (k + 1) => j i.castSucc)

theorem blocks_injective (k : ℕ) : Function.Injective (@blocks k) := by
  induction k with
  | zero =>
    intro j j' h
    have eq := congrArg List.length h
    simp only [blocks, List.length_replicate] at eq
    funext i
    rw [show i = 0 by omega]
    exact eq
  | succ k ih =>
    intro j j' h
    rw [blocks, blocks] at h
    have last := congrArg (List.idxOf true) h
    simp [List.idxOf_append] at last
    rw [last] at h
    have rest := ih (List.cons.inj (List.append_cancel_left h)).2
    funext a
    exact Fin.lastCases last (fun i => congrFun rest i) a

variable {k : ℕ}

theorem count_blocks (j : Fin (k + 1) → ℕ) : (blocks j).count true = k := by
  induction k with
  | zero => simp [blocks, List.count_replicate]
  | succ k ih => simp [blocks, List.count_replicate, ih]

theorem length_blocks (j : Fin (k + 1) → ℕ) :
    (blocks j).length = k + ∑ i, j i := by
  induction k with
  | zero => simp [blocks]
  | succ k ih =>
    rw [blocks, List.length_append, List.length_replicate, List.length_cons, ih,
      Fin.sum_univ_castSucc j]
    omega

/-- Is this position a morphism? -/
def isMap (l : List Bool) (i : Fin l.length) : Bool := l.get i

/-- Number of morphisms to the right of this slot. -/
def rank (l : List Bool) (i : Fin l.length) : ℕ :=
  (l.drop (i.val + 1)).count true

theorem rank_le (l : List Bool) (i : Fin l.length) : rank l i ≤ l.count true :=
  (List.drop_sublist (i.val + 1) l).count_le true

theorem rank_lt (l : List Bool) (i : Fin l.length) (h : isMap l i = true) :
    rank l i < l.count true := by
  have h' := (List.drop_sublist i.val l).count_le true
  change l[i.val] = true at h
  rw [List.drop_eq_getElem_cons i.isLt, h, List.count_cons_self] at h'
  exact h'

theorem card_maps (l : List Bool) :
    (Finset.univ.filter (fun i : Fin l.length => isMap l i = true)).card =
      l.count true := by
  rw [Finset.card_filter]
  induction l with
  | nil => simp
  | cons b l ih =>
    refine (Fin.sum_univ_succ (n := l.length)
      (fun i => if isMap (b :: l) i = true then (1 : ℕ) else 0)).trans ?_
    change (if b = true then 1 else 0) + (∑ i, if isMap l i = true then 1 else 0) = _
    simp only [ih, Nat.add_comm, List.count_cons, beq_iff_eq]

end GlobalResolutions.Kernel.Twist
