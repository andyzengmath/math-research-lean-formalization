module

public import GlobalResolutions.TwistBlocks

@[expose] public section

/-!
# The insertion exponent

In the twisted Taylor word, the letters to the right of `φₐ` are the
`a - 1` earlier morphisms and all structure inputs in blocks `0` through
`a - 1`. This gives the integer exponent before reduction modulo two.
-/

namespace GlobalResolutions.Kernel.Twist

variable {k : ℕ}

/-- Unsuspended total degree. Every structure letter has degree one.
The morphism `φₐ` uses the zero-based index `a - 1`. -/
def slotDegree (j : Fin (k + 1) → ℕ) (m : Fin k → ℤ)
    (i : Fin (blocks j).length) : ℤ :=
  if h : isMap (blocks j) i = true then
    m ⟨rank (blocks j) i, by simpa only [count_blocks] using rank_lt (blocks j) i h⟩
  else 1

/-- The exponent χ in the twisted Taylor formula. -/
def chi (j : Fin (k + 1) → ℕ) (m : Fin k → ℤ) : ℤ :=
  ∑ a : Fin k, (m a - 1) * ∑ i : Fin (k + 1) with i.val ≤ a.val, (j i : ℤ)

private def sumMaps (l : List Bool) (f : ℕ → ℕ → ℤ) : ℤ :=
  ∑ i : Fin l.length, if isMap l i = true then f (rank l i) (l.length - (i.val + 1)) else 0

private theorem sumMaps_cons (b : Bool) (l : List Bool) (f : ℕ → ℕ → ℤ) :
    sumMaps (b :: l) f =
      (if b = true then f (l.count true) l.length else 0) + sumMaps l f := by
  unfold sumMaps
  refine (Fin.sum_univ_succ (n := l.length) (fun i => if isMap (b :: l) i = true then
    f (rank (b :: l) i) ((b :: l).length - (i.val + 1)) else 0)).trans ?_
  have head : isMap (b :: l) 0 = b := rfl
  have tail : ∀ i : Fin l.length, isMap (b :: l) i.succ = isMap l i := fun _ => rfl
  have rank_head : rank (b :: l) 0 = l.count true := rfl
  have rank_tail : ∀ i : Fin l.length, rank (b :: l) i.succ = rank l i := fun _ => rfl
  simp only [head, tail, rank_head, rank_tail, List.length_cons, Fin.val_zero, Fin.val_succ,
    Nat.succ_sub_succ_eq_sub, Nat.sub_zero]

private theorem sumMaps_replicate (n : ℕ) (l : List Bool) (f : ℕ → ℕ → ℤ) :
    sumMaps (List.replicate n false ++ l) f = sumMaps l f := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, sumMaps_cons, ih]

private theorem prefix_castSucc (j : Fin (k + 2) → ℕ) (a : Fin k) :
    (∑ i : Fin (k + 2) with i.val ≤ a.castSucc.val, j i) =
      ∑ i : Fin (k + 1) with i.val ≤ a.val, j i.castSucc := by
  rw [Finset.sum_filter, Fin.sum_univ_castSucc, Finset.sum_filter]
  simp only [Fin.val_last, Fin.val_castSucc, ite_eq_right (show ¬ k + 1 ≤ a.val by omega),
    Nat.add_zero]

private theorem prefix_last (j : Fin (k + 2) → ℕ) :
    (∑ i : Fin (k + 2) with i.val ≤ (Fin.last k).val, j i) =
      ∑ i : Fin (k + 1), j i.castSucc := by
  rw [Finset.sum_filter, Fin.sum_univ_castSucc]
  simp only [Fin.val_last, Fin.val_castSucc, ite_eq_right (Nat.not_succ_le_self k), Nat.add_zero]
  exact Finset.sum_congr rfl fun i _ => ite_eq_left (Nat.le_of_lt_succ i.isLt)

/-- Evaluate any weight on morphism slots, tracking both their source index
and the total number of letters to their right. -/
private theorem sumMaps_blocks (j : Fin (k + 1) → ℕ) (f : ℕ → ℕ → ℤ) :
    sumMaps (blocks j) f =
      ∑ a : Fin k, f a.val (a.val + ∑ i : Fin (k + 1) with i.val ≤ a.val, j i) := by
  induction k with
  | zero =>
    rw [blocks, ← List.append_nil (List.replicate (j 0) false), sumMaps_replicate]
    simp [sumMaps]
  | succ k ih =>
    rw [blocks, sumMaps_replicate, sumMaps_cons, ite_eq_left rfl, count_blocks, length_blocks, ih]
    conv_rhs => rw [Fin.sum_univ_castSucc]
    simp_rw [prefix_castSucc, prefix_last]
    rw [add_comm]
    rfl

private def suspended (m : Fin k → ℤ) (a : ℕ) : ℤ :=
  if h : a < k then m ⟨a, h⟩ - 1 else 0

private theorem sum_slotDegree (j : Fin (k + 1) → ℕ) (m : Fin k → ℤ) (g : ℕ → ℤ) :
    (∑ i, g ((blocks j).length - (i.val + 1)) * (slotDegree j m i - 1)) =
      ∑ a : Fin k, g (a.val + ∑ i : Fin (k + 1) with i.val ≤ a.val, j i) * (m a - 1) := by
  calc
    _ = sumMaps (blocks j) (fun a w => g w * suspended m a) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : isMap (blocks j) i = true
      · have ha : rank (blocks j) i < k := by
          simpa only [count_blocks] using rank_lt (blocks j) i h
        simp [slotDegree, h, suspended, ha]
      · simp [slotDegree, h]
    _ = _ := by
      rw [sumMaps_blocks]
      simp [suspended]

/-- Structure letters have suspended degree zero. -/
theorem sum_slotDegree_sub_one (j : Fin (k + 1) → ℕ) (m : Fin k → ℤ) :
    (∑ i, (slotDegree j m i - 1)) = ∑ a, (m a - 1) := by
  simpa using sum_slotDegree j m (fun _ => 1)

/-- The unsuspension exponent after inserting all structure blocks
differs from that of the bare morphism word by exactly χ. -/
theorem weighted_slotDegree_sub_one (j : Fin (k + 1) → ℕ) (m : Fin k → ℤ) :
    (∑ i, (((blocks j).length - (i.val + 1) : ℕ) : ℤ) * (slotDegree j m i - 1)) =
      (∑ a : Fin k, (a.val : ℤ) * (m a - 1)) + chi j m := by
  rw [sum_slotDegree j m (fun n => (n : ℤ))]
  simp_rw [Nat.cast_add, Nat.cast_sum, add_mul]
  rw [Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

end GlobalResolutions.Kernel.Twist
