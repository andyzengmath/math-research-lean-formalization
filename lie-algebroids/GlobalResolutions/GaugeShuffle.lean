module

public import GlobalResolutions.OrderedWedge
public import Mathlib.Order.Preorder.Finite

@[expose] public section

/-!
# A one-form in an ordered wedge

The singleton chooses its argument. The other row lists the remaining
arguments in order, so only crossings with the chosen argument contribute.
-/

open scoped Classical

namespace GlobalResolutions.Kernel.Bar

open BlockShuffle

variable {b : ℕ}

private theorem remaining {i : Fin (b + 1)} {f : Fin b → Fin (b + 1)} (hf : StrictMono f)
    (hi : ∀ j, f j ≠ i) : f = i.succAbove := by
  choose u hu using fun j => Fin.exists_succAbove_eq (hi j)
  have h : StrictMono u := by
    intro j k hjk
    rw [← (Fin.strictMono_succAbove i).lt_iff_lt, hu, hu]
    exact hf hjk
  rw [h.eq_id] at hu
  exact (funext hu).symm

private theorem disjoint_rows {a : ℕ} (s : BlockShuffle a b) (i : Fin a) (j : Fin b) :
    s.first i ≠ s.second j := by
  have h : Fin.castAdd b i < Fin.natAdd a j :=
    Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)
  exact s.val.injective.ne h.ne

private theorem left_row (s : BlockShuffle 1 b) (j : Fin b) :
    Fin.cast (Nat.add_comm 1 b) (s.second j) =
      (Fin.cast (Nat.add_comm 1 b) (s.first 0)).succAbove j := by
  have h : StrictMono s.second := s.property.2
  exact congrFun (remaining ((Fin.cast_strictMono (Nat.add_comm 1 b)).comp h)
    (fun k => (Fin.cast_injective _).ne (disjoint_rows s 0 k).symm)) j

private theorem right_row (s : BlockShuffle b 1) (j : Fin b) :
    s.first j = (s.second 0).succAbove j :=
  congrFun (remaining s.property.1 (fun k => disjoint_rows s k 0)) j

private theorem left_bijective (b : ℕ) :
    Function.Bijective (fun s : BlockShuffle 1 b => Fin.cast (Nat.add_comm 1 b) (s.first 0)) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩
  · intro s t h
    dsimp only at h
    refine Subtype.ext (Equiv.ext fun i => ?_)
    apply Fin.cast_injective (Nat.add_comm 1 b)
    cases i using Fin.addCases with
    | left j =>
      rw [Fin.eq_zero j]
      exact h
    | right j =>
      change Fin.cast _ (s.second j) = Fin.cast _ (t.second j)
      rw [left_row, left_row, h]
  · apply Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos b)
    simpa [Fintype.card_perm, Nat.add_comm 1 b, Nat.factorial_succ] using
      Fintype.card_congr (reorderEquiv 1 b)

private theorem right_bijective (b : ℕ) :
    Function.Bijective (fun s : BlockShuffle b 1 => s.second 0) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩
  · intro s t h
    dsimp only at h
    refine Subtype.ext (Equiv.ext fun i => ?_)
    cases i using Fin.addCases with
    | left j =>
      change s.first j = t.first j
      rw [right_row, right_row, h]
    | right j =>
      rw [Fin.eq_zero j]
      exact h
  · apply Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos b)
    simpa [Fintype.card_perm, Nat.factorial_succ] using
      Fintype.card_congr (reorderEquiv b 1)

private theorem left_count (s : BlockShuffle 1 b) : s.inversions = (s.first 0).val := by
  let i := Fin.cast (Nat.add_comm 1 b) (s.first 0)
  have h (j : Fin b) : s.second j < s.first 0 ↔ i.succAbove j < i := by
    rw [← Fin.cast_lt_cast (Nat.add_comm 1 b), left_row]
  simp only [inversions, Fin.sum_univ_one, h]
  change _ = i.val
  rw [← Fin.card_Iio i, ← Finset.filter_gt_eq_Iio, Finset.card_filter,
    Fin.sum_univ_succAbove _ i]
  simp

private theorem right_count (s : BlockShuffle b 1) : s.inversions = b - (s.second 0).val := by
  let i := s.second 0
  simp only [inversions, Fin.sum_univ_one, right_row]
  rw [show b - (s.second 0).val = (Finset.Ioi i).card by simp [Fin.card_Ioi, i],
    ← Finset.filter_lt_eq_Ioi, Finset.card_filter, Fin.sum_univ_succAbove _ i]
  simp [i]

variable {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {p : ℕ}

/-- A left one-form crosses the arguments preceding its chosen input. -/
theorem wedge_one_left (f : Form E A p 1) (h : Form E A p b) (y : E × Times p)
    (v : Fin (b + 1) → Times p) :
    wedge f h y (fun i => v (Fin.cast (Nat.add_comm 1 b) i)) =
      ∑ i : Fin (b + 1), (-1 : ℝ) ^ i.val • (f y ![v i] * h y (i.removeNth v)) := by
  rw [wedge_shuffle]
  refine Fintype.sum_bijective _ (left_bijective b) _ _ fun s => ?_
  simp only [left_count, left_row, Fin.val_cast]
  congr 3
  funext j
  rw [Fin.eq_zero j]
  rfl

/-- A right one-form crosses the arguments following its chosen input. -/
theorem wedge_one_right (h : Form E A p b) (f : Form E A p 1) (y : E × Times p)
    (v : Fin (b + 1) → Times p) :
    wedge h f y v =
      ∑ i : Fin (b + 1), (-1 : ℝ) ^ (b - i.val) • (h y (i.removeNth v) * f y ![v i]) := by
  rw [wedge_shuffle]
  refine Fintype.sum_bijective _ (right_bijective b) _ _ fun s => ?_
  simp only [right_count, right_row]
  congr 3
  funext j
  rw [Fin.eq_zero j]
  rfl

end GlobalResolutions.Kernel.Bar
