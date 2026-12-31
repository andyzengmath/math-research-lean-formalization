module

public import GlobalResolutions.EndpointDegree
public import GlobalResolutions.SignedWordFunction

@[expose] public section

/-!
# Proper cuts including the two vertices

The front simplex degree is one plus the suspended prefix. A nonzero
vertex term forces that prefix to be −1 on the left or m+1 on the
right. For a binary word both endpoint tests occur at the same cut.
-/

noncomputable section

namespace GlobalResolutions.Kernel.TimeShuffle.Raw.Endpoint

variable {n m : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

section

variable {q : Fin (n + 1) → ℕ} (f : ∀ i, Coefficient E A (m + 1) (q i)) (x : E)

/-- Evaluate the proper cut after i+1 letters. A vertex requires a single letter. -/
def cup (i : Fin n) : A :=
  positiveCup f x i + (if i.val = 0 then firstProduct f x else 0) +
    (if i.val + 1 = n then lastProduct f x else 0)

theorem cup_degree (i : Fin n) (h : cup f x i ≠ 0) : Cut.surplus q = (m : ℤ) := by
  by_contra hm
  have hp : positiveCup f x i = 0 := by_contra fun hn => hm (positiveCup_degree f x i hn)
  have hl : firstProduct f x = 0 := by_contra fun hn => hm (firstProduct_degree f x hn)
  have hr : lastProduct f x = 0 := by_contra fun hn => hm (lastProduct_degree f x hn)
  exact h (by simp [cup, hp, hl, hr])

end

variable {q : Fin (n + 2) → ℕ} (f : ∀ i, Coefficient E A (m + 1) (q i)) (x : E)

private theorem cup_succ (i : Fin (n + 1)) :
    cup f x i = positiveCup f x i + (if i = 0 then firstProduct f x else 0) +
      (if i = Fin.last n then lastProduct f x else 0) := by
  simp only [cup, Fin.ext_iff, Fin.val_zero, Fin.val_last, Nat.add_right_cancel_iff]

private theorem prefix_first (q : Fin (n + 2) → ℕ) :
    suspendedPrefix q (0 : Fin (n + 1)).succ = (q 0 : ℤ) - 1 := by
  have hs : Finset.Iio (0 : Fin (n + 1)).succ = {0} := by
    ext i
    rw [Finset.mem_Iio, Finset.mem_singleton, Fin.ext_iff]
    exact Nat.lt_one_iff
  rw [suspendedPrefix, hs, Finset.sum_singleton]

theorem firstProduct_support (h : firstProduct f x ≠ 0) :
    suspendedPrefix q (0 : Fin (n + 1)).succ = -1 := by
  have hz : q 0 = 0 := Nat.eq_zero_of_not_pos fun hq => h (firstProduct_zero f x hq)
  rw [prefix_first, hz, Nat.cast_zero, zero_sub]

theorem lastProduct_support (h : lastProduct f x ≠ 0) :
    suspendedPrefix q (Fin.last (n + 1)) = (m : ℤ) + 1 := by
  rw [lastProduct] at h
  rw [Cut.suspendedPrefix_eq_front (l := n + 1) (r := 1) q _ rfl, ← Nat.cast_succ]
  exact wordIntegral_degree (left_ne_zero_of_mul h)

/-- Sum the proper cuts. For one letter there is no cut and both products vanish. -/
theorem sum_cup {q : Fin (n + 1) → ℕ} (f : ∀ i, Coefficient E A (m + 1) (q i)) (x : E) :
    (∑ i : Fin n, (-1 : ℝ) ^ suspendedPrefix q i.succ • cup f x i) =
      positiveCupSum f x - firstProduct f x +
        (-1 : ℝ) ^ suspendedPrefix q (Fin.last n) • lastProduct f x := by
  cases n with
  | zero => simp [positiveCupSum, (unary_products f x).1, (unary_products f x).2]
  | succ n =>
    have hs : (-1 : ℝ) ^ suspendedPrefix q (0 : Fin (n + 1)).succ • firstProduct f x =
        -firstProduct f x := by
      by_cases h : firstProduct f x = 0
      · simp [h]
      · rw [firstProduct_support f x h, zpow_neg_one, inv_neg, inv_one, neg_one_smul]
    simp only [cup_succ, positiveCupSum, smul_add, Finset.sum_add_distrib, smul_ite, smul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, hs, Fin.succ_last, sub_eq_add_neg]

variable (i : Fin (n + 1))

private theorem firstTerm_zero (h : suspendedPrefix q i.succ ≠ -1) :
    (if i = 0 then firstProduct f x else 0) = 0 := by
  split
  · subst i
    exact by_contra fun hn => h (firstProduct_support f x hn)
  · rfl

private theorem lastTerm_zero (h : suspendedPrefix q i.succ ≠ (m : ℤ) + 1) :
    (if i = Fin.last n then lastProduct f x else 0) = 0 := by
  split
  · subst i
    rw [Fin.succ_last] at h
    exact by_contra fun hn => h (lastProduct_support f x hn)
  · rfl

theorem cup_first (h : suspendedPrefix q i.succ = -1) :
    cup f x i = if i = 0 then firstProduct f x else 0 := by
  rw [cup_succ, positiveCup_outside f x i (by omega), lastTerm_zero f x i (by omega),
    zero_add, add_zero]

theorem cup_positive (h : 0 ≤ suspendedPrefix q i.succ ∧ suspendedPrefix q i.succ ≤ (m : ℤ)) :
    cup f x i = positiveCup f x i := by
  rw [cup_succ, firstTerm_zero f x i (by omega), lastTerm_zero f x i (by omega), add_zero, add_zero]

theorem cup_last (h : suspendedPrefix q i.succ = (m : ℤ) + 1) :
    cup f x i = if i = Fin.last n then lastProduct f x else 0 := by
  rw [cup_succ, positiveCup_outside f x i (by omega), firstTerm_zero f x i (by omega),
    zero_add, zero_add]

theorem cup_outside (h : suspendedPrefix q i.succ < -1 ∨ (m : ℤ) + 1 < suspendedPrefix q i.succ) :
    cup f x i = 0 := by
  rw [cup_succ, positiveCup_outside f x i (by omega), firstTerm_zero f x i (by omega),
    lastTerm_zero f x i (by omega), zero_add, zero_add]

/-- The unique binary cut tests both vertices, even when both letters are functions. -/
theorem cup_binary {q : Fin 2 → ℕ} (f : ∀ j, Coefficient E A (m + 1) (q j)) (x : E) :
    cup f x 0 = if q 0 = 0 then firstProduct f x
      else if q 1 = 0 then lastProduct f x else positiveCup f x 0 := by
  split
  · rw [cup_first f x 0 (by rw [prefix_first]; omega), ite_eq_left rfl]
  · rename_i h₀
    rw [cup_succ, ite_eq_left rfl, ite_eq_left (show (0 : Fin 1) = Fin.last 0 from rfl),
      firstProduct_zero f x (Nat.pos_of_ne_zero h₀), add_zero]
    split
    · rename_i h₁
      rw [positiveCup_zero_of_function f x 1 h₁, zero_add]
    · rename_i h₁
      rw [lastProduct_zero f x (Nat.pos_of_ne_zero h₁), add_zero]

end GlobalResolutions.Kernel.TimeShuffle.Raw.Endpoint
