module

public import GlobalResolutions.BarSuspension

@[expose] public section

/-!
# Signs of a word with one function

Each pair records the total degree and the form degree in slot order.
For the exterior derivative of a function, the exponent includes the
parity of the inversions lost on removing the marked time.
-/

namespace GlobalResolutions.Kernel.Bar.FunctionWord

/-- Total form degree. -/
def ord (l : List (ℤ × ℕ)) : ℕ := (l.map Prod.snd).sum

/-- Form, suspension and Koszul exponents of a word. -/
def cost : List (ℤ × ℕ) → ℤ
  | [] => 0
  | a :: r => (a.2 : ℤ) + (r.length : ℤ) * (a.1 - 1) +
      (a.1 - (a.2 : ℤ)) * (ord r : ℤ) + cost r

theorem ord_ofFn {n : ℕ} (m : Fin n → ℤ) (q : Fin n → ℕ) :
    ord (List.ofFn fun j => (m j, q j)) = ∑ j, q j := by
  rw [ord, List.map_ofFn, List.sum_ofFn]
  rfl

theorem ord_take_ofFn {n : ℕ} (m : Fin n → ℤ) (q : Fin n → ℕ) (i : Fin n) :
    ord ((List.ofFn fun j => (m j, q j)).take i.val) = ∑ j ∈ Finset.Iio i, q j := by
  rw [ord, List.map_take, List.map_ofFn, List.sum_take_ofFn, ← Finset.filter_gt_eq_Iio]
  rfl

private theorem cross_succ {n : ℕ} (m : Fin (n + 1) → ℤ) (q : Fin (n + 1) → ℕ) :
    (∑ j, ∑ k ∈ Finset.Ioi j, (m j - (q j : ℤ)) * (q k : ℤ)) =
      (m 0 - (q 0 : ℤ)) * (↑(∑ k : Fin n, q k.succ) : ℤ) +
        ∑ j : Fin n, ∑ k ∈ Finset.Ioi j,
          (m j.succ - (q j.succ : ℤ)) * (q k.succ : ℤ) := by
  rw [Fin.sum_univ_succ, Nat.cast_sum, Finset.mul_sum]
  simp only [← Finset.filter_lt_eq_Ioi, Finset.sum_filter, Fin.sum_univ_succ]
  simp

theorem cost_ofFn {n : ℕ} (m : Fin n → ℤ) (q : Fin n → ℕ) :
    cost (List.ofFn fun j => (m j, q j)) =
      (↑(∑ j, q j) : ℤ) + (∑ j, ((n - (j.val + 1) : ℕ) : ℤ) * (m j - 1)) +
        (∑ j, ∑ k ∈ Finset.Ioi j, (m j - (q j : ℤ)) * (q k : ℤ)) := by
  induction n with
  | zero => simp [cost]
  | succ n ih =>
    rw [List.ofFn_succ, cost, List.length_ofFn,
      ord_ofFn (fun j : Fin n => m j.succ) (fun j => q j.succ),
      ih (fun j => m j.succ) (fun j => q j.succ), cross_succ, Fin.sum_univ_succ q,
      Nat.cast_add, Fin.sum_univ_succ (fun j : Fin (n + 1) =>
        ((n + 1 - (j.val + 1) : ℕ) : ℤ) * (m j - 1))]
    simp only [Fin.val_zero, Fin.val_succ, Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
    abel

/-- The raised slot and the parity of the inversions lost on its left. -/
def raisedCost (l : List (ℤ × ℕ)) (t : ℤ) (r : List (ℤ × ℕ)) : ℤ :=
  cost (l ++ (t + 1, 1) :: r) + ((l.length + ord l : ℕ) : ℤ)

private theorem cost_append (l r : List (ℤ × ℕ)) :
    cost (l ++ r) = cost l + cost r +
      (r.length : ℤ) * ((l.map Prod.fst).sum - l.length) +
      (ord r : ℤ) * ((l.map Prod.fst).sum - ord l) := by
  induction l with
  | nil => simp [ord, cost]
  | cons a l ih =>
    simp [cost, ord, ih]
    ring

private theorem sign_eq_of_even {x y : ℤ} (z : ℤ) (h : x = y + 2 * z) :
    (-1 : ℝ) ^ x = (-1 : ℝ) ^ y := by
  have e : x % 2 = y % 2 := by omega
  simp only [neg_one_zpow_eq_ite, Int.even_iff, e]

theorem raisedCost_merge_left (u r : List (ℤ × ℕ)) (t : ℤ) (a : ℤ × ℕ) :
    (-1 : ℝ) ^ raisedCost (u ++ [a]) t r =
      (-1 : ℝ) ^ (cost (u ++ (a.1 + t, a.2) :: r) + 1) := by
  apply sign_eq_of_even ((u.map Prod.fst).sum + a.1)
  simp [raisedCost, cost_append, cost, ord]
  ring

theorem raisedCost_merge_right (l v : List (ℤ × ℕ)) (t : ℤ) (a : ℤ × ℕ) :
    (-1 : ℝ) ^ raisedCost l t (a :: v) =
      (-1 : ℝ) ^ (cost (l ++ (t + a.1, a.2) :: v) + 1 + t + t * (a.2 : ℤ)) := by
  apply sign_eq_of_even (l.map Prod.fst).sum
  simp [raisedCost, cost_append, cost, ord]
  ring

theorem raisedCost_nil_right (l : List (ℤ × ℕ)) (t : ℤ) :
    (-1 : ℝ) ^ raisedCost l t [] = (-1 : ℝ) ^ (cost l + 1) := by
  apply sign_eq_of_even (l.map Prod.fst).sum
  simp [raisedCost, cost_append, cost, ord]
  ring

theorem raisedCost_nil_left (r : List (ℤ × ℕ)) (t : ℤ) {d : ℕ}
    (hr : ord r = r.length + d) :
    (-1 : ℝ) ^ raisedCost [] t r =
      (-1 : ℝ) ^ (cost r + 1 + t + t * ((d : ℤ) + 1)) := by
  apply sign_eq_of_even (t * ((r.length : ℤ) - 1))
  simp [raisedCost, cost, hr, show ord [] = 0 from rfl]
  ring

end GlobalResolutions.Kernel.Bar.FunctionWord
