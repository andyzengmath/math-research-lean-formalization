module

public import HomDescent.Regularize
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Products of regularized lifts and their error series

At the target level `j + r`, the terms of the error series begin at `r`. We
separate its first summand, whose norm is unrestricted. The tail is summable
in operator norm. This gives an exact recursion between the sums at adjacent
levels and lets us prove compatibility before assembling the inverse.
-/

@[expose] public section

noncomputable section
open Filter Topology

namespace HomDescent.Tower.Lifts

variable {T : Tower} (a : T.Lifts) (t : T.Smoothing) (j : ℕ)

/-- Pick a parameter *after* the product arriving at the current level is known.
The first parameter is arbitrary, even if `j = 0`. -/
def pick : ∀ n, (T.X j →L[ℂ] T.X (j + n)) → t.Param
  | 0, _ => Classical.choose (a.choose_small t (j := j) (n := j) 0 zero_lt_one)
  | n + 1, f =>
    Classical.choose (a.choose_small t (j := j) (n := j + n) f
      (show 0 < ((1 : ℝ) / 2) ^ (n + 1) by positivity))

/-- The finite lift to level `j + n`. -/
def product : ∀ n, T.X j →L[ℂ] T.X (j + n)
  | 0 => ContinuousLinearMap.id ℂ (T.X j)
  | n + 1 => (a.step t (a.pick t j n (product n)) (j + n)).comp (product n)

/-- The *same* parameter will also act on the full inverse limit. -/
def parameter (n : ℕ) : t.Param := a.pick t j n (a.product t j n)

theorem product_zero (x : T.X j) : a.product t j 0 x = x := by
  rw [product]
  rfl

theorem product_succ (n) (x : T.X j) :
    a.product t j (n + 1) x = a.step t (a.parameter t j n) (j + n) (a.product t j n x) := by
  rw [product]
  rfl

theorem product_chain (n) (x : T.X j) :
    (T.C (j + n)).d (a.product t j n x) = a.product t j n ((T.C j).d x) := by
  induction n with
  | zero =>
    rw [product_zero, product_zero]
    rfl
  | succ n ih =>
    rw [product_succ, product_succ]
    exact (a.step_chain t (a.parameter t j n) (j + n) _).trans
      (congrArg (a.step t (a.parameter t j n) (j + n)) ih)

theorem product_grade (n) (i) (x : T.X j) (hx : x ∈ (T.C j).grade i) :
    a.product t j n x ∈ (T.C (j + n)).grade i := by
  induction n with
  | zero => rwa [product_zero]
  | succ n ih =>
    rw [product_succ]
    simpa only [add_zero] using! a.step_degree t (a.parameter t j n) (j + n) i _ ih

/-- Error before projection to a lower level. -/
def error (n : ℕ) : T.X j →L[ℂ] T.X (j + n) :=
  (a.z t (a.parameter t j n) (j + n)).comp (a.product t j n)

theorem error_bound (n : ℕ) :
    ‖(T.ρ (j + n)).comp (a.error t j (n + 1))‖ ≤ ((1 : ℝ) / 2) ^ (n + 1) := by
  unfold error parameter
  rw [pick]
  exact Classical.choose_spec (a.choose_small t (j := j) (n := j + n)
    (a.product t j (n + 1)) (show 0 < ((1 : ℝ) / 2) ^ (n + 1) by positivity))

theorem telescoping (n : ℕ) (x : T.X j) :
    a.product t j n x - T.ρ (j + n) (a.product t j (n + 1) x) =
      (T.C (j + n)).d (a.error t j n x) + a.error t j n ((T.C j).d x) := by
  rw [product_succ, a.step_homotopy, a.product_chain]
  rfl

/-- Zero padding puts all the tails on a common indexing set. -/
def term (r n : ℕ) : T.X j →L[ℂ] T.X (j + r) :=
  if h : r ≤ n then (T.down (Nat.add_le_add_left h j)).comp (a.error t j n) else 0

theorem term_bound {r n : ℕ} (h : r < n) :
    ‖a.term t j r n‖ ≤ ((1 : ℝ) / 2) ^ n := by
  cases n with
  | zero => omega
  | succ n =>
    rw [term, dite_eq_left h.le]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
    have hr : j + r ≤ j + n := Nat.add_le_add_left (Nat.le_of_lt_succ h) j
    rw [ContinuousLinearMap.comp_apply, ← T.down_comp hr (Nat.le_succ (j + n))]
    exact (T.contract hr _).trans
      ((((T.ρ (j + n)).comp (a.error t j (n + 1))).le_opNorm x).trans
        (mul_le_mul_of_nonneg_right (a.error_bound t j n) (norm_nonneg x)))

theorem summable (r : ℕ) : Summable (a.term t j r) :=
  Summable.of_norm_bounded_eventually_nat summable_geometric_two
    ((eventually_gt_atTop r).mono fun _ h ↦ a.term_bound t j h)

/-- The series of projected errors in a Banach space of bounded linear maps. -/
def tail (r : ℕ) : T.X j →L[ℂ] T.X (j + r) := ∑' n, a.term t j r n

theorem tail_hasSum (r : ℕ) (x : T.X j) :
    HasSum (fun n ↦ a.term t j r n x) (a.tail t j r x) :=
  (ContinuousLinearMap.apply ℂ (T.X (j + r)) x).hasSum (a.summable t j r).hasSum

theorem tail_grade (r i) (x : T.X j) (hx : x ∈ (T.C j).grade i) :
    a.tail t j r x ∈ (T.C (j + r)).grade (i + -1) := by
  refine ((T.C (j + r)).closed _).mem_of_tendsto
    (a.tail_hasSum t j r x).tendsto_sum_nat (Eventually.of_forall fun k ↦ ?_)
  apply Submodule.sum_mem
  intro n _
  rw [term]
  split
  · rename_i h
    rw [ContinuousLinearMap.comp_apply]
    have hdeg := a.z_degree t (a.parameter t j n) (j + n) i _ (a.product_grade t j n i x hx)
    have hd := T.down_degree (Nat.add_le_add_left h j) _ _ hdeg
    rw [add_zero] at hd
    exact hd
  · exact Submodule.zero_mem _

theorem term_rec (r n : ℕ) (x : T.X j) :
    a.term t j r n x = (if n = r then a.error t j r x else 0) +
      T.ρ (j + r) (a.term t j (r + 1) n x) := by
  rcases lt_trichotomy n r with h | h | h
  · simp only [term, dite_eq_right h.not_ge, dite_eq_right (show ¬ r + 1 ≤ n by omega),
      ite_eq_right h.ne, zero_apply, map_zero, add_zero]
  · subst n
    simp only [term, dite_eq_left le_rfl, dite_eq_right (Nat.not_succ_le_self r), ite_true,
      ContinuousLinearMap.comp_apply, zero_apply, T.down_self,
      map_zero, add_zero]
  · rw [term, dite_eq_left h.le, ite_eq_right h.ne', zero_add,
      term, dite_eq_left (show r + 1 ≤ n from h),
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, T.down_comp]

/-- Extract the leading error before truncating the next tail. -/
theorem tail_rec (r : ℕ) (x : T.X j) :
    a.tail t j r x = a.error t j r x + T.ρ (j + r) (a.tail t j (r + 1) x) := by
  have h := (hasSum_ite_eq r (a.error t j r x)).add
    ((T.ρ (j + r)).hasSum (a.tail_hasSum t j (r + 1) x))
  exact (a.tail_hasSum t j r x).unique (by simpa only [a.term_rec t j r] using h)

end HomDescent.Tower.Lifts
