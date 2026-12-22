module

public import Submersion.Factorization.Cutoffs
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Choosing the scales of the finite-order square factors

Ask for extra derivatives from the finite-order input. This gives a uniform
power estimate on every gap by the mean value inequality, with one spare
power to absorb the constants.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric
open scoped ContDiff

namespace Submersion.Factorization

/-- The finite-order pairs supplied by the Bony theorem cited in §2,
specialized to one given smooth nonnegative function. -/
def FinitePairs (f : ℝ → ℝ) : Prop :=
  ∀ n : ℕ, ∃ v : Fin 2 → ℝ → ℝ, (∀ i, ContDiff ℝ n (v i)) ∧
    ∀ x, f x = ∑ i, v i x ^ 2

namespace Gaps

variable (D : Gaps)

theorem jet_estimate {u : ℝ → ℝ} {M : ℕ} (hu : ContDiff ℝ (↑(M+M)) u)
    (zero : ∀ y ∈ D.zeros, ∀ j ≤ M, iteratedDeriv j u y = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x j, j ≤ M →
      ‖iteratedDeriv j u x‖ ≤ C * D.distance x ^ (M-j) := by
  have top := hu.continuous_iteratedDeriv M (by exact_mod_cast Nat.le_add_right M M)
  obtain ⟨B, hB⟩ := D.bounded.exists_bound_of_continuousOn top.continuousOn
  let K := max B 0
  have pos : 0 ≤ K := le_max_right _ _
  have bound (k j : ℕ) (e : j+k = M) (x y : ℝ) (hy : y ∈ D.zeros) :
      ‖iteratedDeriv j u x‖ ≤ K * ‖x-y‖ ^ k := by
    induction k generalizing j x with
    | zero =>
      rw [pow_zero, mul_one]
      by_cases hx : x ∈ D.zeros
      · rw [zero x hx j (by omega), norm_zero]
        exact pos
      · rw [show j = M by omega]
        exact (hB x (subset_closure hx)).trans (le_max_left _ _)
    | succ k ih =>
      have diff := hu.differentiable_iteratedDeriv j (by
        exact_mod_cast (by omega : j < M+M))
      have b (t) (ht : t ∈ closedBall y ‖x-y‖) :
          ‖deriv (iteratedDeriv j u) t‖ ≤ K * ‖x-y‖ ^ k := by
        rw [← iteratedDeriv_succ]
        rw [mem_closedBall, dist_eq_norm] at ht
        exact (ih (j+1) (by omega) t).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) ht _) pos)
      have est := (convex_closedBall y ‖x-y‖).norm_image_sub_le_of_norm_deriv_le
        (fun t _ ↦ diff t) b (mem_closedBall_self (norm_nonneg _))
        (show x ∈ closedBall y ‖x-y‖ by rw [mem_closedBall, dist_eq_norm])
      rw [zero y hy j (by omega), sub_zero, mul_assoc, ← pow_succ] at est
      exact est
  refine ⟨K * 2 ^ M, by positivity, ?_⟩
  intro x j hj
  obtain ⟨y, hy, hxy⟩ := D.near x
  refine (bound (M-j) j (by omega) x y hy).trans ?_
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hxy _) pos).trans ?_
  rw [mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num) (Nat.sub_le M j)) pos) (pow_nonneg (D.nonneg _) _)

end Gaps

/-- A different finite-order pair can be used for every order. All its
available derivatives have the required bounds on one neighborhood of
the entire flat set. -/
theorem small_pairs {f : ℝ → ℝ} (sf : ContDiff ℝ ∞ f) (cf : HasCompactSupport f)
    (pairs : FinitePairs f) (m : ℕ) :
    ∃ b : ℝ, 0 < b ∧ ∃ v : Fin 2 → ℝ → ℝ, (∀ i, ContDiff ℝ m (v i)) ∧
      (∀ x, f x = ∑ i, v i x ^ 2) ∧
      ∀ i x, (Gaps.ofFunction sf cf).distance x ≤ b → ∀ j ≤ m,
        ‖iteratedDeriv j (v i) x‖ ≤ (Gaps.ofFunction sf cf).distance x ^ (m-j) / 2 := by
  let D := Gaps.ofFunction sf cf
  let M := m + 1
  obtain ⟨v, hv, eq⟩ := pairs (M+M)
  have vanish (i : Fin 2) (y : ℝ) (hy : y ∈ D.zeros) :
      ∀ j ≤ M, iteratedDeriv j (v i) y = 0 :=
    jets_of_sum_sq (fun k ↦ (hv k).contDiffAt) (Eventually.of_forall eq) hy i
  choose C p bound using fun i ↦ D.jet_estimate (hv i) (vanish i)
  let K := 1 + ∑ i, C i
  have pk : 0 < K := add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun i _ ↦ p i)
  refine ⟨(1/2)/K, by positivity, v, fun i ↦ (hv i).of_le ?_, eq, ?_⟩
  · exact_mod_cast (by unfold M; omega : m ≤ M + M)
  · intro i x hx j hj
    have le : C i ≤ K := (Finset.single_le_sum (f := C) (fun k _ ↦ p k)
      (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)
    have small : D.distance x * C i ≤ 1/2 := (mul_le_mul_of_nonneg_left le
      (D.nonneg _)).trans ((le_div_iff₀ pk).mp hx)
    refine (bound i x j (by unfold M; omega)).trans ?_
    rw [show M-j = m-j+1 by unfold M; omega, pow_succ]
    change C i * (D.distance x ^ (m-j) * D.distance x) ≤ D.distance x ^ (m-j) / 2
    linarith only [mul_le_mul_of_nonneg_left small (pow_nonneg (D.nonneg x) (m-j))]

end Submersion.Factorization
