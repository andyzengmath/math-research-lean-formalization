module

public import Submersion.Factorization.Interpolation

/-!
# Rapid values at finite regularity

For a Cʳ curve the derivatives strictly below order r are rapid and the
top derivative vanishes at the origin. We iterate a two-point estimate,
so completeness and finite-dimensionality of the range are unnecessary.
-/

@[expose] public section

noncomputable section

open Filter Set Topology Metric Asymptotics
open scoped ContDiff

namespace Submersion.Factorization

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {I : Set ℝ} {u : ℝ → V}

theorem rapid_derivative (op : IsOpen I) (h0 : 0 ∈ I) (reg : ContDiffOn ℝ 2 u I)
    (h : Rapid u) : Rapid (deriv u) := by
  have d := reg.deriv_of_isOpen op (show (1 : WithTop ℕ∞) + 1 ≤ 2 by norm_num)
  have dd := d.deriv_of_isOpen op (show (0 : WithTop ℕ∞) + 1 ≤ 1 by norm_num)
  have c := (dd.contDiffAt (op.mem_nhds h0)).continuousAt.norm
  let K := ‖deriv (deriv u) 0‖ + 1
  have pk : 0 < K := by unfold K; positivity
  have small : ∀ᶠ t in 𝓝 (0 : ℝ), ‖deriv (deriv u) t‖ < K :=
    c.eventually (gt_mem_nhds (lt_add_one _))
  apply rapid_iff.mpr
  intro n
  apply IsBigO.of_bound (2+K)
  obtain ⟨ε, he, sub⟩ := nhds_basis_closedBall.mem_iff.mp
    ((small.and (op.eventually_mem h0)).and (h ((n+1)*2)))
  filter_upwards [closedBall_mem_nhds (0 : ℝ) he, closedBall_mem_nhds (0 : ℝ) zero_lt_one]
    with x hx hx1
  rw [norm_pow]
  by_cases z : x = 0
  · subst x
    rw [h.hasDerivAt.deriv, norm_zero]
    positivity
  have le : ‖x‖ ≤ ε := by simpa [mem_closedBall] using hx
  have le1 : ‖x‖ ≤ 1 := by simpa [mem_closedBall] using hx1
  let y := x - x * ‖x‖ ^ n
  have ny : ‖y‖ ≤ ‖x‖ := by
    rw [show y = x * (1 - ‖x‖ ^ n) by unfold y; ring, norm_mul]
    have hp : ‖x‖ ^ n ≤ 1 := pow_le_one₀ (norm_nonneg x) le1
    rw [Real.norm_of_nonneg (sub_nonneg.mpr hp)]
    exact mul_le_of_le_one_right (norm_nonneg _) (sub_le_self _ (by positivity))
  have both (t) (ht : t ∈ uIcc y x) : ‖t‖ ≤ ‖x‖ := by
    rw [Real.norm_eq_abs, abs_le] at ny ⊢
    rcases mem_uIcc.mp ht with h | h <;> constructor <;>
      linarith [le_abs_self x, neg_le_abs x, Real.norm_eq_abs x]
  have data (t) (ht : t ∈ uIcc y x) := sub (show t ∈ closedBall (0 : ℝ) ε by
    rw [mem_closedBall, dist_zero_right]
    exact (both t ht).trans le)
  have val (t) (ht : t ∈ uIcc y x) : ‖u t‖ ≤ (‖x‖ ^ (n+1)) ^ 2 := by
    rw [← pow_mul]
    exact (data t ht).2.trans (pow_le_pow_left₀ (norm_nonneg _) (both t ht) _)
  have mem (t) (ht : t ∈ uIcc y x) := op.mem_nhds (data t ht).1.2
  have est := velocity_bound pk.le
    (fun t ht ↦ (reg.contDiffAt (mem t ht)).differentiableAt (by simp))
    (fun t ht ↦ (d.contDiffAt (mem t ht)).differentiableAt (by simp))
    (fun t ht ↦ (data t ht).1.1.le)
  rw [show ‖y-x‖ = ‖x‖ * ‖x‖ ^ n by
    rw [show y-x = -(x * ‖x‖ ^ n) by unfold y; ring, norm_neg, norm_mul,
      Real.norm_of_nonneg (by positivity : 0 ≤ ‖x‖ ^ n)]] at est
  have hp := norm_pos_iff.mpr z
  apply le_of_mul_le_mul_left _ (show 0 < ‖x‖ * ‖x‖ ^ n by positivity)
  have diff := add_le_add (val _ left_mem_uIcc) (val _ right_mem_uIcc)
  rw [pow_succ ‖x‖ n] at diff
  have scale := mul_le_mul_of_nonneg_left le1
    (show 0 ≤ (2+K) * (‖x‖ ^ n) ^ 2 * ‖x‖ by positivity)
  linarith only [est, diff, scale]

/-- Every derivative below the available order retains arbitrary-power decay.
The last derivative is only claimed to vanish at the point. -/
theorem finite_order_decay (op : IsOpen I) (h0 : 0 ∈ I) {r : ℕ} (reg : ContDiffOn ℝ r u I)
    (h : Rapid u) : (∀ j < r, Rapid (iteratedDeriv j u)) ∧ iteratedDeriv r u 0 = 0 := by
  have regular (j k : ℕ) (le : j+k ≤ r) : ContDiffOn ℝ k (iteratedDeriv j u) I := by
    induction j generalizing k with
    | zero =>
      rw [iteratedDeriv_zero]
      exact reg.of_le (by exact_mod_cast (by omega : k ≤ r))
    | succ j ih =>
      rw [iteratedDeriv_succ]
      exact (ih (k+1) (by omega)).deriv_of_isOpen op (by simp)
  have fast (j : ℕ) (hj : j < r) : Rapid (iteratedDeriv j u) := by
    induction j with
    | zero => simpa using h
    | succ j ih =>
      rw [iteratedDeriv_succ]
      exact rapid_derivative op h0 (by simpa using regular j 2 (by omega)) (ih (by omega))
  refine ⟨fast, ?_⟩
  cases r with
  | zero => simpa using h.zero
  | succ r =>
    rw [iteratedDeriv_succ]
    exact (fast r (by omega)).hasDerivAt.deriv

end Submersion.Factorization
