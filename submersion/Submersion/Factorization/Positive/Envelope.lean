module

public import Submersion.Factorization.RankOne
public import Submersion.Factorization.FiniteOrder

/-!
# One positive smooth budget for all four Taylor coefficients

Take the worst value on the interval of radius twice the distance to
the origin. These five local suprema remain rapid. A common slow
denominator then bounds every Taylor test on every sufficiently small
punctured window.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Factorization.Positive

open Metric

variable {V : Type} [NormedAddCommGroup V] {f : ℝ → V}

def samples (f : ℝ → V) (t : ℝ) :=
  (fun y ↦ ‖f y‖) '' closedBall (0:ℝ) (2*‖t‖)

def envelope (f : ℝ → V) (t : ℝ) := sSup (samples f t)

theorem samples_nonempty (f : ℝ → V) (t) : (samples f t).Nonempty :=
  ⟨‖f 0‖, 0, mem_closedBall_self (by positivity), rfl⟩

theorem small_samples (h : Rapid f) (n : ℕ) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ a ∈ samples f t, a ≤ ‖t‖^n := by
  obtain ⟨ε, p, sub⟩ := nhds_basis_closedBall.mem_iff.mp (h (n+1))
  have c (b : ℝ) : ContinuousAt (fun t : ℝ ↦ b * ‖t‖) 0 := by fun_prop
  filter_upwards [(c 2).eventually (gt_mem_nhds (by simpa using p : 2*‖(0:ℝ)‖ < ε)),
    (c (2^(n+1))).eventually (gt_mem_nhds (by simp : 2^(n+1)*‖(0:ℝ)‖ < 1))] with t ht le
  rintro a ⟨y, hy, rfl⟩
  have b := sub (closedBall_subset_closedBall (le_of_lt ht) hy)
  have val : ‖y‖ ≤ 2*‖t‖ := by simpa [mem_closedBall] using hy
  refine b.trans ((pow_le_pow_left₀ (norm_nonneg _) val _).trans ?_)
  rw [mul_pow, pow_succ ‖t‖ n, mul_left_comm]
  exact mul_le_of_le_one_right (by positivity) le.le

theorem envelope_control (h : Rapid f) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ y, ‖y‖ ≤ 2*‖t‖ → ‖f y‖ ≤ envelope f t := by
  filter_upwards [small_samples h 0] with t ht
  intro y hy
  exact le_csSup (show BddAbove (samples f t) from ⟨_, fun _ hz ↦ ht _ hz⟩)
    (show ‖f y‖ ∈ samples f t from ⟨y, by simpa [mem_closedBall] using hy, rfl⟩)

theorem envelope_rapid (h : Rapid f) : Rapid (envelope f) := by
  intro n
  filter_upwards [small_samples h n, envelope_control h] with t ht le
  have nn := (norm_nonneg (f 0)).trans (le 0 (by simp))
  rw [Real.norm_of_nonneg nn]
  exact csSup_le (samples_nonempty f t) ht

def Cost [NormedSpace ℝ V] (f : ℝ → V) (x L : ℝ) := ∀ j ≤ 4, ∀ y : ℝ, ‖y‖ ≤ 2*‖x‖ →
  ‖iteratedDeriv j f y‖ ≤ L^2 * ‖x‖^4 / 4

theorem cost_aux {x r : ℝ} (hr : 0 < r) (rx : r ≤ 1) (sm : ‖x‖ ≤ 1/2) :
    ‖x‖^6 * r^8 ≤ (r^2)^4 ∧ ‖x‖^6 * r^8 ≤ (r^2)^2 * ‖x‖^4 / 4 := by
  have small : ‖x‖ ≤ 1 := by linarith
  constructor
  · rw [← pow_mul]
    exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (norm_nonneg _) small)
  · have le : ‖x‖^2 ≤ 1/4 := (pow_le_pow_left₀ (norm_nonneg _) sm 2).trans (by norm_num)
    have bound : r^8 ≤ (r^2)^2 := by
      rw [← pow_mul]
      exact pow_le_pow_of_le_one hr.le rx (by decide)
    calc
      _ = ‖x‖^4 * (‖x‖^2 * r^8) := by ring
      _ ≤ ‖x‖^4 * (1/4 * (r^2)^2) := by gcongr
      _ = _ := by ring

variable [NormedSpace ℝ V] {U : Set ℝ}

theorem budget_function (op : IsOpen U) (mem : 0 ∈ U)
    (sf : ContDiffOn ℝ 6 f U) (h : Rapid f) :
    ∃ L : ℝ → ℝ, ContDiff ℝ ∞ L ∧ Rapid L ∧ (∀ x ≠ 0, 0 < L x) ∧
      ∀ᶠ x in 𝓝[≠] (0:ℝ), deriv L x ^ 2 ≤ 4*L x ∧ ‖f x‖ ≤ L x ^ 4 ∧ Cost f x (L x) := by
  have jets (j : Fin 5) : Rapid (iteratedDeriv j.val f) :=
    (finite_order_decay op mem (r := 6) sf h).1 j.val (by omega)
  obtain ⟨r, sr, fr, pos, slow⟩ := symmetric_denominator
    (A := fun j : Fin 5 ↦ envelope (iteratedDeriv j.val f)) (fun j ↦ envelope_rapid (jets j))
  have rp := rapid_jet isOpen_univ (mem_univ 0) sr.contDiffOn fr
  have small : Rapid r := by simpa using rp 0
  have speed : Rapid (deriv r) := by simpa using rp 1
  have cost : ∀ᶠ x in 𝓝[≠] (0:ℝ), ∀ j : Fin 5, ∀ y, ‖y‖ ≤ 2*‖x‖ →
      ‖iteratedDeriv j.val f y‖ ≤ ‖x‖^6 * r x^8 := by
    apply eventually_all.mpr
    intro j
    filter_upwards [self_mem_nhdsWithin, (envelope_control (jets j)).filter_mono
      nhdsWithin_le_nhds, (slow j 8 6).filter_mono nhdsWithin_le_nhds] with x z hx b
    intro y hy
    have p := pow_pos (pos x z) 8
    rw [norm_div, Real.norm_of_nonneg p.le, div_le_iff₀ p] at b
    exact (hx y hy).trans ((le_abs_self _).trans b)
  refine ⟨fun x ↦ r x^2, sr.pow 2, ?_, fun x hx ↦ sq_pos_of_pos (pos x hx), ?_⟩
  · intro n
    filter_upwards [small n, small 0] with x hn le
    rw [pow_zero] at le
    rw [norm_pow, sq]
    exact (mul_le_of_le_one_right (norm_nonneg _) le).trans hn
  filter_upwards [self_mem_nhdsWithin, cost, ((small 0).and (speed 0)).filter_mono
    nhdsWithin_le_nhds, (continuousAt_id.norm.eventually
      (gt_mem_nhds (by norm_num : ‖(0:ℝ)‖ < 1/2))).filter_mono nhdsWithin_le_nhds]
    with x hx val b l
  have nz : x ≠ 0 := hx
  obtain ⟨lo, hi⟩ := cost_aux (pos x nz) ((le_abs_self _).trans
    (by simpa using b.1 : |r x| ≤ 1)) l.le
  refine ⟨?_, ?_, ?_⟩
  · have d : deriv r x ^ 2 ≤ 1 := by
      rw [← sq_abs]
      exact pow_le_one₀ (abs_nonneg _) (by simpa [Real.norm_eq_abs] using b.2)
    rw [((sr.differentiable (by simp) x).hasDerivAt.fun_pow 2).deriv]
    norm_num
    linarith only [mul_le_mul_of_nonneg_left d (sq_nonneg (r x))]
  · have le := (val (0 : Fin 5) x (by linarith [norm_nonneg x])).trans lo
    simpa using le
  · intro j hj y hy
    exact (val ⟨j, by omega⟩ y hy).trans hi

end Submersion.Factorization.Positive
