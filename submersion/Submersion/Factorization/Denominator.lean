module

public import Submersion.Factorization.Squares
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Tactic.Linarith

/-!
# A slow flat denominator

For countably many rapidly decreasing scalar functions, choose one denominator
that can be raised to every fixed power. We use a sum of scaled smooth steps on
dyadic intervals in place of the logarithmic staircase in the two papers.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Real
open scoped ContDiff

namespace Submersion.Factorization

/-- Faster than all powers as the positive variable tends to zero. -/
def Small (f : ℝ → ℝ) : Prop :=
  ∀ N : ℕ, ∀ᶠ t in 𝓝[>] (0 : ℝ), |f t| ≤ t ^ N

theorem small_iff (f : ℝ → ℝ) :
    Small f ↔ ∀ N : ℕ, Tendsto (fun t ↦ f t / t ^ N) (𝓝[>] 0) (𝓝 0) := by
  constructor
  · intro hf N
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [self_mem_nhdsWithin, hf (N + 1)] with t ht h
    have hp : 0 < t := ht
    simp only [id, Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hp N), div_le_iff₀ (pow_pos hp N)]
    rwa [pow_succ, mul_comm] at h
  · intro hf N
    filter_upwards [self_mem_nhdsWithin, (hf N).eventually (Metric.ball_mem_nhds 0 zero_lt_one)]
      with t ht h
    have hp : 0 < t := ht
    rw [dist_zero_right, Real.norm_eq_abs, abs_div,
      abs_of_pos (pow_pos hp N), div_lt_iff₀ (pow_pos hp N), one_mul] at h
    exact h.le

namespace Dyadic

def scale (n : ℕ) : ℝ := (1 / 2) ^ n

theorem pos (n : ℕ) : 0 < scale n := by unfold scale; positivity

theorem le_one (n : ℕ) : scale n ≤ 1 :=
  pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)

theorem tends : Tendsto scale atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)

theorem locate {t : ℝ} {N : ℕ} (ht : 0 < t) (hle : t ≤ scale N) :
    ∃ n ≥ N, scale n / 2 < t ∧ t ≤ scale n := by
  have hit : ∃ n, N ≤ n ∧ scale (n + 1) < t := by
    obtain ⟨n, hn, h⟩ := ((eventually_ge_atTop N).and
      ((tends.comp (tendsto_add_atTop_nat 1)).eventually (gt_mem_nhds ht))).exists
    exact ⟨n, hn, h⟩
  let n := Nat.find hit
  obtain ⟨hn, low⟩ := Nat.find_spec hit
  have upper : t ≤ scale n := by
    rcases eq_or_lt_of_le (show N ≤ n from hn) with he | lt
    · rwa [← he]
    · exact le_of_not_gt fun h ↦ Nat.find_min hit (show n - 1 < n by omega)
        ⟨by omega, by rwa [Nat.sub_add_cancel (by omega : 1 ≤ n)]⟩
  exact ⟨n, hn, by simpa [n, scale, pow_succ, div_eq_mul_inv] using low, upper⟩

/-- Choose exponents tending to infinity using only pointwise rates for each index. -/
theorem diagonal (A : ℕ → ℝ → ℝ) (hA : ∀ i, Small (A i)) :
    ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧ ∀ n, 0 < k n → ∀ i ≤ k n,
      ∀ t ∈ Ioc 0 (scale n), |A i t| ≤ t ^ (k n ^ 2) := by
  classical
  let good (n j : ℕ) := ∀ i ≤ j, ∀ t ∈ Ioc 0 (scale n), |A i t| ≤ t ^ (j ^ 2)
  let k (n : ℕ) := Nat.findGreatest (good n) n
  refine ⟨k, tendsto_atTop.mpr fun j ↦ ?_, fun n hn ↦ ?_⟩
  · have h : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i ∈ Finset.range (j + 1), |A i t| ≤ t ^ (j ^ 2) :=
      (eventually_all_finset _).mpr fun i _ ↦ hA i _
    obtain ⟨u, hu, hgood⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp h
    filter_upwards [eventually_ge_atTop j, tends.eventually (gt_mem_nhds hu)] with n hn le
    apply Nat.le_findGreatest hn
    intro i hi t ht
    exact hgood (show t ∈ Ioc 0 u from ⟨ht.1, ht.2.trans le.le⟩) i
      (Finset.mem_range_succ_iff.mpr hi)
  · exact (Nat.findGreatest_eq_iff.mp (show Nat.findGreatest (good n) n = k n from rfl)).2.1
      hn.ne'

def step (x : ℝ) : ℝ := smoothTransition (4 * x - 1)

theorem smooth_step : ContDiff ℝ ∞ step :=
  smoothTransition.contDiff.comp (by fun_prop)

theorem step_high {x : ℝ} (hx : 1 / 2 ≤ x) : step x = 1 :=
  smoothTransition.one_of_one_le (by linarith)

theorem step_low {x : ℝ} (hx : x ≤ 0) : step x = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

private theorem step_bound (j : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖iteratedDeriv j step x‖ ≤ C := by
  obtain ⟨c, hc⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (smooth_step.continuous_iteratedDeriv j (by simp)).continuousOn
  refine ⟨max c 1, by positivity, fun x ↦ ?_⟩
  by_cases lo : x < 0
  · have h : step =ᶠ[𝓝 x] (fun _ ↦ (0 : ℝ)) :=
      (gt_mem_nhds lo : ∀ᶠ t in 𝓝 x, t < 0).mono fun _ ht ↦ step_low ht.le
    rw [h.iteratedDeriv_eq]
    simp
  by_cases hi : 1 < x
  · have h : step =ᶠ[𝓝 x] (fun _ ↦ (1 : ℝ)) :=
      (lt_mem_nhds hi : ∀ᶠ t in 𝓝 x, 1 < t).mono fun _ ht ↦ step_high (by linarith)
    rw [h.iteratedDeriv_eq, iteratedDeriv_const]
    split <;> simp
  exact (hc x ⟨not_lt.mp lo, not_lt.mp hi⟩).trans (le_max_left _ _)

def part (k : ℕ → ℕ) (n : ℕ) (t : ℝ) : ℝ := step ((scale n)⁻¹ * t) * scale n ^ k n

theorem part_nonneg (k : ℕ → ℕ) (n : ℕ) (t : ℝ) : 0 ≤ part k n t :=
  mul_nonneg (smoothTransition.nonneg _) (pow_nonneg (pos n).le _)

theorem convergence (k : ℕ → ℕ) (hk : Tendsto k atTop atTop) :
    (∀ t, Summable (fun n ↦ part k n t)) ∧ ContDiff ℝ ∞ (fun t ↦ ∑' n, part k n t) := by
  choose C hC bound using step_bound
  have sum (j : ℕ) : Summable fun n ↦ C j * scale n :=
    (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).mul_left _
  have est (j : ℕ) : ∀ᶠ n in cofinite, ∀ t, ‖iteratedFDeriv ℝ j (part k n) t‖ ≤ C j * scale n := by
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [hk.eventually (eventually_ge_atTop (j + 1))] with n hn
    intro t
    have hp := pos n
    unfold part
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_mul_const_field,
      iteratedDeriv_comp_const_mul (smooth_step.of_le (by simp))]
    simp only [norm_mul, norm_pow, norm_inv, Real.norm_of_nonneg hp.le]
    have le : scale n ^ k n ≤ scale n ^ (j + 1) :=
      pow_le_pow_of_le_one hp.le (le_one n) hn
    have cancel : (scale n)⁻¹ ^ j * C j * scale n ^ (j + 1) = C j * scale n := by
      rw [pow_succ, inv_pow]
      field_simp
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (bound _ _) (by positivity)) le
      (pow_nonneg hp.le _) (mul_nonneg (by positivity) (hC _))).trans_eq cancel
  constructor
  · intro t
    refine .of_norm_bounded_eventually (sum 0) ?_
    filter_upwards [est 0] with n hn
    simpa only [norm_iteratedFDeriv_zero] using hn t
  · refine contDiff_tsum_of_eventually (fun n ↦ ?_) (fun j _ ↦ sum j) (fun j _ ↦ est j)
    exact (smooth_step.comp (contDiff_const.mul contDiff_id)).mul contDiff_const

end Dyadic

open Submersion.Factorization.Dyadic in
/-- Slow denominator, factorization §3 and nonflatness §8. The denominator extends
smoothly to the whole line, vanishes on the negative half-line and works for all
indices, all powers of the independent variable and all natural denominator powers. -/
theorem slow_denominator (A : ℕ → ℝ → ℝ) (hA : ∀ i, Small (A i)) :
    ∃ r : ℝ → ℝ, ContDiff ℝ ∞ r ∧ FlatAt r 0 ∧ (∀ t ≤ 0, r t = 0) ∧
      (∀ t > 0, 0 < r t) ∧ ∀ i s : ℕ, Small (fun t ↦ A i t / r t ^ s) := by
  obtain ⟨k, hk, good⟩ := diagonal A hA
  obtain ⟨sum, smooth⟩ := convergence k hk
  let r (t : ℝ) := ∑' n, part k n t
  have zero (t : ℝ) (ht : t ≤ 0) : r t = 0 := by
    have vanish (n : ℕ) : part k n t = 0 := by
      rw [part, step_low (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (pos n).le) ht), zero_mul]
    simp [r, vanish]
  have lower (t : ℝ) (n : ℕ) (ht : scale n / 2 ≤ t) : scale n ^ k n ≤ r t := by
    have le : 1 / 2 ≤ (scale n)⁻¹ * t := (le_inv_mul_iff₀ (pos n)).mpr (by linarith)
    have h : part k n t ≤ r t := (sum t).le_tsum n fun j _ ↦ part_nonneg k j t
    rwa [part, step_high le, one_mul] at h
  have positive (t : ℝ) (ht : 0 < t) : 0 < r t := by
    by_cases h : t ≤ scale 0
    · obtain ⟨n, _, hn, _⟩ := locate ht h
      exact (pow_pos (pos n) _).trans_le (lower t n hn.le)
    · exact (pow_pos (pos 0) _).trans_le (lower t 0 (by linarith [pos 0]))
  refine ⟨r, smooth, ?_, zero, positive, ?_⟩
  · intro j
    have h : Iio (0 : ℝ) ⊆ {t | iteratedDeriv j r t = 0} := by
      intro t ht
      have localZero : r =ᶠ[𝓝 t] (fun _ ↦ 0) := by
        filter_upwards [isOpen_Iio.mem_nhds ht] with u hu
        exact zero u (le_of_lt hu)
      change iteratedDeriv j r t = 0
      rw [localZero.iteratedDeriv_eq]
      simp
    exact closure_minimal h (isClosed_eq (smooth.continuous_iteratedDeriv j (by simp))
      continuous_const) (show (0 : ℝ) ∈ closure (Iio 0) by simp)
  · intro i s N
    obtain ⟨m, hm⟩ := eventually_atTop.mp (hk.eventually (eventually_ge_atTop (i + s + N + 1)))
    filter_upwards [Ioc_mem_nhdsGT (pos m)] with t ht
    obtain ⟨n, hn, lo, hi⟩ := locate ht.1 ht.2
    have big : i + s + N + 1 ≤ k n := hm n hn
    have small := good n (by omega) i (by omega) t ⟨ht.1, hi⟩
    have ex : N + k n * s ≤ k n ^ 2 := by
      nlinarith [show N ≤ k n by omega, show s + 1 ≤ k n by omega]
    have hpow := pow_le_pow_of_le_one ht.1.le (hi.trans (le_one n)) ex
    have hr := (pow_le_pow_left₀ ht.1.le hi (k n)).trans (lower t n lo.le)
    rw [pow_add, pow_mul] at hpow
    rw [abs_div, abs_of_pos (pow_pos (positive t ht.1) s),
      div_le_iff₀ (pow_pos (positive t ht.1) s)]
    exact (small.trans hpow).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (pow_nonneg ht.1.le _) hr s) (pow_nonneg ht.1.le _))

end Submersion.Factorization
