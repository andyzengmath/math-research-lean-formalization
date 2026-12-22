module

public import Submersion.Factorization.Density.Levels
public import Submersion.Interval.Assembly.Bounds

/-!
# Truncating a finite-order factor near a closed set

The product tends to zero through order n when the factor has zero
jets through order n+1. Its size controls both sides of a transition
between two adjacent pairs.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Real
open scoped ContDiff

namespace Submersion.Factorization.Density

open Interval.Assembly

def turn (t : ℝ) := π / 2 * smoothTransition (t-5)

def phase (D : Gaps) (r x : ℝ) := turn (8 / r * D.distance x)

theorem turn_smooth : ContDiff ℝ ∞ turn :=
  contDiff_const.mul (smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))

variable (D : Gaps) {r x : ℝ}

theorem low (p : 0 < r) (h : D.distance x ≤ 5*r/8) : phase D r x = 0 := by
  unfold phase turn
  rw [smoothTransition.zero_of_nonpos, mul_zero]
  rw [div_mul_eq_mul_div, sub_nonpos, div_le_iff₀ p]
  linarith

theorem high (p : 0 < r) (h : 3*r/4 ≤ D.distance x) : phase D r x = π/2 := by
  unfold phase turn
  rw [smoothTransition.one_of_one_le, mul_one]
  rw [div_mul_eq_mul_div, le_sub_iff_add_le, le_div_iff₀ p]
  linarith

theorem near_zero (p : 0 < r) (hx : x ∈ D.zeros) :
    phase D r =ᶠ[𝓝 x] fun _ ↦ 0 := by
  have l : D.distance x < 5*r/8 := by rw [D.zero hx]; positivity
  filter_upwards [D.continuous.continuousAt.eventually (gt_mem_nhds l)] with t ht
  exact low D p (le_of_lt ht)

theorem phase_smooth (p : 0 < r) : ContDiff ℝ ∞ (phase D r) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ D.zeros
  · exact contDiffAt_const.congr_of_eventuallyEq (near_zero D p hx)
  · exact turn_smooth.contDiffAt.comp x (contDiffAt_const.mul (D.smooth hx))

private theorem product_estimate {n : ℕ} {u w : ℝ → ℝ} {A B d : ℝ} (pd : 0 < d)
    (small : d ≤ 1) (a : 0 ≤ A) (b : 0 ≤ B) (su : ContDiff ℝ n u) (sw : ContDiff ℝ ∞ w)
    (hu : ∀ j ≤ n, ‖iteratedDeriv j u x‖ ≤ B * d^(n+1-j))
    (hw : ∀ j ≤ n, ‖iteratedDeriv j w x‖ * d^j ≤ A) (j : ℕ) (hj : j ≤ n) :
    ‖iteratedDeriv j (fun t ↦ w t * u t) x‖ ≤ 2^n*A*B*d := by
  have h (k : ℕ) (hk : k ≤ j) : ‖iteratedDeriv k u x‖ * d ^ k ≤ B * d^(n+1) := by
    apply (mul_le_mul_of_nonneg_right (hu k (hk.trans hj)) (pow_nonneg pd.le k)).trans
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]
  apply le_of_mul_le_mul_right _ (pow_pos pd j)
  refine (weighted_smul pd (sw.contDiffAt.of_le (by simp))
    (su.contDiffAt.of_le (by exact_mod_cast hj)) (fun k l ↦ hw k (l.trans hj)) h).trans ?_
  rw [mul_assoc _ d, ← pow_succ', ← mul_assoc _ B]
  exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) hj) a) b)
    (pow_le_pow_of_le_one pd.le small (by omega)) (by positivity) (by positivity)

/-- A single radius works across all gaps and all derivatives through n. -/
theorem small_product {n : ℕ} {u w : ℝ → ℝ}
    (s : ContDiff ℝ (↑(n+1+(n+1))) u)
    (z : ∀ x ∈ D.zeros, ∀ j ≤ n+1, iteratedDeriv j u x = 0)
    (sw : ContDiff ℝ ∞ w) (endval : w (π/2) = 0) {ε : ℝ} (pe : 0 < ε) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x j, j ≤ n →
      ‖iteratedDeriv j (fun t ↦ w (phase D r t) * u t) x‖ ≤ ε := by
  obtain ⟨A, a, bound⟩ := D.scaled_bound n _ (sw.comp turn_smooth)
  obtain ⟨B, b, size⟩ := D.jet_estimate s z
  have pos : 0 < 2^n*A*B+1 := by positivity
  filter_upwards [Ioc_mem_nhdsGT (lt_min zero_lt_one (div_pos pe pos))] with r hr
  obtain ⟨pr, le⟩ := hr
  intro x j hj
  by_cases hx : x ∈ D.zeros
  · have eq : (fun t ↦ w (phase D r t) * u t) =ᶠ[𝓝 x] fun t ↦ w 0 * u t := by
      filter_upwards [near_zero D pr hx] with t ht
      rw [ht]
    rw [eq.iteratedDeriv_eq, iteratedDeriv_const_mul_field, z x hx j (by omega),
      mul_zero, norm_zero]
    exact pe.le
  by_cases big : r < D.distance x
  · have eq : (fun t ↦ w (phase D r t) * u t) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [D.continuous.continuousAt.eventually (lt_mem_nhds big)] with t ht
      rw [high D pr (show 3*r/4 ≤ D.distance t from (by linarith : 3*r/4 ≤ r).trans ht.le),
        endval, zero_mul]
    rw [eq.iteratedDeriv_eq]
    simpa using pe.le
  have d := le_of_not_gt big
  have su : ContDiff ℝ n u := s.of_le (by exact_mod_cast (by omega : n ≤ n+1+(n+1)))
  have sc : 8 / r * D.distance x ≤ 8 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ pr]
    linarith
  refine (product_estimate (D.pos hx) (d.trans (le_min_iff.mp le).1) a b su
    (sw.comp (phase_smooth D pr)) (fun k l ↦ size x k (by omega))
    (fun k l ↦ bound k l _ (by positivity) x hx sc) j hj).trans ?_
  rw [mul_comm _ (D.distance x)]
  exact (mul_le_mul d (le_add_of_nonneg_right zero_le_one)
    (by positivity) pr.le).trans ((le_div_iff₀ pos).mp (le_min_iff.mp le).2)

end Submersion.Factorization.Density
