module

public import Submersion.Interval.Monic.Vanishing

/-!
# Uniform weighted derivatives at nonreal roots

Use the positive weight max(|x−z|, b) at the point of evaluation. The
derivative of the quadratic is bounded by twice this weight. Each
differentiation of the reciprocal therefore costs just one extra power.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Interval.Local

open Assembly

variable {x z b d : ℝ}

def reciprocal (z b t : ℝ) := (quad z b t)⁻¹

def slope (z x : ℝ) := 2 * (x-z)

theorem quad_pos (z : ℝ) (p : 0 < b) (x : ℝ) : 0 < quad z b x :=
  add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos p)

theorem reciprocal_smooth (z : ℝ) (p : 0 < b) : ContDiff ℝ ∞ (reciprocal z b) := by
  have q : ContDiff ℝ ∞ (quad z b) := by unfold quad; fun_prop
  exact q.inv (fun t ↦ (quad_pos z p t).ne')

theorem reciprocal_deriv (z : ℝ) (p : 0 < b) :
    deriv (reciprocal z b) = fun t ↦ -(reciprocal z b t • (reciprocal z b t • slope z t)) := by
  funext t
  have dq : HasDerivAt (quad z b) (slope z t) t := by
    unfold quad slope
    simpa using
      ((((hasDerivAt_id' t).sub_const z).fun_pow 2).add_const (b^2))
  unfold reciprocal
  rw [(dq.fun_inv (quad_pos z p t).ne').deriv]
  simp only [smul_eq_mul, div_eq_mul_inv, ← inv_pow]
  ring

private theorem slope_bound (pd : 0 < d) (le : ‖x-z‖ ≤ d) (j : ℕ) :
    ‖iteratedDeriv j (slope z) x‖ * d^j ≤ 2*d := by
  cases j with
  | zero =>
    rw [iteratedDeriv_zero, slope, norm_mul, pow_zero, mul_one,
      Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_left le (by norm_num)
  | succ j =>
    have h : deriv (slope z) = fun _ ↦ 2 := by
      funext t
      unfold slope
      simpa only [mul_one] using (((hasDerivAt_id' t).sub_const z).const_mul 2).deriv
    rw [iteratedDeriv_succ', h, iteratedDeriv_const]
    split
    · subst j
      norm_num
    · simp only [norm_zero, zero_mul]
      positivity

def recipCost : ℕ → ℝ
  | 0 => 1
  | n+1 => max (recipCost n) (2^n * recipCost n * (2^n * recipCost n * 2))

theorem recip_nonneg (n : ℕ) : 0 ≤ recipCost n := by
  induction n with
  | zero => exact zero_le_one
  | succ n ih => exact ih.trans (le_max_left _ _)

theorem reciprocal_bound (pb : 0 < b) (pd : 0 < d) (le : ‖x-z‖ ≤ d)
    (lower : d^2 ≤ quad z b x) (n : ℕ) :
    ∀ j ≤ n, ‖iteratedDeriv j (reciprocal z b) x‖ * d^j ≤ recipCost n / d^2 := by
  induction n with
  | zero =>
    intro j hj
    rw [show j = 0 by omega, iteratedDeriv_zero, pow_zero, mul_one, reciprocal,
      norm_inv, Real.norm_of_nonneg (quad_pos z pb x).le, recipCost, one_div]
    exact (inv_le_inv₀ (quad_pos z pb x) (pow_pos pd 2)).mpr lower
  | succ n ih =>
    intro j hj
    rcases Nat.eq_or_lt_of_le hj with rfl | lt
    · have u := reciprocal_smooth z pb
      have v : ContDiff ℝ ∞ (slope z) := by unfold slope; fun_prop
      have su : ContDiffAt ℝ n (reciprocal z b) x := u.contDiffAt.of_le (by simp)
      have sv : ContDiffAt ℝ n (slope z) x := v.contDiffAt.of_le (by simp)
      have low (k : ℕ) (hk : k ≤ n) :
          ‖iteratedDeriv k (fun t ↦ reciprocal z b t • slope z t) x‖ * d^k ≤
            2^n * (recipCost n / d^2) * (2*d) := by
        have a := weighted_smul (n := k) pd (su.of_le (by exact_mod_cast hk))
          (sv.of_le (by exact_mod_cast hk)) (fun i l ↦ ih i (l.trans hk))
          (fun i _ ↦ slope_bound pd le i)
        have pos := recip_nonneg n
        exact a.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by norm_num) hk) (by positivity)) (by positivity))
      have high := weighted_smul pd su (su.smul sv) ih low
      rw [iteratedDeriv_succ', reciprocal_deriv z pb, iteratedDeriv_fun_neg, norm_neg,
        pow_succ d, ← mul_assoc, recipCost]
      apply (mul_le_mul_of_nonneg_right high pd.le).trans
      apply le_trans _ (div_le_div_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
      exact le_of_eq (by field_simp)
    · exact (ih j (by omega)).trans
        (div_le_div_of_nonneg_right (le_max_left _ _) (sq_nonneg _))

end Submersion.Interval.Local
