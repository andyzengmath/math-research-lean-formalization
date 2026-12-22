module

public import Submersion.Interval.Preparation.Extension

/-!
# Estimates for the finite extension on a small circle

An error from lower real jets and a uniform one-order-higher remainder
suffice. The target finite order is fixed before the circle is chosen.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Complex
open scoped ContDiff

namespace Submersion.Interval.Local.Preparation

variable {a B e c : ℝ} {f : ℝ → ℝ} {n k : ℕ} {z : ℂ}

def LowerSmall (k : ℕ) (e : ℝ) (f : ℝ → ℝ) :=
  ∀ j < k, ‖cut 0 j f 0‖ ≤ e

theorem real_mem (h : ‖z‖ < a) : z.re ∈ box a :=
  abs_lt.mp (z.abs_re_le_norm.trans_lt h)

theorem first_error (bf : Bound (box a) (n+1) f B) (h : ‖z‖ < a) (sm : ‖z‖ ≤ 1) :
    ‖extend (n+1) f z - (f 0 : ℂ)‖ ≤ ((n:ℝ)+1) * B * ‖z‖ := by
  have p := (norm_nonneg _).trans_lt h
  have hx := real_mem h
  have b := normal_bound (bf.divided_bound hx) (le_refl n) hx (z.abs_im_le_norm.trans sm)
  have val : ‖f z.re - f 0‖ ≤ ‖z‖ * B := by
    have v := cut_lip bf p hx (j := 0) (by omega)
    rw [cut_zero, Real.norm_eq_abs z.re] at v
    exact v.trans (mul_le_mul_of_nonneg_right z.abs_re_le_norm bf.jets.1)
  rw [extend, normal_first, add_sub_right_comm]
  refine (norm_add_le _ _).trans ?_
  rw [← ofReal_sub, norm_real, norm_mul, norm_mul, norm_I, mul_one, norm_real,
    Real.norm_eq_abs z.im]
  linarith only [val, mul_le_mul z.abs_im_le_norm b (norm_nonneg _) (norm_nonneg _)]

theorem shift_error (bf : Bound (box a) (n+1) f B) (h : ‖z‖ < a)
    (sm : ‖z‖ ≤ 1) (le : k ≤ n) :
    ‖(z.re : ℂ) * (cut z.re n (divided 0 f) z.re : ℂ) * ((z.im : ℂ) * I)^n‖ ≤
      B * ‖z‖ ^ (k+1) := by
  have p := (norm_nonneg _).trans_lt h
  have hx := real_mem h
  have b := cut_val (bf.divided_bound (center_mem p)) hx hx (le_refl n)
  have hp := bf.jets.1
  rw [norm_mul, norm_mul, norm_pow, norm_mul, norm_I, mul_one, norm_real, norm_real,
    norm_real, Real.norm_eq_abs z.re, Real.norm_eq_abs z.im]
  have pow := (pow_le_pow_left₀ (abs_nonneg _) z.abs_im_le_norm n).trans
    (pow_le_pow_of_le_one (norm_nonneg _) sm le)
  refine (mul_le_mul (mul_le_mul z.abs_re_le_norm b (norm_nonneg _) (norm_nonneg _))
    pow (by positivity) (by positivity)).trans_eq ?_
  rw [pow_succ]
  ring

theorem approx (bf : Bound (box a) n f B) (hk : k < n) (pe : 0 ≤ e)
    (low : LowerSmall k e f) (h : ‖z‖ < a) (sm : ‖z‖ ≤ 1) :
    ‖extend n f z - (cut 0 k f 0 : ℂ) * z^k‖ ≤ k*e + n*B*‖z‖^(k+1) := by
  have p := (norm_nonneg _).trans_lt h
  induction k generalizing n f with
  | zero =>
    cases n with
    | zero => omega
    | succ n => simpa [cut_zero] using first_error bf h sm
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      have next : LowerSmall k e (divided 0 f) := by
        intro j hj
        rw [← cut_first]
        exact low _ (by omega)
      have prev := ih (bf.divided_bound (center_mem p)) (by omega) next
      have trans := shift_error bf h sm (k := k+1) (by omega)
      have val : ‖(f 0 : ℂ)‖ ≤ e := (norm_real _).le.trans (low 0 (by omega))
      have eq : extend (n+1) f z - (cut 0 (k+1) f 0 : ℂ) * z^(k+1) =
          (f 0 : ℂ) + z * (extend n (divided 0 f) z -
            (cut 0 k (divided 0 f) 0 : ℂ) * z^k) +
          (z.re : ℂ) * (cut z.re n (divided 0 f) z.re : ℂ) * ((z.im : ℂ) * I)^n := by
        rw [extend_shift bf.on p (real_mem h), cut_first, pow_succ]
        ring
      rw [eq]
      refine (norm_add_le _ _).trans (le_trans
        (add_le_add (norm_add_le _ _) trans) ?_)
      rw [norm_mul, Nat.cast_succ, Nat.cast_succ]
      have small := mul_le_of_le_one_left (mul_nonneg (Nat.cast_nonneg k) pe) sm
      have mult := mul_le_mul_of_nonneg_left prev (norm_nonneg z)
      rw [pow_succ ‖z‖ (k+1)]
      linarith only [val, small, mult]

/-- Choose the circle and allowed size of all lower jets uniformly. -/
theorem tolerance (n k : ℕ) (B : ℝ) {c d : ℝ} (pc : 0 < c) (pd : 0 < d) :
    ∃ r ∈ Ioo (0:ℝ) d, ∃ e : ℝ, 0 < e ∧
      (k:ℝ)*e + (n:ℝ)*B*r^(k+1) < c*r^k := by
  have cb : ContinuousAt (fun t : ℝ ↦ (n:ℝ)*B*t) 0 := by fun_prop
  have near := cb.eventually (gt_mem_nhds (show (n:ℝ)*B*0 < c by simpa using pc))
  have good : ∀ᶠ r in 𝓝[>] (0:ℝ), r ∈ Ioo 0 d := Ioo_mem_nhdsGT pd
  obtain ⟨r, hr, lt⟩ := (good.and (near.filter_mono nhdsWithin_le_nhds)).exists
  have step : (n:ℝ)*B*r^(k+1) < c*r^k := by
    rw [pow_succ', ← mul_assoc]
    exact mul_lt_mul_of_pos_right lt (pow_pos hr.1 _)
  have ce : ContinuousAt (fun t : ℝ ↦ (k:ℝ)*t + (n:ℝ)*B*r^(k+1)) 0 := by fun_prop
  have h := ce.eventually (gt_mem_nhds (by
    simpa using step : (k:ℝ)*0 + (n:ℝ)*B*r^(k+1) < c*r^k))
  obtain ⟨e, he, val⟩ := (good.and (h.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨r, hr, e, he.1, val⟩

end Submersion.Interval.Local.Preparation
