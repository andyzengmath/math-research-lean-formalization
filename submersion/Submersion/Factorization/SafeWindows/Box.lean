module

public import Submersion.Factorization.SafeWindows.Center

/-!
# Integrating the almost-everywhere equations in the coarse box
-/

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Submersion.Factorization.SafeWindows

variable {P Q Z f : ℝ → ℝ} {J : Set ℝ} {p q z dp dq dz a b : ℝ}

def height (P Q Z : ℝ → ℝ) (x : ℝ) := max (10*P x) (max (10*Q x) (|Z x|/5))

structure Safe (P Q Z : ℝ → ℝ) (x : ℝ) : Prop where
  left : P x ≤ 1/50
  right : Q x ≤ 1/50
  radial : |Z x| ≤ 413/100
  first : cost P Z x ≤ 83/1000
  second : cost Q Z x ≤ 83/1000

theorem Safe.strict (s : Safe P Q Z a) : height P Q Z a < 1 := by
  unfold height
  exact max_lt (by linarith [s.left]) (max_lt (by linarith [s.right]) (by linarith [s.radial]))

theorem Safe.good (s : Safe P Q Z a) : ¬ Bad P Q Z a := by
  rintro (h | h)
  · linarith [s.first]
  · linarith [s.second]

theorem cost_bound (n : 0 ≤ P a) (l : P a ≤ 1/50) (r : |Z a| ≤ 413/100) :
    cost P Z a ≤ 83/1000 := by
  unfold cost
  linarith only [pow_le_pow_left₀ n l 2, mul_le_mul r l n (by norm_num)]

theorem rate_bound (n : 0 ≤ p) (hp : p ≤ 1/10) (hz : |z| ≤ 5)
    (h : |dp + 3/2*z*p| ≤ 1/10000) : |dp| ≤ 1 := by
  have w := abs_sub (dp + 3/2*z*p) (3/2*z*p)
  rw [add_sub_cancel_right, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3/2),
    abs_of_nonneg n] at w
  linarith only [w, h, mul_le_mul hz hp n (by norm_num)]

theorem Rates.bounds (e : Rates p q z dp dq dz) (np : 0 ≤ p) (nq : 0 ≤ q)
    (h : max (10*p) (max (10*q) (|z|/5)) ≤ 1) :
    |dp| ≤ 1 ∧ |dq| ≤ 1 ∧ |dz| ≤ 13 := by
  rw [max_le_iff, max_le_iff] at h
  have hp : p ≤ 1/10 := by linarith
  have hq : q ≤ 1/10 := by linarith
  have hz : |z| ≤ 5 := by linarith
  have b : z^2 ≤ 5^2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hz 2
  refine ⟨rate_bound np hp hz e.left, rate_bound nq hq hz e.right, abs_le.mpr ?_⟩
  have d := abs_le.mp e.radial
  constructor <;> linarith [sq_nonneg p, sq_nonneg q, sq_nonneg z,
    pow_le_pow_left₀ np hp 2, pow_le_pow_left₀ nq hq 2]

theorem variation (ac : AbsolutelyContinuousOnInterval f a b) {C : ℝ}
    (d : ∀ᵐ x, x ∈ uIcc a b → |deriv f x| ≤ C) : |f b - f a| ≤ C*|b-a| := by
  rw [← ac.integral_deriv_eq_sub, ← Real.norm_eq_abs]
  apply intervalIntegral.norm_integral_le_of_norm_le_const_ae
  filter_upwards [d] with x hx ht
  rw [Real.norm_eq_abs]
  exact hx (uIoc_subset_uIcc ht)

theorem Controlled.improve (d : Controlled J P Q Z) (inc : uIcc a b ⊆ J)
    (good : Center P Q Z a) (small : |b-a| ≤ 1/100)
    (box : ∀ x ∈ uIcc a b, height P Q Z x ≤ 1) : Safe P Q Z b := by
  have rate : ∀ᵐ t, t ∈ uIcc a b →
      |deriv P t| ≤ 1 ∧ |deriv Q t| ≤ 1 ∧ |deriv Z t| ≤ 13 := by
    filter_upwards [d.rates] with t h ht
    exact (h (inc ht)).bounds (d.p _ (inc ht)) (d.q _ (inc ht)) (box t ht)
  have vp := variation (ac_of_local d.left inc) (rate.mono fun _ h hx ↦ (h hx).1)
  have vq := variation (ac_of_local d.right inc) (rate.mono fun _ h hx ↦ (h hx).2.1)
  have vz := variation (d.radial.mono inc).absolutelyContinuousOnInterval
    (rate.mono fun _ h hx ↦ (h hx).2.2)
  have p : P b ≤ 1/50 := by linarith [good.1, le_abs_self (P b - P a)]
  have q : Q b ≤ 1/50 := by linarith [good.2.1, le_abs_self (Q b - Q a)]
  have z : |Z b| ≤ 413/100 := by
    have le := abs_add_le (Z b - Z a) (Z a)
    rw [sub_add_cancel] at le
    linarith [good.2.2]
  exact ⟨p, q, z, cost_bound (d.p _ (inc right_mem_uIcc)) p z,
    cost_bound (d.q _ (inc right_mem_uIcc)) q z⟩

end Submersion.Factorization.SafeWindows
