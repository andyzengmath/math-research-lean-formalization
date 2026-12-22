module

public import Submersion.Factorization.Positive.Shear

/-!
# Normalized scalar data for a strictly positive momentum

At finite regularity the scalar momentum can be given by a formula.
The cubic correction cancels the large derivative of the discriminant.
The last, positive term keeps its square root smooth.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Factorization.Positive

/-- Squared momentum divided by the squared size times the squared speed scale. -/
def rad (p u b : ℝ) := 1 - 4*p - u^2 - p*b*u^3 + 100*p^2

structure Shape (p u b : ℝ) : Prop where
  pos : 0 < p
  small : p ≤ 1
  speed : |u| ≤ 1
  cubic : |b| ≤ 6
  test : 0 ≤ 1 - u^2 - 4*p*u^2 - p*b*u^3 + 2*p^2*u^4

def rate (u b τ : ℝ) := 3*b + 4*τ + 4*u

def change (p u b c τ : ℝ) :=
  3*b*(1-(1-4*p)*u^2) - c*p*u^3 + 2*b*p*u^3*rate u b τ +
    100*(2*p*τ + 4*p*u - p^2*rate u b τ)

variable {p u b c τ q : ℝ}

theorem cubic_bound (pp : 0 ≤ p) (le : p ≤ 1) (hu : |u| ≤ 1)
    (lower : 0 ≤ p^2 + 2*p*u + (1-4*p) + b + 2)
    (upper : 0 ≤ p^2 - 2*p*u + (1-4*p) - b + 2) : |b| ≤ 6 := by
  rw [abs_le] at hu ⊢
  have p2 := pow_le_one₀ pp le (n := 2)
  constructor <;> nlinarith only [p2, lower, upper, mul_le_mul_of_nonneg_left hu.2 pp,
    mul_le_mul_of_nonneg_left hu.1 pp, pp]

namespace Shape

variable (h : Shape p u b)

include h

theorem speed_pow (n : ℕ) : |u^n| ≤ 1 := by
  rw [abs_pow]
  exact pow_le_one₀ (abs_nonneg _) h.speed

theorem cubic_term : |p*b*u^3| ≤ 6*p := by
  rw [abs_mul, abs_mul, abs_of_pos h.pos]
  exact (mul_le_of_le_one_right (by have := h.pos; positivity) (h.speed_pow 3)).trans
    ((mul_le_mul_of_nonneg_left h.cubic h.pos.le).trans_eq (mul_comm _ _))

theorem gap : 1-u^2 ≤ rad p u b + 10*p := by
  unfold rad
  linarith only [(abs_le.mp h.cubic_term).2, sq_nonneg p]

theorem floor : p^2 ≤ rad p u b := by
  have u4 := (le_abs_self _).trans (h.speed_pow 4)
  have t := h.test
  have b : 0 ≤ rad p u b + 4*p*(1-u^2) - 98*p^2 := by
    unfold rad
    linarith only [t, mul_le_mul_of_nonneg_left u4 (sq_nonneg p)]
  by_contra! bad
  have e : 4*p*(1-u^2) ≤ 44*p^2 := by
    have v : 1-u^2 ≤ 11*p := by linarith [h.gap, mul_le_of_le_one_right h.pos.le h.small]
    linarith only [mul_le_mul_of_nonneg_left v h.pos.le]
  linarith [sq_nonneg p]

theorem rad_pos : 0 < rad p u b := (sq_pos_of_pos h.pos).trans_le h.floor

theorem ceiling : rad p u b ≤ 121 := by
  unfold rad
  linarith only [(abs_le.mp h.cubic_term).1, sq_nonneg u, h.small, h.pos,
    pow_le_one₀ h.pos.le h.small (n := 2)]

theorem error : |rad p u b - (1 - 4*p - u^2)| ≤ 106*p := by
  have e := mul_le_of_le_one_right h.pos.le h.small
  rw [abs_le]
  unfold rad
  constructor <;> linarith only [abs_le.mp h.cubic_term, e, h.pos, sq_nonneg p]

theorem near_one (pq : 0 ≤ q) (eq : q^2 = rad p u b) :
    |1-(1-4*p)*u^2| ≤ 25*q := by
  have pu := h.speed_pow 2
  rw [abs_of_nonneg (sq_nonneg _)] at pu
  have pq' := (sq_le_sq₀ h.pos.le pq).mp (h.floor.trans_eq eq.symm)
  have ql : q ≤ 11 := by nlinarith only [h.ceiling, eq]
  rw [abs_le]
  constructor <;> linarith only [pu, pq, h.gap, eq, pq', mul_le_mul_of_nonneg_left pu h.pos.le,
    mul_nonneg h.pos.le (sq_nonneg u), mul_le_mul_of_nonneg_right ql pq]

theorem rate_bound (ht : |τ| ≤ 2) : |rate u b τ| ≤ 30 := by
  rw [abs_le] at ht ⊢
  unfold rate
  constructor <;> linarith only [ht, abs_le.mp h.speed, abs_le.mp h.cubic]

theorem change_bound (pq : 0 ≤ q) (eq : q^2 = rad p u b)
    (hc : |c| ≤ 16) (ht : |τ| ≤ 2) : |change p u b c τ| ≤ 5000*q := by
  have pp := h.pos.le
  have ps := h.small
  have le := (sq_le_sq₀ pp pq).mp (h.floor.trans_eq eq.symm)
  have est := h.rate_bound ht
  have left : |3*b*(1-(1-4*p)*u^2)| ≤ 3*6*(25*q) := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 3)]
    gcongr
    · exact h.cubic
    · exact h.near_one pq eq
  have mid : |c*p*u^3| ≤ 16*p*1 := by
    rw [abs_mul, abs_mul, abs_of_nonneg pp]
    gcongr
    exact h.speed_pow 3
  have extra : |2*b*p*u^3*rate u b τ| ≤ 2*6*p*1*30 := by
    simp only [abs_mul, abs_of_nonneg pp, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    gcongr
    · exact h.cubic
    · exact h.speed_pow 3
  have last : |2*p*τ+4*p*u-p^2*rate u b τ| ≤ 38*p := by
    have u := abs_le.mp h.speed
    have t := abs_le.mp ht
    have v := abs_le.mp est
    rw [abs_le]
    constructor <;> linarith only [mul_le_mul_of_nonneg_left u.1 pp,
      mul_le_mul_of_nonneg_left u.2 pp, mul_le_mul_of_nonneg_left t.1 pp,
      mul_le_mul_of_nonneg_left t.2 pp, mul_le_mul_of_nonneg_left v.1 (sq_nonneg p),
      mul_le_mul_of_nonneg_left v.2 (sq_nonneg p), mul_le_of_le_one_right pp ps]
  unfold change
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp last, abs_le.mp extra, abs_le.mp mid, abs_le.mp left,
    le, pq]

end Shape

end Submersion.Factorization.Positive
