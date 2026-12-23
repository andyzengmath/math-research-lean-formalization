import Hopf.Analysis

/-! Scalar absorption in the recentered curvature estimate (6.7). -/

namespace Hopf.Ambient.Article

private theorem weighted_young {b : ℝ} (hb : 0 < b) (A x y : ℝ) :
    2*A*x*y ≤ b/2*x^2 + (2*A^2/b)*y^2 := by
  calc
    2*A*x*y ≤ (b^2*x^2 + 4*A^2*y^2)/(2*b) := by
      apply (le_div_iff₀ (by positivity)).2
      nlinarith only [sq_nonneg (b*x - 2*A*y)]
    _ = _ := by field_simp; ring

private theorem recentered_cost {b A t q w d : ℝ}
    (hb : 0 < b) (hA : 0 < A) (ht : 0 < t) (ht1 : t ≤ 1)
    (hq : 0 ≤ q) (hw : 0 ≤ w) (hd : 0 ≤ d)
    (hq4 : q ≤ t^4) (hAq : A*q ≤ b/4*t^4) :
    q*(A*(t^2*w + t^4*d + w^2 + d^2)) + q^2*(A*(t^4 + w + d)) + A*q^3 ≤
      3*b/4*(w^2 + t^4*d^2) + (2*A + 4*A^2/b)*(q^2*t^4) := by
  have ht42 : t^4 ≤ t^2 := pow_le_pow_of_le_one ht.le ht1 (by decide)
  have ht4 : t^4 ≤ 1 := pow_le_one₀ ht.le ht1
  have qw := mul_le_mul_of_nonneg_right (hq4.trans ht42) (show 0 ≤ A*q*w by positivity)
  have qd := mul_le_mul_of_nonneg_right hq4 (show 0 ≤ A*q*d by positivity)
  have cw := mul_le_mul_of_nonneg_right
    (hAq.trans (mul_le_of_le_one_right (by positivity) ht4)) (sq_nonneg w)
  have cd := mul_le_mul_of_nonneg_right hAq (sq_nonneg d)
  have tail := mul_le_mul_of_nonneg_right hq4 (show 0 ≤ A*q^2 by positivity)
  linear_combination qw + qd + cw + cd + tail + weighted_young hb A w (q*t^2) +
    weighted_young hb A (t^2*d) (q*t^2)

/-- The scalar lower bound in (6.7), retaining a quarter of the transverse coercivity. -/
theorem absorb_recentered {b A : ℝ} (hb : 0 < b) (hA : 0 < A) :
    ∃ c K : ℝ, 0 < c ∧ c ≤ 1 ∧ 0 < K ∧ ∀ t r B l i R w d : ℝ,
      0 < t → t ≤ 1 → |r| ≤ c*t^4 → 0 ≤ w → 0 ≤ d →
      b*(w^2 + t^4*d^2) ≤ B →
      |l| ≤ A*(t^2*w + t^4*d + w^2 + d^2) →
      |i - (16/9)*t^3| ≤ A*(t^4 + w + d) →
      |R - (B + r*l + r^2*i)| ≤ A*|r|^3 →
      b/4*(w^2 + t^4*d^2) + (16/9)*r^2*t^3 -
        K*(r^2*t^4 + r^4/t^4 + |r|^3) ≤ R := by
  let c := min 1 (b/(4*A))
  let K := 2*A + 4*A^2/b
  have hc : c ≤ 1 := min_le_left _ _
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨c, K, lt_min zero_lt_one (div_pos hb (by positivity)), hc, hK, ?_⟩
  intro t r B l i R w d ht ht1 hr hw hd hB hl hi hR
  have hr4 := hr.trans (mul_le_of_le_one_left (show 0 ≤ t^4 by positivity) hc)
  have hAc : A*c ≤ b/4 := by
    have hc' : c ≤ b/(4*A) := min_le_right _ _
    linarith only [(le_div_iff₀ (show 0 < 4*A by positivity)).mp hc']
  have hAr : A*|r| ≤ b/4*t^4 := calc
    A*|r| ≤ A*(c*t^4) := mul_le_mul_of_nonneg_left hr hA.le
    _ = A*c*t^4 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hAc (by positivity)
  have cost := recentered_cost hb hA ht ht1 (abs_nonneg r) hw hd hr4 hAr
  rw [sq_abs] at cost
  have lin : -(|r| * (A*(t^2*w + t^4*d + w^2 + d^2))) ≤ r*l := calc
    _ ≤ -(|r| * |l|) := neg_le_neg (mul_le_mul_of_nonneg_left hl (abs_nonneg r))
    _ = -|r*l| := by rw [abs_mul]
    _ ≤ _ := neg_abs_le _
  have quad := mul_le_mul_of_nonneg_left (abs_le.mp hi).1 (sq_nonneg r)
  have extra : K*(r^2*t^4) ≤ K*(r^2*t^4 + r^4/t^4 + |r|^3) := by
    apply mul_le_mul_of_nonneg_left _ hK.le
    linarith only [show 0 ≤ r^4/t^4 by positivity, show 0 ≤ |r|^3 by positivity]
  change _ ≤ _ + K*(r^2*t^4) at cost
  linarith only [hB, lin, quad, (abs_le.mp hR).1, cost, extra]

/-- In the unit wedge each of the three error terms is bounded by the first. -/
theorem recentered_error_le {t r : ℝ} (ht : 0 < t) (hr : |r| ≤ t^4) :
    r^2*t^4 + r^4/t^4 + |r|^3 ≤ 3*(r^2*t^4) := by
  have hsq := pow_le_pow_left₀ (abs_nonneg r) hr 2
  rw [sq_abs] at hsq
  have h4 : r^4/t^4 ≤ r^2*t^4 := by
    apply (div_le_iff₀ (pow_pos ht 4)).2
    linarith only [mul_le_mul_of_nonneg_left hsq (sq_nonneg r)]
  have h3 : |r|^3 = r^2*|r| := by rw [pow_succ, sq_abs]
  linarith only [h4, h3, mul_le_mul_of_nonneg_left hr (sq_nonneg r)]

end Hopf.Ambient.Article
