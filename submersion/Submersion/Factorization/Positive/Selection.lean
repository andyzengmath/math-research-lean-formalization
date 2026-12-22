module

public import Submersion.Factorization.Positive.Shear

/-!
# A rational choice of phase momentum

Use q times the ratio of the difference and the sum of the two
squared momenta. Since q is strictly positive, this works smoothly
even at accumulated zeros of the transverse speed.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Factorization.Positive

def adjust (q m : ℝ) := q * ((q^2-m)/(q^2+m))

def adjustRate (q m dq dm : ℝ) :=
  dq * ((q^2-m)/(q^2+m) + 4*q^2*m/(q^2+m)^2) - 2*q*q^2*dm/(q^2+m)^2

variable {p q r a dq dm : ℝ}

theorem ratio_le (m : ℝ) (hm : 0 ≤ m) (hq : 0 < q) :
    |(q^2-m)/(q^2+m)| ≤ 1 := by
  have h := add_pos_of_pos_of_nonneg (sq_pos_of_pos hq) hm
  rw [abs_div, abs_of_pos h, div_le_one h, abs_le]
  constructor <;> linarith [sq_nonneg q]

theorem adjust_le (hq : 0 < q) (hm : 0 ≤ p) : |adjust q p| ≤ q := by
  rw [adjust, abs_mul, abs_of_pos hq]
  exact mul_le_of_le_one_right hq.le (ratio_le p hm hq)

theorem adjust_gap (hq : 0 < q) (hm : 0 ≤ p) :
    |q^2 - adjust q p ^ 2| ≤ 4*p := by
  have den : 0 < q^2 + p := by positivity
  have eq : q^2 - adjust q p ^ 2 = 4*p*(q^2/(q^2+p))^2 := by
    unfold adjust
    field_simp
    ring
  have le : q^2/(q^2+p) ≤ 1 := (div_le_one den).mpr (le_add_of_nonneg_right hm)
  rw [eq, abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) le)

theorem adjust_small (p : ℝ) (hq : 0 < q) :
    adjust q (p^2) ^ 2 ≤ |q^2-p^2| ∧ p*|adjust q (p^2)| ≤ |q^2-p^2| := by
  have den : 0 < q^2+p^2 := by positivity
  have e : (q^2+p^2)*|adjust q (p^2)| = q*|q^2-p^2| := by
    rw [adjust, abs_mul, abs_of_pos hq, abs_div, abs_of_pos den]
    field_simp
  have b := adjust_le hq (sq_nonneg p)
  have step : q*|adjust q (p^2)| ≤ |q^2-p^2| := by
    apply (mul_le_mul_iff_of_pos_left hq).mp
    linarith only [e, mul_nonneg (sq_nonneg p) (abs_nonneg (adjust q (p^2)))]
  constructor
  · rw [← sq_abs, sq]
    exact (mul_le_mul_of_nonneg_right b (abs_nonneg _)).trans step
  apply (mul_le_mul_iff_of_pos_left hq).mp
  linarith only [e, mul_le_mul_of_nonneg_right (show q*p ≤ q^2+p^2 by
    nlinarith [sq_nonneg (q-p)]) (abs_nonneg (adjust q (p^2)))]

theorem selection (hq : 0 < q) (hp : 0 ≤ p) (hr : 0 < r) (low : -2*r ≤ a)
    (diff : |q^2 - p^2 - a| ≤ 106*r) (cross : a*p^2 ≤ 20*(r*p^2 + r^2)) :
    |a - adjust q (p^2)^2| ≤ 200*r ∧ p*|adjust q (p^2)| ≤ 200*r := by
  rw [abs_le] at diff
  rcases le_or_gt a (40*r) with small | big
  · have b : |q^2 - p^2| ≤ 146*r := by
      rw [abs_le]
      constructor <;> linarith
    obtain ⟨l, t⟩ := adjust_small p hq
    rw [abs_le]
    exact ⟨⟨by linarith only [low, l, b, hr],
      by linarith only [small, sq_nonneg (adjust q (p^2)), hr]⟩, by linarith only [t, b, hr]⟩
  have le : p^2 ≤ r := by
    apply (mul_le_mul_iff_of_pos_left hr).mp
    linarith only [cross, mul_le_mul_of_nonneg_right big.le (sq_nonneg p)]
  have mul : p^2 * q^2 ≤ 147*r^2 := by
    have up : q^2 ≤ a + 107*r := by linarith only [diff, le]
    linarith only [cross, mul_le_mul_of_nonneg_left up (sq_nonneg p),
      mul_le_mul_of_nonneg_left le hr.le]
  have gap := abs_le.mp (adjust_gap hq (sq_nonneg p))
  constructor
  · rw [abs_le]
    constructor <;> linarith only [gap, le, diff, sq_nonneg p, hr]
  apply (mul_le_mul_of_nonneg_left (adjust_le hq (sq_nonneg p)) hp).trans
  apply (sq_le_sq₀ (by positivity : 0 ≤ p*q) (by positivity : 0 ≤ 200*r)).mp
  linarith only [mul, sq_nonneg r]

theorem adjust_rate (hq : 0 < q) (hr : 0 ≤ r)
    (hd : |dq| ≤ 2500*r) (hm : |dm| ≤ 4*r*p) :
    |adjustRate q (p^2) dq dm| ≤ 5004*r := by
  have den : 0 < q^2+p^2 := by positivity
  have b : |(q^2-p^2)/(q^2+p^2) + 4*q^2*p^2/(q^2+p^2)^2| ≤ 2 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (by positivity : 0 ≤ 4*q^2*p^2/(q^2+p^2)^2)]
    have le : 4*q^2*p^2/(q^2+p^2)^2 ≤ 1 :=
      (div_le_one (sq_pos_of_pos den)).mpr (by linarith [sq_nonneg (q^2-p^2)])
    linarith only [le, ratio_le _ (sq_nonneg p) hq]
  have err : |2*q*q^2*dm/(q^2+p^2)^2| ≤ 4*r := by
    rw [abs_div, abs_of_nonneg (sq_nonneg (q^2+p^2)), div_le_iff₀ (sq_pos_of_pos den),
      abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2*q*q^2)]
    refine (mul_le_mul_of_nonneg_left hm (by positivity)).trans ?_
    have le : 2*q*p ≤ q^2+p^2 := by linarith only [sq_nonneg (q-p)]
    have le' := mul_le_mul le (le_add_of_nonneg_right (sq_nonneg p) : q^2 ≤ q^2+p^2)
      (sq_nonneg q) den.le
    linarith only [mul_le_mul_of_nonneg_left le' hr]
  unfold adjustRate
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  linarith only [mul_le_mul hd b (abs_nonneg _) (by positivity), err]

end Submersion.Factorization.Positive
