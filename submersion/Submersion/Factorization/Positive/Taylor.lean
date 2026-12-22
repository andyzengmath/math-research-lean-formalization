module

public import Submersion.Interval.Preparation.Jets

/-!
# Positive quartic repair on the whole real line

Inside the window use the fourth divided difference. Outside it the
four bounded lower coefficients suffice. We express the repaired
polynomial in reciprocal displacement to allow the algebraic shear.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Factorization.Positive

open Submersion.Interval.Local Submersion.Interval.Local.Preparation

variable {r A : ℝ} {g : ℝ → ℝ}

theorem far_term (pr : 0 < r) (lr : r ≤ 1) (p : 0 ≤ A) {t c : ℝ}
    (far : r * |t| ≤ 1) (small : ‖c‖ ≤ r^4*A/4) {i : ℕ} (le : i ≤ 4) :
    -(A/4) ≤ c * t^i := by
  apply (abs_le.mp _).1
  rw [abs_mul, abs_pow]
  have v := pow_le_one₀ (mul_nonneg pr.le (abs_nonneg t)) far (n := i)
  rw [mul_pow] at v
  have est := (mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one pr.le lr le) (pow_nonneg (abs_nonneg t) i)).trans v
  rw [Real.norm_eq_abs] at small
  exact (mul_le_mul_of_nonneg_right small (pow_nonneg (abs_nonneg t) i)).trans
    (by linarith only [mul_le_mul_of_nonneg_left est p])

theorem repair (pr : 0 < r) (lr : r ≤ 1) (p : 0 ≤ A)
    (bg : Bound (box r) 4 g (r^4*A/4)) (nn : ∀ y ∈ box r, 0 ≤ g y) (t : ℝ) :
    0 ≤ cut 0 0 g 0 * t^4 + cut 0 1 g 0 * t^3 +
      cut 0 2 g 0 * t^2 + cut 0 3 g 0 * t + A := by
  have z := center_mem pr
  rcases le_or_gt (r * |t|) 1 with far | near
  · have lower (i j : ℕ) (hi : i ≤ 4) (hj : j ≤ 4) :=
      far_term pr lr p far (cut_val bg z z hi) hj
    linarith only [lower 0 4 (by decide) le_rfl, lower 1 3 (by decide) (by decide),
      lower 2 2 (by decide) (by decide), lower 3 1 (by decide) (by decide)]
  have tn : t ≠ 0 := by rintro rfl; norm_num at near
  have up : t⁻¹ ∈ box r := abs_lt.mp (by
    rw [abs_inv, inv_lt_iff_one_lt_mul₀ (abs_pos.mpr tn)]
    exact near)
  have val := cut_val bg z up (le_refl 4)
  have le : cut 0 4 g t⁻¹ ≤ A := by
    rw [Real.norm_eq_abs] at val
    linarith only [(le_abs_self _).trans val, p,
      mul_le_mul_of_nonneg_right (pow_le_one₀ pr.le lr (n := 4)) p]
  have eq (j : ℕ) : t * (cut 0 j g t⁻¹ - cut 0 j g 0) = cut 0 (j+1) g t⁻¹ := by
    rw [cut_shift bg.on z j _ up, sub_zero, mul_inv_cancel_left₀ tn]
  have lhs : 0 ≤ t^4 * cut 0 0 g t⁻¹ + (A - cut 0 4 g t⁻¹) :=
    add_nonneg (mul_nonneg (by positivity) (nn _ up)) (sub_nonneg.mpr le)
  refine lhs.trans_eq ?_
  linear_combination t^3 * eq 0 + t^2 * eq 1 + t * eq 2 + eq 3

theorem fourth_cut (pr : 0 < r) (lr : r ≤ 1) (p : 0 ≤ A)
    (bg : Bound (box r) 4 g (r^4*A/4)) : |cut 0 4 g 0| ≤ A := by
  have z := center_mem pr
  have b := cut_val bg z z (le_refl 4)
  rw [Real.norm_eq_abs] at b
  linarith only [b, p, mul_le_mul_of_nonneg_right (pow_le_one₀ pr.le lr (n := 4)) p]

end Submersion.Factorization.Positive
