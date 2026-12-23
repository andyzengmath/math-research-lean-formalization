import Hopf.ProfileDerivativeError

/-!
# Absorbing the remainder in a fixed normal tube
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Reduction

open Cheeger Deformation Slope

open Tube

private theorem absorb {u J T C t : ℝ} (hT : 0 ≤ T) (hJ : 8/63 * T ≤ J)
    (he : |u - t^4 * J| ≤ C * |t|^5 * T) (ht : C * |t| ≤ 4/63) :
    4/63 * (t^4 * T) ≤ u := by
  have h : C * |t|^5 * T ≤ 4/63 * (t^4 * T) := calc
    _ = C * |t| * (|t|^4 * T) := by ring
    _ ≤ 4/63 * (|t|^4 * T) := mul_le_mul_of_nonneg_right ht (by positivity)
    _ = _ := by rw [Even.pow_abs (by decide : Even 4)]
  linarith only [(abs_le.mp (he.trans h)).1, mul_le_mul_of_nonneg_left hJ
    (show 0 ≤ t^4 by positivity)]

variable {L : Lifts} {b r d t : ℝ} {h : NormalDirections L}
  {hb : Window L b} {s : Motion}

theorem reduced_lower (z : Axes) {C : ℝ}
    (he : |error L s z t| ≤ C * |t|^5 * tiltSq z.val) (ht : C * |t| ≤ 4/63) :
    4/63 * (t^4 * tiltSq z.val) ≤ reduced (family L) s z t :=
  absorb (tilt_nonneg _) (profile_lower z.property) he ht

/-- The two terms use the same radius and time for every oriented anchor. -/
theorem fiber_lower (hm : Minimizer (data h hb) r d s) (ht : |t| < d)
    (z : Axes) (hz : 4/63 * (t^4 * tiltSq z.val) ≤ reduced (family L) s z t)
    {v : Four} (hv : ‖v‖ < r) :
    min r (4/63) * (‖v - s z t‖^2 + t^4 * tiltSq z.val) ≤ family L z t v := by
  rw [mul_add,add_comm]
  exact (add_le_add ((mul_le_mul_of_nonneg_right (min_le_right _ _)
    (mul_nonneg (by positivity) (tilt_nonneg _))).trans hz)
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))).trans (hm.growth z ht hv)

theorem lower_zero (hm : Minimizer (data h hb) r d s) (ht : |t| < d) (hne : t ≠ 0)
    (z : Axes) (v : Four) :
    min r (4/63) * (‖v - s z t‖^2 + t^4 * tiltSq z.val) = 0 ↔
      v = 0 ∧ tiltSq z.val = 0 := by
  have hr := hm.time.trans_le hm.size
  have hpos : 0 < min r (4/63) := lt_min hr (by norm_num)
  rw [mul_eq_zero,or_iff_right hpos.ne', add_eq_zero_iff_of_nonneg (sq_nonneg _)
    (mul_nonneg (by positivity) (tilt_nonneg _)), sq_eq_zero_iff,norm_eq_zero,sub_eq_zero,
    mul_eq_zero,or_iff_right (pow_ne_zero 4 hne)]
  exact and_congr_left fun hz ↦ by rw [(centered_minimum hm ht hz).1]

end Hopf.Ambient.Reduction
