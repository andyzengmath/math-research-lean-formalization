import Hopf.Analysis

/-!
# One functional on two tangent subspaces

The differential is bounded on the ambient space, small on all frame
velocities, and smaller still along the background flat locus. The error
in the first approximation costs only the square of the displacement.
The error in the second also involves the four level equations.
-/

namespace Hopf.Ambient.Deformation

theorem jet_slope_bound {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (L : X →L[ℝ] ℝ) {A B t s : ℝ} (ha : 0 < A) (hb : 0 < B) (ht : 0 < t) (ht' : t ≤ 1)
    (hs : 0 ≤ s) (w u v : X)
    (hu : ‖w - u‖ ≤ B * ‖w‖^2) (hv : ‖w - v‖ ≤ B * (s + ‖w‖^2))
    (h₀ : |L (w - u)| ≤ A * ‖w - u‖)
    (h₂ : |L (u - v)| ≤ A * t^2 * ‖u - v‖)
    (h₄ : |L v| ≤ A * t^4 * ‖v‖) :
    |L w| ≤ A * (4*B+1) * (‖w‖^2 + t^2*s + t^4*‖w‖) := by
  have small : t^2 ≤ 1 := pow_le_one₀ ht.le ht'
  have small' : t^4 ≤ t^2 := pow_le_pow_of_le_one ht.le ht' (by decide)
  have total : ‖u - v‖ ≤ B * (2*‖w‖^2 + s) := by
    have h := norm_sub_le_of_le hu hv
    rw [show w - u - (w - v) = v - u by abel, norm_sub_rev] at h
    linarith only [h]
  have size : ‖v‖ ≤ ‖w‖ + B * (s + ‖w‖^2) :=
    (norm_le_norm_add_norm_sub w v).trans (add_le_add le_rfl hv)
  have second : |L (u - v)| ≤ A * B * (2*‖w‖^2 + t^2*s) := by
    refine (h₂.trans (mul_le_mul_of_nonneg_left total (by positivity))).trans ?_
    have h := mul_le_mul_of_nonneg_right small (sq_nonneg ‖w‖)
    linarith only [mul_le_mul_of_nonneg_left h (mul_pos ha hb).le]
  have fourth : |L v| ≤ A * (t^4*‖w‖ + B * (t^2*s + ‖w‖^2)) := by
    refine (h₄.trans (mul_le_mul_of_nonneg_left size (by positivity))).trans ?_
    have h := mul_le_mul_of_nonneg_right small' hs
    have k := mul_le_mul_of_nonneg_right (small'.trans small) (sq_nonneg ‖w‖)
    linarith only [mul_le_mul_of_nonneg_left (add_le_add h k) (mul_pos ha hb).le]
  have sum : |L w| ≤ |L (w-u)| + |L (u-v)| + |L v| := by
    have e : L w = L (w-u) + L (u-v) + L v := by rw [← map_add, ← map_add]; congr 1; abel
    rw [e]
    exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  have first := h₀.trans (mul_le_mul_of_nonneg_left hu ha.le)
  have gain : 0 ≤ A*(2*B+1)*(t^2*s) + A*‖w‖^2 + 4*A*B*(t^4*‖w‖) := by positivity
  linarith only [sum,first,second,fourth,gain]

end Hopf.Ambient.Deformation
