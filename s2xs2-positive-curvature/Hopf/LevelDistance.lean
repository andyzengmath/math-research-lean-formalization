import Hopf.Analysis

/-!
# Distance to a regular zero level

A smooth map with surjective derivative at a zero controls the distance to a
nearby exact zero by a constant times the norm of its value.
-/

namespace Hopf.Ambient.Deformation

open Filter Metric
open scoped Topology ContDiff

/-- Near a regular zero of a smooth map, the residual bounds the distance to an exact zero. -/
theorem level_distance {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y] {f : X → Y} {a : X}
    (hs : ContDiffAt ℝ ∞ f a) (hz : f a = 0)
    (hr : Function.Surjective (fderiv ℝ f a)) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ x in 𝓝 a, ∃ y : X, f y = 0 ∧ ‖x - y‖ ≤ K * ‖f x‖ := by
  let D := fderiv ℝ f a
  obtain ⟨l, hl⟩ := D.toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hr)
  let L : Y →L[ℝ] X := l.toContinuousLinearMap
  have inv (v : Y) : D (L v) = v := LinearMap.congr_fun hl v
  let B : ℝ := max 1 ‖L‖
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have size (v : Y) : ‖L v‖ ≤ B * ‖v‖ :=
    (L.le_opNorm v).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  let K := 4 * B
  have hK : 0 < K := mul_pos (by norm_num) hB
  have hC : 0 < 1 / (2 * B) := by positivity
  have hd : ContinuousAt (fun w ↦ ‖fderiv ℝ f w - D‖) a :=
    ((hs.continuousAt_fderiv (by simp)).sub continuousAt_const).norm
  have small : ‖fderiv ℝ f a - D‖ < 1 / (2 * B) := by simpa [D] using hC
  have smooth := (hs.of_le (m := 1) (by simp)).eventually (by simp)
  have good := smooth.and (hd.eventually_lt continuousAt_const small)
  obtain ⟨r, hrpos, ballGood⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp good
  have deriv (w) (hw : w ∈ closedBall a r) : DifferentiableAt ℝ f w :=
    (ballGood hw).1.differentiableAt_one
  have err (w) (hw : w ∈ closedBall a r) : ‖fderiv ℝ f w - D‖ ≤ 1 / (2 * B) :=
    (ballGood hw).2.le
  have cont : ContinuousOn f (closedBall a r) :=
    fun w hw ↦ (deriv w hw).continuousAt.continuousWithinAt
  have close : ContinuousAt (fun x ↦ dist x a + (K + B) * ‖f x‖) a :=
    (continuousAt_id.dist continuousAt_const).add (continuousAt_const.mul hs.continuousAt.norm)
  have center : dist a a + (K + B) * ‖f a‖ < r := by simpa [hz] using hrpos
  refine ⟨K, hK, ?_⟩
  filter_upwards [Metric.closedBall_mem_nhds a hrpos,
    close.eventually_lt continuousAt_const center] with x hx hclose
  let penalty (w : X) := dist x w + K * ‖f w‖
  have cp : ContinuousOn penalty (closedBall a r) :=
    (continuous_const.dist continuous_id).continuousOn.add (continuousOn_const.mul cont.norm)
  obtain ⟨y, hy, minY⟩ := (isCompact_closedBall a r).exists_isMinOn ⟨x, hx⟩ cp
  have compare : dist x y + K * ‖f y‖ ≤ K * ‖f x‖ := by
    simpa [penalty] using isMinOn_iff.mp minY x hx
  have xy : dist x y ≤ K * ‖f x‖ := by linarith [mul_nonneg hK.le (norm_nonneg (f y))]
  have fy : ‖f y‖ ≤ ‖f x‖ :=
    (mul_le_mul_iff_right₀ hK).mp (by linarith [dist_nonneg (x := x) (y := y)])
  let z := y - L (f y)
  have zy : z - y = -L (f y) := by simp [z, sub_eq_add_neg, add_comm, add_left_comm]
  have step : dist z y ≤ B * ‖f y‖ := by simpa [dist_eq_norm, zy] using size (f y)
  have zball : z ∈ closedBall a r := by
    apply mem_closedBall.mpr
    have dya := dist_triangle y x a
    rw [dist_comm y x] at dya
    have bz := mul_le_mul_of_nonneg_left fy hB.le
    linarith only [dist_triangle z y a, dya, step, xy, bz, hclose]
  have est := (convex_closedBall a r).norm_image_sub_le_of_norm_fderiv_le' deriv err hy zball
  have half : ‖f z‖ ≤ ‖f y‖ / 2 := by
    rw [zy, map_neg, inv, sub_neg_eq_add, sub_add_cancel, norm_neg] at est
    calc
      ‖f z‖ ≤ (1 / (2 * B)) * ‖L (f y)‖ := est
      _ ≤ (1 / (2 * B)) * (B * ‖f y‖) := mul_le_mul_of_nonneg_left (size _) hC.le
      _ = ‖f y‖ / 2 := by field_simp
  have xz : dist x z ≤ dist x y + B * ‖f y‖ := by
    rw [dist_comm z y] at step
    exact (dist_triangle x y z).trans (add_le_add le_rfl step)
  have mz : dist x y + K * ‖f y‖ ≤ dist x z + K * ‖f z‖ := isMinOn_iff.mp minY z zball
  have cost := mul_le_mul_of_nonneg_left half hK.le
  have van : ‖f y‖ = 0 := by
    by_contra hn
    have hpos := mul_pos hB (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hn))
    dsimp [K] at mz cost
    nlinarith only [mz, cost, xz, hpos]
  exact ⟨y, norm_eq_zero.mp van, by simpa only [dist_eq_norm] using xy⟩

end Hopf.Ambient.Deformation
