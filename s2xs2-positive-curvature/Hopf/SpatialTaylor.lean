import Hopf.Analysis

/-! # Local spatial Taylor estimates for smooth maps of real normed spaces -/

namespace Hopf.Ambient.Deformation

open Filter Metric
open scoped Topology ContDiff

/-- On one neighborhood of the diagonal point, the increment and the first-order Taylor
remainder have uniform linear and quadratic bounds. -/
theorem spatial_taylor {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : X → Y} {a : X}
    (hs : ContDiffAt ℝ ∞ f a) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ p : X × X in 𝓝 (a,a),
      ‖f p.2 - f p.1‖ ≤ C * ‖p.2 - p.1‖ ∧
      ‖f p.2 - f p.1 - fderiv ℝ f p.1 (p.2 - p.1)‖ ≤ C * ‖p.2 - p.1‖^2 := by
  let D := fderiv ℝ f
  let B (x : X) := max ‖D x‖ ‖fderiv ℝ D x‖
  let C := B a + 1
  have hD : ContDiffAt ℝ ∞ D a := hs.fderiv_right (by simp)
  have hB : ContinuousAt B a :=
    hD.continuousAt.norm.max (hD.continuousAt_fderiv (by simp)).norm
  have hC : 0 < C := lt_add_of_le_of_pos ((norm_nonneg _).trans (le_max_left _ _)) zero_lt_one
  have near : ∀ᶠ x in 𝓝 a, ContDiffAt ℝ 1 f x ∧ ContDiffAt ℝ 1 D x ∧ B x < C :=
    ((hs.of_le (m := 1) (by simp)).eventually (by simp)).and
      (((hD.of_le (m := 1) (by simp)).eventually (by simp)).and
        (hB.eventually_lt continuousAt_const (lt_add_of_pos_right _ zero_lt_one)))
  obtain ⟨r, hr, good⟩ := nhds_basis_closedBall.eventually_iff.mp near
  have df (x) (hx : x ∈ closedBall a r) := (good hx).1.differentiableAt_one
  have dD (x) (hx : x ∈ closedBall a r) := (good hx).2.1.differentiableAt_one
  have bound (x) (hx : x ∈ closedBall a r) : ‖D x‖ ≤ C :=
    (le_max_left _ _).trans (good hx).2.2.le
  have boundD (x) (hx : x ∈ closedBall a r) : ‖fderiv ℝ D x‖ ≤ C :=
    (le_max_right _ _).trans (good hx).2.2.le
  have nb : ∀ᶠ x in 𝓝 a, x ∈ closedBall a r := closedBall_mem_nhds a hr
  have fst : ContinuousAt (fun p : X × X ↦ p.1) (a,a) := continuous_fst.continuousAt
  have snd : ContinuousAt (fun p : X × X ↦ p.2) (a,a) := continuous_snd.continuousAt
  refine ⟨C, hC, ?_⟩
  filter_upwards [fst.eventually nb, snd.eventually nb] with p hx hy
  have seg := (convex_closedBall a r).segment_subset hx hy
  refine ⟨(convex_closedBall a r).norm_image_sub_le_of_norm_fderiv_le df bound hx hy, ?_⟩
  have diffBound (z) (hz : z ∈ segment ℝ p.1 p.2) : ‖D z - D p.1‖ ≤ C * ‖p.2 - p.1‖ := by
    have step := mem_closedBall.mp (segment_subset_closedBall_left p.1 p.2 hz)
    rw [dist_comm p.1 p.2, dist_eq_norm, dist_eq_norm] at step
    exact ((convex_closedBall a r).norm_image_sub_le_of_norm_fderiv_le dD boundD hx (seg hz)).trans
      (mul_le_mul_of_nonneg_left step hC.le)
  have est := (convex_segment p.1 p.2).norm_image_sub_le_of_norm_fderiv_le'
    (fun z hz ↦ df z (seg hz)) diffBound (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
  simpa only [sq, mul_assoc] using est

end Hopf.Ambient.Deformation
