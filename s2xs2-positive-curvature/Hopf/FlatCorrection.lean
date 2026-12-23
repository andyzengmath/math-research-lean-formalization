import Hopf.VerticalError
import Hopf.AngularWindow
import Hopf.LevelBound

/-!
# A single flat center for the two error estimates

At a normalized flat limit choose the distance constant first. The radius
needed for the displacement estimate may then be made arbitrarily small.
The same displaced frame and the same anchor control all six heights.
-/

noncomputable section
open Filter Metric
open scoped Topology
namespace Hopf.Ambient.Deformation
open Cheeger

attribute [local irreducible] sec sectionValue heightSq tiltSq

private theorem near_center {z : Frame ℝ} (hz : OnTorus z) (K : ℝ) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ p in 𝓝 (columns z), ∀ x : Frame ℝ, columns x = p → ∀ y : Columns,
      ‖p - y‖^2 ≤ K * (18 * sec 0 0 x) → ‖p - y‖ < r ∧ dist y (columns z) < r := by
  let f := fun p : Columns ↦ K * (18 * sectionValue 0 0 p.1 p.2.1 p.2.2)
  have h : ContinuousAt f (columns z) :=
    continuousAt_const.mul (continuousAt_const.mul (smooth_sectionValue
      contDiffAt_const contDiffAt_const contDiffAt_fst contDiffAt_snd.fst contDiffAt_snd.snd
        admissible_zero z.hp z.independent).continuousAt)
  have e : f (columns z) = 0 := by
    have hzero := (background_zero_iff_torus z).mpr hz
    rw [sec] at hzero
    change K * (18 * sectionValue 0 0 z.p z.u z.v) = 0
    rw [hzero, mul_zero, mul_zero]
  have lt : f (columns z) < (r/2)^2 := by rw [e]; positivity
  filter_upwards [h.eventually_lt continuousAt_const lt,
    Metric.ball_mem_nhds (columns z) (half_pos hr)] with p hp hd
  intro x hx y hy
  have eq : f p = K * (18 * sec 0 0 x) := by rw [← hx, sec]; rfl
  rw [eq] at hp
  have hnear := (sq_lt_sq₀ (norm_nonneg _) (half_pos hr).le).mp (hy.trans_lt hp)
  have hclose := dist_triangle y p (columns z)
  rw [dist_comm y p, dist_eq_norm p y] at hclose
  exact ⟨hnear.trans (half_lt_self hr), by linarith only [hnear, hclose, mem_ball.mp hd]⟩

theorem flat_correction {z : Frame ℝ} (hn : columns z ∈ normalFrames) (hz : OnTorus z) :
    ∃ K : ℝ, 0 < K ∧ ∀ d : ℝ, 0 < d → ∀ᶠ p in 𝓝 (columns z),
      p ∈ normalFrames → ∀ x : Frame ℝ, columns x = p →
        ∃ v ∈ anchors, ∃ a ∈ angularWindow,
          ‖p - angularData v a‖ < d ∧
          ‖p - angularData v a‖^2 ≤ K * (18 * sec 0 0 x) ∧
          heightSq p ≤ 24 * (‖p - angularData v a‖^2 + tiltSq v) := by
  obtain ⟨K, hK, near⟩ := flat_distance hz
  obtain ⟨r, hr, ball⟩ :=
    Metric.eventually_nhds_iff.mp ((angularData_near hn).and (heightSq_near hn))
  refine ⟨K,hK, fun d hd ↦ ?_⟩
  filter_upwards [near, near_center hz K (lt_min hd hr)] with p hp h
  intro hn' x hx
  obtain ⟨y, hy, hy'⟩ := hp hn' x hx
  obtain ⟨small, close⟩ := h x hx _ hy'
  obtain ⟨represent, heights⟩ := ball (close.trans_le (min_le_right _ _))
  obtain ⟨v, hv, a, ha, e⟩ := represent y rfl hy
  refine ⟨v,hv,a,ha,?_⟩
  rw [e]
  refine ⟨small.trans_le (min_le_left _ _), hy', ?_⟩
  rw [← e] at heights
  obtain ⟨u, k, hu, hw⟩ := angularData_frame hv ha
  rw [← e, k]
  rw [k] at heights
  have id : v.1 = u.p := congrArg Prod.fst k
  have hv' : (u.p,v.2) ∈ anchors := by rwa [← id, Prod.mk.eta]
  have g := heights v.2 hv' hu hw p
  change heightSq p ≤ 24 * (‖p - columns u‖^2 + tiltSq (u.p,v.2)) at g
  rwa [← id, Prod.mk.eta] at g

end Hopf.Ambient.Deformation
