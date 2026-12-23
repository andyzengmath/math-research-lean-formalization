import Hopf.FrameGerm
import Hopf.FrameDifferentials
import Hopf.TubeChange
import Hopf.CriticalCurves

/-! # The background Hessian and time response along smooth frame curves -/

open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Reduction

open Cheeger Deformation

attribute [local irreducible] sec frameBackground frameResponse frameDifference frameSpeed

private theorem background_smooth (x : Frame ℝ) :
    ContDiffAt ℝ ∞ (frameBackground (columns x)) 0 :=
  smooth_frameBackground contDiffAt_const contDiffAt_id x.hp (center_usable x)

private theorem response_smooth (x : Frame ℝ) :
    ContDiffAt ℝ ∞ (frameResponse 0 (columns x)) 0 :=
  smooth_frameResponse contDiffAt_const contDiffAt_const contDiffAt_id admissible_zero
    x.hp (center_usable x)

private theorem second_displaced {q w : Columns} {x : Frame ℝ}
    (he : displace q w = columns x) :
    iteratedDeriv 2 (fun t ↦ 18 * sec t 0 x) 0 = 2 * frameResponse 0 q w := by
  simp only [(second_time x).2, frameResponse, he, columns]

theorem hessian_curve {x : ℝ → Frame ℝ} (hx : FrameCurve x) (hz : OnTorus (x 0)) :
    backgroundHess (columns (x 0)) 0 (frameSpeed x) (frameSpeed x) =
      iteratedDeriv 2 (fun s ↦ 18 * sec 0 0 (x s)) 0 := by
  obtain ⟨hc, hbase, dc⟩ := difference_curve hx
  have he : (fun s ↦ frameBackground (columns (x 0)) (frameDifference x s)) =ᶠ[𝓝 0]
      (fun s ↦ 18 * sec 0 0 (x s)) :=
    (frame_retraction hx).mono fun _ hs ↦ frameBackground_at hs
  rw [← he.iteratedDeriv_eq 2, show 2 = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one]
  simpa only [backgroundHess, dc.deriv] using
    (critical_curve_second (background_smooth _) (background_minimum hz).2 hc hbase).symm

theorem response_curve {x : ℝ → Frame ℝ} (hx : FrameCurve x) :
    2 * responseDiff 0 (columns (x 0)) 0 (frameSpeed x) =
      deriv (fun s ↦ iteratedDeriv 2 (fun t ↦ 18 * sec t 0 (x s)) 0) 0 := by
  obtain ⟨_, hbase, dc⟩ := difference_curve hx
  have dr := ((response_smooth (x 0)).differentiableAt (by simp)).hasFDerivAt
  have he : (fun s ↦ iteratedDeriv 2 (fun t ↦ 18 * sec t 0 (x s)) 0) =ᶠ[𝓝 0]
      (fun s ↦ 2 * frameResponse 0 (columns (x 0)) (frameDifference x s)) :=
    (frame_retraction hx).mono fun _ hs ↦ second_displaced hs
  rw [he.deriv_eq]
  exact ((dr.comp_hasDerivAt_of_eq 0 dc hbase.symm).const_mul 2).deriv.symm

theorem hessian_pos {x : Frame ℝ} (hx : OnTorus x) {w : Columns} (hw : w ∈ frameSpace x)
    (ht : w ∉ torusSpace x) : 0 < backgroundHess (columns x) 0 w w := by
  obtain ⟨y, hy, rfl, rfl⟩ := mem_frameSpace.mp hw
  have hp := (second_pos_iff_transverse hy hx).mpr (fun h ↦ ht ((mem_torusSpace hx _).mpr h))
  rw [hessian_curve hy hx, iteratedDeriv_const_mul_field (18 : ℝ) (fun s ↦ sec 0 0 (y s)),
    show 2 = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one]
  exact mul_pos (by norm_num) hp

private theorem background_nonneg_near (x : Frame ℝ) :
    ∀ᶠ w in 𝓝 (0 : Columns), 0 ≤ frameBackground (columns x) w := by
  have hc : ContinuousAt (fun w : Columns ↦ (columns x, w)) 0 :=
    continuousAt_const.prodMk continuousAt_id
  filter_upwards [hc.eventually (usable_near x)] with w hw
  obtain ⟨y, he⟩ := displace_frame (q := columns x) x.hp hw
  rw [frameBackground_at he]
  exact mul_nonneg (by norm_num) (background_nonneg y)

theorem vanish_tangent {x : Frame ℝ} (hx : OnTorus x) {w : Columns} (hw : w ∈ torusSpace x) :
    backgroundHess (columns x) 0 w = 0 ∧ responseDiff 0 (columns x) 0 w = 0 := by
  refine Tube.tangent_annihilation_of_curves (K := torusSpace x)
    ((background_smooth x).of_le (by simp)) ((response_smooth x).differentiableAt (by simp))
    ?_ w hw
  intro k hk
  obtain ⟨y, hy, rfl, rfl, htor⟩ := (mem_torusSpace hx k).mp hk
  obtain ⟨hc, hbase, dc⟩ := difference_curve hy
  refine ⟨frameDifference y, hbase, dc, ?_⟩
  have hnn := (background_nonneg_near (y 0)).eventually_nhds
  rw [← hbase] at hnn
  filter_upwards [frame_retraction hy, hc.continuousAt.eventually hnn] with s he hn
  obtain ⟨m, hm, hp, hu, hv⟩ := htor s
  have ht := torus_time_derivatives hm hp hu hv
  constructor
  · have hz := (frameBackground_at he).trans ht.1
    change ∀ᶠ u in 𝓝 _, frameBackground _ _ ≤ frameBackground _ u
    rwa [hz]
  · have hz := (second_displaced he).symm.trans ht.2.2.1
    exact (mul_eq_zero.mp hz).resolve_left (by norm_num)

end Hopf.Ambient.Reduction
