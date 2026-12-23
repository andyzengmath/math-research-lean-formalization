import Hopf.HeightSpace
import Hopf.CriticalCurves
import Hopf.FrameGerm

/-!
# Second derivative of the sum of squared heights

Use the curve of differences based at the initial frame. All six
height coordinates are linear on this space, and the height along a
straight line scales by the square of its parameter.
-/

noncomputable section
open scoped ContDiff
namespace Hopf.Ambient.Deformation
open Cheeger

theorem heightSq_smooth (q : Columns) : ContDiffAt ℝ ∞ heightSq q := by
  unfold heightSq verticalSq zs zt dot
  fun_prop

theorem heightSq_scale (s : ℝ) (w : Columns) : heightSq (s • w) = s^2 * heightSq w := by
  rw [heightSq_eq, heightSq_eq, map_smul]
  change dot6 (scale6 s (heights w)) (scale6 s (heights w)) = _
  rw [dot6_scale_right, dot6_comm, dot6_scale_right, sq, mul_assoc]

private theorem line_second (a : ℝ) :
    deriv (deriv (fun s : ℝ ↦ s^2 * a)) 0 = 2 * a := by
  have d : deriv (fun s : ℝ ↦ s^2 * a) = fun s ↦ 2*s*a := by
    funext s
    simp
  rw [d]
  simp

private theorem height_min : IsLocalMin heightSq 0 := by
  have e : heightSq 0 = 0 := (heights_zero _).mp (map_zero heights)
  exact Filter.Eventually.of_forall fun q ↦ e.trans_le (heightSq_nonneg q)

private theorem height_hess (w : Columns) :
    fderiv ℝ (fderiv ℝ heightSq) 0 w w = 2 * heightSq w := by
  have l : ContDiffAt ℝ ∞ (fun s : ℝ ↦ s • w) 0 := by fun_prop
  have d : deriv (fun s : ℝ ↦ s • w) 0 = w := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const w).deriv
  have h := critical_curve_second (heightSq_smooth 0) height_min.fderiv_eq_zero l (by simp)
  simp only [d, heightSq_scale, line_second] at h
  exact h.symm

theorem height_second {x : ℝ → Frame ℝ} (hx : FrameCurve x)
    (hz : heightSq (columns (x 0)) = 0) :
    deriv (deriv (fun s ↦ heightSq (columns (x s)))) 0 = 2 * heightSq (frameSpeed x) := by
  have e : (fun s ↦ heightSq (columns (x s))) = fun s ↦ heightSq (frameDifference x s) := by
    funext s
    rw [heightSq_eq, heightSq_eq, frameDifference, map_sub, (heights_zero _).mpr hz, sub_zero]
  obtain ⟨a, b, d⟩ := difference_curve hx
  rw [e, critical_curve_second (heightSq_smooth 0) height_min.fderiv_eq_zero a b,
    d.deriv, height_hess]

end Hopf.Ambient.Deformation
