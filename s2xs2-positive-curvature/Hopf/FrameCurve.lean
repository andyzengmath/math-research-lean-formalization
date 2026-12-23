import Hopf.BackgroundCurvature

/-!
# Smooth variation of horizontal areas

The base point and both vector columns may vary. Tangency, independence
and the unit equations are enforced by the frame type at every parameter.
-/

noncomputable section
open scoped ContDiff

namespace Hopf.Ambient.Cheeger

attribute [local irreducible] chartMetric gForm field position

def FrameCurve (x : ℝ → Frame ℝ) : Prop :=
  ContDiffAt ℝ ∞ (fun s ↦ (x s).p) 0 ∧ ContDiffAt ℝ ∞ (fun s ↦ (x s).u) 0 ∧
    ContDiffAt ℝ ∞ (fun s ↦ (x s).v) 0

theorem lift_smooth {p u : ℝ → E} (hp : ContDiffAt ℝ ∞ p 0) (hu : ContDiffAt ℝ ∞ u 0)
    (hd : denominator (p 0) ≠ 0) :
    ContDiffAt ℝ ∞ (fun s ↦ lift (p s) (u s)) 0 := by
  have h := smooth_solve3 hp
    (smooth_add3 (smooth_cross hp.fst hu.fst) (smooth_cross hp.snd hu.snd)) hd
  exact (hu.sub (smooth_orbit hp h)).prodMk h

theorem areas_smooth {x : ℝ → Frame ℝ} (hx : FrameCurve x) :
    ContDiffAt ℝ ∞ (fun s ↦ areaX (x s)) 0 ∧ ContDiffAt ℝ ∞ (fun s ↦ areaY (x s)) 0 ∧
      ContDiffAt ℝ ∞ (fun s ↦ areaRot (x s)) 0 := by
  have hd := (denominator_pos _ (x 0).hp).ne'
  have hu := lift_smooth hx.1 hx.2.1 hd
  have hv := lift_smooth hx.1 hx.2.2 hd
  exact ⟨smooth_cross hu.fst.fst hv.fst.fst, smooth_cross hu.fst.snd hv.fst.snd,
    smooth_cross hu.snd hv.snd⟩

private theorem weight_eq (x : Frame ℝ) :
    weight x =
      3/2 / (g 0 0 x.p x.u x.u * g 0 0 x.p x.v x.v - (g 0 0 x.p x.u x.v)^2) := by
  rw [weight, areaSq, chartMetric_at_center 0 0 x.hu x.hu, chartMetric_at_center 0 0 x.hv x.hv,
    chartMetric_at_center 0 0 x.hu x.hv]

theorem weight_smooth {x : ℝ → Frame ℝ} (hx : FrameCurve x) :
    ContDiffAt ℝ ∞ (fun s ↦ weight (x s)) 0 := by
  have hd := (denominator_pos _ (x 0).hp).ne'
  have h (u v : ℝ → E) (hu : ContDiffAt ℝ ∞ u 0) (hv : ContDiffAt ℝ ∞ v 0) :
      ContDiffAt ℝ ∞ (fun s ↦ g 0 0 (x s).p (u s) (v s)) 0 :=
    smooth_g contDiffAt_const contDiffAt_const hx.1 hu hv hd
  have hdet := frame_area_pos admissible_zero (x 0)
  rw [areaSq, chartMetric_at_center 0 0 (x 0).hu (x 0).hu,
    chartMetric_at_center 0 0 (x 0).hv (x 0).hv,
    chartMetric_at_center 0 0 (x 0).hu (x 0).hv] at hdet
  simp only [weight_eq]
  exact contDiffAt_const.div
    (((h _ _ hx.2.1 hx.2.1).mul (h _ _ hx.2.2 hx.2.2)).sub ((h _ _ hx.2.1 hx.2.2).pow 2))
    hdet.ne'

end Hopf.Ambient.Cheeger
