import Hopf.FrameDisplacement

/-!
# Differentials with respect to the displacement

The first derivative of the background vanishes at each flat frame. We
keep the time response as a smooth function, including at time zero.
-/

noncomputable section
open Filter
open scoped ContDiff Topology
namespace Hopf.Ambient.Deformation
open Cheeger

def backgroundHess (q w : Columns) : Columns →L[ℝ] Columns →L[ℝ] ℝ :=
  fderiv ℝ (fderiv ℝ (frameBackground q)) w

def responseDiff (t : ℝ) (q w : Columns) : Columns →L[ℝ] ℝ :=
  fderiv ℝ (frameResponse t q) w

attribute [local irreducible] frameBackground frameResponse sec fixedFactor

section
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {x : X} {q w : X → Columns} {t : X → ℝ}

private theorem smooth_background_diff (hq : ContDiffAt ℝ ∞ q x) (hw : ContDiffAt ℝ ∞ w x)
    (hp : unitSphereProduct (q x).1) (h : usable (q x) (w x)) :
    ContDiffAt ℝ ∞ (fun y ↦ fderiv ℝ (frameBackground (q y)) (w y)) x := by
  let f := fun y ↦ frameBackground (q y)
  have hf : ContDiffAt ℝ ∞ (Function.uncurry f) (x,w x) :=
    smooth_frameBackground hq.fst' contDiffAt_snd hp h
  exact hf.fderiv hw (by simp)

theorem smooth_backgroundHess (hq : ContDiffAt ℝ ∞ q x) (hw : ContDiffAt ℝ ∞ w x)
    (hp : unitSphereProduct (q x).1) (h : usable (q x) (w x)) :
    ContDiffAt ℝ ∞ (fun y ↦ backgroundHess (q y) (w y)) x := by
  let f := fun y ↦ fderiv ℝ (frameBackground (q y))
  have hf : ContDiffAt ℝ ∞ (Function.uncurry f) (x,w x) :=
    smooth_background_diff hq.fst' contDiffAt_snd hp h
  exact hf.fderiv hw (by simp)

theorem smooth_responseDiff (ht : ContDiffAt ℝ ∞ t x) (hq : ContDiffAt ℝ ∞ q x)
    (hw : ContDiffAt ℝ ∞ w x) (ha : Admissible (t x) 0)
    (hp : unitSphereProduct (q x).1) (h : usable (q x) (w x)) :
    ContDiffAt ℝ ∞ (fun y ↦ responseDiff (t y) (q y) (w y)) x := by
  let f := fun y ↦ frameResponse (t y) (q y)
  have hf : ContDiffAt ℝ ∞ (Function.uncurry f) (x,w x) :=
    smooth_frameResponse ht.fst' hq.fst' contDiffAt_snd ha hp h
  exact hf.fderiv hw (by simp)

end

theorem background_minimum {x : Frame ℝ} (h : OnTorus x) :
    frameBackground (columns x) 0 = 0 ∧ fderiv ℝ (frameBackground (columns x)) 0 = 0 := by
  have he := frameBackground_at (displace_zero x)
  rw [(background_zero_iff_torus x).mpr h, mul_zero] at he
  have hm : IsLocalMin (frameBackground (columns x)) 0 := by
    have c : ContinuousAt (fun w : Columns ↦ (columns x,w)) 0 :=
      continuousAt_const.prodMk continuousAt_id
    filter_upwards [c.eventually (usable_near x)] with w hw
    obtain ⟨y, hy⟩ := displace_frame (q := columns x) x.hp hw
    rw [he, frameBackground_at hy]
    exact mul_nonneg (by norm_num) (background_nonneg y)
  exact ⟨he, hm.fderiv_eq_zero⟩

theorem center_response {x : Frame ℝ} {m : Vec} (hm : dot m m = 1) (hp : aligned m x.p)
    (hu : aligned m x.u) (hv : aligned m x.v) {t : ℝ} (ha : Admissible t 0) :
    t^2 * frameResponse t (columns x) 0 = t^4 * fixedFactor t (x.p,m) := by
  have h := displace_time (displace_zero x) ha
  rw [torus_factor t hm hp hu hv,
    (background_minimum (x := x) ⟨m,hm,hp,hu,hv⟩).1, zero_add] at h
  exact h.symm

end Hopf.Ambient.Deformation
