import Hopf.CheegerMetric
import Hopf.FrameVelocity

/-!
# Transport of frames between Cheeger parameters

Transport keeps the base and the two primal vectors fixed. Its smooth extension
to ambient columns carries equal first jets to equal first jets.
-/

noncomputable section
open scoped ContDiff

namespace Hopf.Ambient.Cheeger.Parametric

def transport {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (x : Frame ℝ) : Frame ℝ where
  p := x.p
  u := downMap s x.p (primal t x.p x.u)
  v := downMap s x.p (primal t x.p x.v)
  hp := x.hp
  hu := down_tangent s (primal_tangent ht x.hu)
  hv := down_tangent s (primal_tangent ht x.hv)
  independent := by
    intro a b hab
    apply x.independent a b
    change a • downMap s x.p (primal t x.p x.u) + b • downMap s x.p (primal t x.p x.v) = 0 at hab
    change a • x.u + b • x.v = 0
    have h := congrArg ((downMap t x.p).comp (primal s x.p)) hab
    simpa only [ContinuousLinearMap.comp_apply, map_add, map_smul, map_zero,
      primal_down hs, down_primal ht] using h

theorem transport_inv {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (x : Frame ℝ) :
    transport hs ht (transport ht hs x) = x := by
  apply Frame.ext <;> simp only [transport, primal_down hs, down_primal ht]

private def changeColumns (t s : ℝ) (z : Columns) : Columns :=
  (z.1, downMap s z.1 (primal t z.1 z.2.1), downMap s z.1 (primal t z.1 z.2.2))

private theorem changeColumns_smooth {t : ℝ} (ht : 0 ≤ t) (s : ℝ) (z : Columns) :
    ContDiffAt ℝ ∞ (changeColumns t s) z := by
  have hp : ContDiffAt ℝ ∞ Prod.fst z := contDiffAt_fst
  have huv : ContDiffAt ℝ ∞ Prod.snd z := contDiffAt_snd
  have hdown := smooth_downMap (t := fun _ ↦ s) contDiffAt_const hp
  have hprimal := smooth_primal (t := fun _ ↦ t) contDiffAt_const hp ht
  exact hp.prodMk ((hdown.clm_apply (hprimal.clm_apply huv.fst)).prodMk
    (hdown.clm_apply (hprimal.clm_apply huv.snd)))

theorem transport_curve {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) {x : ℝ → Frame ℝ}
    (hx : FrameCurve x) : FrameCurve (fun r ↦ transport ht hs (x r)) :=
  (columns_smooth_iff _).mp ((changeColumns_smooth ht s _).comp 0 ((columns_smooth_iff x).mpr hx))

theorem transport_speed {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) {x y : ℝ → Frame ℝ}
    (hx : FrameCurve x) (hy : FrameCurve y) (e : x 0 = y 0) (d : frameSpeed x = frameSpeed y) :
    frameSpeed (fun r ↦ transport ht hs (x r)) = frameSpeed (fun r ↦ transport ht hs (y r)) := by
  have speed (z : ℝ → Frame ℝ) (hz : FrameCurve z) :
      frameSpeed (fun r ↦ transport ht hs (z r)) =
        fderiv ℝ (changeColumns t s) (columns (z 0)) (frameSpeed z) := by
    have h := ((changeColumns_smooth ht s (columns (z 0))).differentiableAt (by simp)).hasFDerivAt
    have k := (((columns_smooth_iff z).mpr hz).differentiableAt (by simp)).hasDerivAt
    exact (h.comp_hasDerivAt 0 k).deriv
  rw [speed x hx, speed y hy, e, d]

theorem primal_half {p : E} (hp : unitSphereProduct p) (u : E) :
    primal (1/2) p u = (lift p u).1 := by
  exact (downMap_invertible (t := 1/2) (by norm_num) p).inverse_apply_eq.mpr (down_lift hp u).symm

theorem lift_transport {t : ℝ} (ht : 0 ≤ t) {p : E} (hp : unitSphereProduct p) (u : E) :
    lift p (downMap (1/2) p (primal t p u)) =
      (primal t p u, (1/2 : ℝ) • orbitAdj p (primal t p u)) := by
  obtain ⟨w, rfl⟩ := (downMap_invertible ht p).surjective u
  rw [primal_down ht]
  let v := downMap (1/2) p w
  have h : (lift p v).1 = w :=
    (primal_half hp v).symm.trans (primal_down (by norm_num) p _)
  apply Prod.ext h
  change (lift p v).2 = (1/2 : ℝ) • orbitAdj p w
  rw [← h, lift_moment hp v, smul_smul, show (1/2 : ℝ) * 2 = 1 by norm_num, one_smul]

end Hopf.Ambient.Cheeger.Parametric
