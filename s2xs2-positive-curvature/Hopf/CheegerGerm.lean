import Hopf.CheegerNumerator

/-!
# The actual Hessian on moving frames

A smooth extension by retraction computes the Hessian along any smooth curve
of independent tangent pairs. At a flat frame the first derivative vanishes,
so its acceleration does not enter.
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Cheeger.Parametric

open Deformation

variable {t : ℝ}

/-- A local extension off the constrained frame locus, via the chart retraction. -/
def germ (t : ℝ) (z : Frame ℝ) (w : Columns) : ℝ :=
  let c := displace (columns z) w
  2 * value t c.1 c.2.1 c.2.2

def hessian (t : ℝ) (z : Frame ℝ) : Columns →L[ℝ] Columns →L[ℝ] ℝ :=
  fderiv ℝ (fderiv ℝ (germ t z)) 0

attribute [local irreducible] sec displace heightSq F value

theorem germ_at_frame {z x : Frame ℝ} {w : Columns}
    (e : displace (columns z) w = columns x) (t : ℝ) : germ t z w = F t x := by
  rw [germ, e, F]
  rfl

theorem smooth_germ (ht : 0 ≤ t) (z : Frame ℝ) : ContDiffAt ℝ ∞ (germ t z) 0 := by
  have hd : ContDiffAt ℝ ∞ (displace (columns z)) 0 :=
    smooth_displace contDiffAt_const contDiffAt_id (center_usable z).1
  exact contDiffAt_const.mul
    (smooth_value contDiffAt_const hd.fst hd.snd.fst hd.snd.snd ht (center_usable z).2)

theorem germ_critical (ht : 0 < t) {z : Frame ℝ} (hz : OnTorus z) :
    fderiv ℝ (germ t z) 0 = 0 := by
  have h : ContinuousAt (fun w : Columns ↦ (columns z,w)) 0 :=
    continuousAt_const.prodMk continuousAt_id
  have hm : IsLocalMin (germ t z) 0 := by
    filter_upwards [h.eventually (usable_near z)] with w hw
    obtain ⟨x, ex⟩ := displace_frame (q := columns z) z.hp hw
    exact ((germ_at_frame (displace_zero z) t).trans ((curvature_zero_iff ht z).mpr hz)).trans_le
      ((curvature_nonneg ht x).trans_eq (germ_at_frame ex t).symm)
  exact hm.fderiv_eq_zero

theorem hessian_symmetric (ht : 0 ≤ t) (z : Frame ℝ) (u v : Columns) :
    hessian t z u v = hessian t z v u :=
  ((smooth_germ ht z).isSymmSndFDerivAt (by simp)).eq u v

theorem along_curve (ht : 0 < t) {x : ℝ → Frame ℝ} (hx : FrameCurve x) (hz : OnTorus (x 0)) :
    let f := fun s ↦ F t (x s)
    deriv f 0 = 0 ∧ deriv (deriv f) 0 = hessian t (x 0) (frameSpeed x) (frameSpeed x) := by
  have eq : (fun s ↦ F t (x s)) =ᶠ[𝓝 (0 : ℝ)] fun s ↦ germ t (x 0) (frameDifference x s) :=
    (frame_retraction hx).mono fun _ h ↦ (germ_at_frame h t).symm
  have m : IsLocalMin (fun s ↦ F t (x s)) 0 :=
    Eventually.of_forall fun s ↦ ((curvature_zero_iff ht _).mpr hz).trans_le
      (curvature_nonneg ht (x s))
  obtain ⟨hs, he, hd⟩ := difference_curve hx
  refine ⟨m.deriv_eq_zero, ?_⟩
  rw [eq.deriv.deriv_eq, critical_curve_second (smooth_germ ht.le _) (germ_critical ht hz) hs he,
    hd.deriv, hessian]

theorem hessian_flat_velocity (ht : 0 < t) {z : Frame ℝ} (hz : OnTorus z)
    {u : Columns} (hu : torusVelocity z u) : hessian t z u u = 0 := by
  obtain ⟨y, hy, rfl, rfl, hf⟩ := hu
  have eq : (fun s ↦ F t (y s)) = fun _ ↦ 0 :=
    funext fun s ↦ (curvature_zero_iff ht _).mpr (hf s)
  rw [← (along_curve ht hy hz).2, eq]
  simp

end Hopf.Ambient.Cheeger.Parametric
