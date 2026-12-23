import Hopf.FirstDeformation
import Hopf.FrameDimension

/-!
# Curvature germs in all frame entries

The correction of an ambient displacement is the identity along
differences of actual frames. Its derivative fixes every frame velocity.
-/

noncomputable section
open Filter
open scoped Topology ContDiff
namespace Hopf.Ambient.Deformation
open Cheeger

def sectionGerm (t : ℝ) (z : Frame ℝ) (w : Columns) : ℝ :=
  let x := displace (columns z) w
  sectionValue t 0 x.1 x.2.1 x.2.2

def sectionHessian (t : ℝ) (z : Frame ℝ) : Columns →L[ℝ] Columns →L[ℝ] ℝ :=
  fderiv ℝ (fderiv ℝ (sectionGerm t z)) 0

attribute [local irreducible] displace sectionValue sec

theorem germ_value {z x : Frame ℝ} {w : Columns} (e : displace (columns z) w = columns x)
    (t : ℝ) : sectionGerm t z w = sec t 0 x := by
  rw [sectionGerm, e, sec]
  rfl

theorem germ_zero (t : ℝ) (z : Frame ℝ) : sectionGerm t z 0 = sec t 0 z :=
  germ_value (displace_zero z) t

theorem germ_smooth {t : ℝ} (ht : Admissible t 0) (z : Frame ℝ) :
    ContDiffAt ℝ ∞ (sectionGerm t z) 0 := by
  have hd : ContDiffAt ℝ ∞ (displace (columns z)) 0 :=
    smooth_displace contDiffAt_const contDiffAt_id (center_usable z).1
  have hp : unitSphereProduct (displace (columns z) 0).1 := by rw [displace_zero]; exact z.hp
  exact smooth_sectionValue contDiffAt_const contDiffAt_const hd.fst hd.snd.fst hd.snd.snd
    ht hp (center_usable z).2

theorem sectionHessian_symm {t : ℝ} (ht : Admissible t 0) (z : Frame ℝ) (u v : Columns) :
    sectionHessian t z u v = sectionHessian t z v u :=
  ((germ_smooth ht z).isSymmSndFDerivAt (by simp)).eq u v

def frameDifference (x : ℝ → Frame ℝ) (s : ℝ) : Columns :=
  columns (x s) - columns (x 0)

theorem difference_curve {x : ℝ → Frame ℝ} (hx : FrameCurve x) :
    ContDiffAt ℝ ∞ (frameDifference x) 0 ∧ frameDifference x 0 = 0 ∧
      HasDerivAt (frameDifference x) (frameSpeed x) 0 := by
  have h := (columns_smooth_iff x).mpr hx
  exact ⟨h.sub contDiffAt_const, sub_self _,
    (h.differentiableAt (by simp)).hasDerivAt.sub_const _⟩

theorem frame_retraction {x : ℝ → Frame ℝ} (hx : FrameCurve x) :
    ∀ᶠ s in 𝓝 (0 : ℝ), displace (columns (x 0)) (frameDifference x s) = columns (x s) := by
  have h := hx.1.continuousAt
  have hm := (isOpen_chartPatch (x 0).p).eventually_mem (center_patch (x 0).hp)
  filter_upwards [h.eventually hm] with s hpatch
  exact displace_sub _ _ hpatch

theorem displace_velocity {z : Frame ℝ} {w : Columns} (hw : w ∈ frameSpace z) :
    fderiv ℝ (displace (columns z)) 0 w = w := by
  obtain ⟨x, hx, rfl, rfl⟩ := mem_frameSpace.mp hw
  obtain ⟨_, e, d⟩ := difference_curve hx
  have hd : ContDiffAt ℝ ∞ (displace (columns (x 0))) 0 :=
    smooth_displace contDiffAt_const contDiffAt_id (center_usable _).1
  have hs := (hd.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 d e.symm
  have he : displace (columns (x 0)) ∘ frameDifference x =ᶠ[𝓝 0]
      (fun s ↦ columns (x s)) := frame_retraction hx
  exact (hs.congr_of_eventuallyEq he.symm).deriv.symm

end Hopf.Ambient.Deformation
