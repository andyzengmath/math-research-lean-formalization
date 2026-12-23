import Hopf.ProfileTheorem
import Hopf.SurfaceLaw

/-!
# The two shear coefficients in the actual transverse disk
-/

noncomputable section
open Filter Set
open scoped ContDiff Topology

namespace Hopf.Ambient.Article

open Cheeger Cheeger.Parametric Deformation

open Reduction Slope

attribute [local irreducible] linearValue quadraticValue

/-- The angular generators are independent at every mark, including both
collinear loci. They need not be normalized in the ambient product norm. -/
theorem shear_coefficients (x : Frame ℝ) :
    ContDiffAt ℝ ∞ (Function.uncurry linearValue) (0,columns x) ∧
    ContDiffAt ℝ ∞ (Function.uncurry quadraticValue) (0,columns x) := by
  let G := fun y : (ℝ × ℝ) × FrameData ↦ sheared y.1.1 y.1.2 y.2
  have hi : Independent (shear x.p 0 x.u) (shear x.p 0 x.v) := by
    rw [shear_zero_param,shear_zero_param]
    exact x.independent
  have h : ContDiffAt ℝ ∞ G ((0,0),columns x) :=
    contDiffAt_const.mul
      (smooth_sectionValue contDiffAt_fst.fst contDiffAt_fst.snd contDiffAt_snd.fst
        (smooth_shear contDiffAt_snd.fst contDiffAt_fst.snd contDiffAt_snd.snd.fst)
        (smooth_shear contDiffAt_snd.fst contDiffAt_fst.snd contDiffAt_snd.snd.snd)
        admissible_zero x.hp hi)
  have sub {f : (ℝ × ℝ) × FrameData → ℝ} (hf : ContDiffAt ℝ ∞ f ((0,0),columns x)) :
      ContDiffAt ℝ ∞ (fun w : ℝ × FrameData ↦ f ((w.1,0),w.2)) (0,columns x) :=
    hf.comp (0,columns x) (f := fun w : ℝ × FrameData ↦ ((w.1,0),w.2)) (by fun_prop)
  have h₁ := smooth_rDeriv h
  unfold Function.uncurry linearValue quadraticValue
  exact ⟨sub h₁,(sub (smooth_rDeriv h₁)).div_const 2⟩

def diskColumns (p : Anchor × Four) : Columns := shifted p.1 (directions p.1 p.2)

def linearDisk (t : ℝ) (p : Anchor × Four) : ℝ := linearValue t (diskColumns p)

def quadraticDisk (t : ℝ) (p : Anchor × Four) : ℝ := quadraticValue t (diskColumns p)

variable {z : Anchor}

theorem diskColumns_zero (hz : z ∈ anchors) :
    diskColumns (z,0) = columns (Reduction.center z hz) := by
  rw [diskColumns,map_zero,shifted_zero hz,center_columns]

theorem diskColumns_smooth (hz : z ∈ anchors) : ContDiffAt ℝ ∞ diskColumns (z,0) :=
  directions_normal.shift_smooth contDiffAt_fst contDiffAt_snd hz
    (by simpa only [map_zero] using origin_usable hz)

theorem disk_smooth (hz : z ∈ anchors) :
    ContDiffAt ℝ ∞ (Function.uncurry linearDisk) (0,z,0) ∧
    ContDiffAt ℝ ∞ (Function.uncurry quadraticDisk) (0,z,0) := by
  have h : ContDiffAt ℝ ∞ (fun p : ℝ × Anchor × Four ↦ (p.1,diskColumns p.2)) (0,z,0) :=
    contDiffAt_fst.prodMk
      ((diskColumns_smooth hz).comp (0,z,0) (f := Prod.snd) contDiffAt_snd)
  obtain ⟨h₁,h₂⟩ := shear_coefficients (Reduction.center z hz)
  rw [← diskColumns_zero hz] at h₁ h₂
  let g := fun p : ℝ × Anchor × Four ↦ (p.1,diskColumns p.2)
  exact ⟨h₁.comp (0,z,0) (f := g) h,h₂.comp (0,z,0) (f := g) h⟩

end Hopf.Ambient.Article
