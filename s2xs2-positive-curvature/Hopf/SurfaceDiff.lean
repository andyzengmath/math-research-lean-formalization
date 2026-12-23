import Hopf.Analysis

/-!
# Differentiation in fixed parameter directions

The same directional derivative is used for angular variables, motion
of the surface and the shear parameter. The point is the last argument.
-/

noncomputable section
open scoped ContDiff
namespace Hopf.Ambient.Surface

abbrev Param := ℝ × ℝ

def eU : Param := (1, 0)
def eV : Param := (0, 1)

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def d (a : X) (f : X → Y) (x : X) : Y := fderiv ℝ f x a

@[fun_prop]
theorem smooth_d {f : X → Y} {x : X} (hf : ContDiffAt ℝ ∞ f x) (a : X) :
    ContDiffAt ℝ ∞ (d a f) x :=
  (hf.fderiv_right (by simp)).clm_apply contDiffAt_const

theorem d_d {f : X → Y} {x : X} (hf : ContDiffAt ℝ ∞ f x) (a b : X) :
    d a (d b f) x = fderiv ℝ (fderiv ℝ f) x a b := by
  have h : ContDiffAt ℝ ∞ (fderiv ℝ f) x := hf.fderiv_right (by simp)
  have r := ((h.differentiableAt (by simp)).hasFDerivAt.clm_apply (hasFDerivAt_const b x))
  exact (DFunLike.congr_fun r.fderiv a).trans (by simp)

theorem d_comm {f : X → Y} {x : X} (hf : ContDiffAt ℝ ∞ f x) (a b : X) :
    d a (d b f) x = d b (d a f) x := by
  rw [d_d hf, d_d hf]
  exact hf.isSymmSndFDerivAt (by simp) a b

end Hopf.Ambient.Surface
