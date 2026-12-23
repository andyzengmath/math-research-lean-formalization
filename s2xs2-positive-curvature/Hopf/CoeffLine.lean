import Hopf.CoeffBasis
import Hopf.CoeffAngles

/-!
# Angular derivatives with ambient vector slots
-/

noncomputable section
open Filter Set
open scoped ContDiff Topology

namespace Hopf.Ambient.Reduction.Auxiliary

open Cheeger Deformation Slope
open Cheeger.Parametric

open Surface

variable {z : Anchor}

def angleLine (z : Anchor) (i : Param) (t : ℝ) : Anchor := anglePoint z (t • i)

@[simp] theorem angleLine_zero (z : Anchor) (i : Param) : angleLine z i 0 = z := by
  simp [angleLine]

theorem angleLine_mem (hz : z ∈ anchors) (i : Param) (t : ℝ) :
    angleLine z i t ∈ anchors := anglePoint_mem hz _

theorem line_rates (hz : z ∈ anchors) (i : Param) :
    HasDerivAt (fun t ↦ cAxis (angleLine z i t)) (2*sAxis z*i.2) 0 ∧
    HasDerivAt (fun t ↦ sAxis (angleLine z i t)) (-2*cAxis z*i.2) 0 := by
  simpa only [angleLine,zero_add,anglePoint_zero] using angle_rates hz i 0

theorem line_velocity (hz : z ∈ anchors) (i : Param) :
    HasDerivAt (fun t ↦ (angleLine z i t).1) (along z i) 0 := by
  simpa only [angleLine,zero_add,anglePoint_d hz,anglePoint_zero] using
    d_line (diff_anglePoint z 0) i

private theorem cross_derivative {p : ℝ → Vec} {x m : Vec} {a : ℝ}
    (h : HasDerivAt p (scale3 a (cross m x)) 0) (hm : dot m m = 1)
    (hx : dot x x = 1) (ha : dot m x = 0) (b : ℝ) :
    HasDerivAt (fun t ↦ scale3 b (cross m (p t)))
      (-dot (scale3 a (cross m x)) (scale3 b (cross m x)) • x) 0 := by
  have hb := (derivCross (hasDerivAt_const (0:ℝ) m) h).const_smul b
  have eq : dot (scale3 a (cross m x)) (scale3 b (cross m x)) = a*b := by
    have e : dot (cross m x) (cross m x) = dot m m * dot x x - dot m x^2 := by
      dsimp [dot,cross]; ring
    rw [dot_scale_right,dot_comm,dot_scale_right,e,hm,hx,ha]
    ring
  have he : cross m (scale3 a (cross m x)) =
      a • (dot m x • m - dot m m • x) := by
    ext <;> dsimp [cross,dot,scale3] <;> ring
  rw [eq]
  apply hb.congr_deriv
  rw [Cheeger.crossRate,he,hm,ha,show cross (0 : Vec) (p 0) = 0 by simp [cross]]
  simp [smul_smul,mul_comm]

theorem line_along (hz : z ∈ anchors) (i j : Param) :
    HasDerivAt (fun t ↦ along (angleLine z i t) j)
      (acceleration z.1 (along z i) (along z j)) 0 := by
  have h := line_velocity hz i
  exact (cross_derivative (derivFst h) hz.2.1 hz.1.1 hz.2.2.1 _).prodMk
    (cross_derivative (derivSnd h) hz.2.1 hz.1.2 hz.2.2.2 _)

theorem line_tensor {P : E → Form} (hz : z ∈ anchors)
    (hp : ContDiffAt ℝ ∞ P z.1) (i : Param) :
    HasDerivAt (fun t ↦ P (angleLine z i t).1) (fderiv ℝ P z.1 (along z i)) 0 :=
  (hp.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0
    (line_velocity hz i) (by simp)

end Hopf.Ambient.Reduction.Auxiliary
