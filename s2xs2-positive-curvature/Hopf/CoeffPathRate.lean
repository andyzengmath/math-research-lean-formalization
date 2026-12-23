import Hopf.CoeffPath

/-!
# Recovering the two metric coefficients and the first rate
-/

noncomputable section
open Filter Set
open scoped ContDiff Topology

namespace Hopf.Ambient.Reduction.Auxiliary

open Cheeger Deformation Slope
open Cheeger.Parametric

open Surface

variable {g : Field} {P Q : E → Form} {p : E} {z : Anchor}

private theorem smooth_slice (h : QuadPath g P Q) (hp : unitSphereProduct p) (t : ℝ) :
    ContDiffAt ℝ ∞ (g t) p :=
  (h.path.regular.smooth t p hp).comp p (f := fun x ↦ (t,x))
    (contDiffAt_const.prodMk contDiffAt_id)

private theorem recover (h : QuadPath g P Q) (p : E) :
    P p = (1/2 : ℝ) • (g 1 p - g (-1) p) ∧ Q p = g 1 p - g 0 p - P p := by
  rw [h.formula 1, h.formula (-1), h.path.regular.zero]
  constructor <;> module

theorem QuadPath.first_smooth (h : QuadPath g P Q) (hp : unitSphereProduct p) :
    ContDiffAt ℝ ∞ P p := by
  rw [show P = fun x ↦ (1/2 : ℝ) • (g 1 x - g (-1) x) from funext fun x ↦ (recover h x).1]
  exact (contDiffAt_const (c := (1/2 : ℝ))).smul ((smooth_slice h hp _).sub (smooth_slice h hp _))

theorem QuadPath.second_smooth (h : QuadPath g P Q) (hp : unitSphereProduct p) :
    ContDiffAt ℝ ∞ Q p := by
  rw [show Q = fun x ↦ g 1 x - g 0 x - P x from funext fun x ↦ (recover h x).2]
  exact ((smooth_slice h hp _).sub (smooth_slice h hp _)).sub (h.first_smooth hp)

theorem QuadPath.first_symm (h : QuadPath g P Q) (hp : unitSphereProduct p) :
    Symmetric (P p) := by
  intro u v
  rw [(recover h p).1]
  change 1/2 * (g 1 p u v - g (-1) p u v) = 1/2 * (g 1 p v u - g (-1) p v u)
  rw [h.path.regular.symm 1 p hp u v, h.path.regular.symm (-1) p hp u v]

theorem QuadPath.derivative (h : QuadPath g P Q) (p u v : E) (t : ℝ) :
    HasDerivAt (fun r ↦ g r p u v) (P p u v + 2*t*Q p u v) t := by
  simp_rw [h.formula]
  change HasDerivAt (fun r : ℝ ↦ half p u v + r * P p u v + r^2 * Q p u v) _ t
  simpa using (((hasDerivAt_id' t).mul_const (P p u v)).const_add (half p u v)).fun_add
    ((hasDerivAt_pow 2 t).mul_const (Q p u v))

theorem QuadPath.angular_zero (h : QuadPath g P Q) (hz : z ∈ anchors) (i j : Param) :
    P z.1 (along z i) (along z j) = 0 := by
  simpa using (h.derivative z.1 (along z i) (along z j) 0).unique
    (h.path.rate hz (splitPair i) (splitPair j))

end Hopf.Ambient.Reduction.Auxiliary
