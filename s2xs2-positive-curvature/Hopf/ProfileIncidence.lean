import Hopf.SphereEquations
import Hopf.TorusFamily

/-!
# The four-dimensional locus of oriented common-axis anchors
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Reduction

open Cheeger Deformation

/-- Unit lengths for both points and the axis, then the two incidences. -/
def incidence (z : Anchor) : ℝ × ℝ × ℝ × ℝ × ℝ :=
  ((dot z.1.1 z.1.1 - 1)/2, (dot z.1.2 z.1.2 - 1)/2, (dot z.2 z.2 - 1)/2,
    dot z.2 z.1.1, dot z.2 z.1.2)

theorem incidence_zero (z : Anchor) : z ∈ anchors ↔ incidence z = 0 := by
  simp [anchors, incidence, Prod.ext_iff, unitSphereProduct, sub_eq_zero, and_assoc]

theorem incidence_smooth (z : Anchor) : ContDiffAt ℝ ∞ incidence z := by
  unfold incidence dot
  fun_prop

private theorem d_unit {f : ℝ → Vec} {v : Vec} (h : HasDerivAt f v 0) :
    HasDerivAt (fun s ↦ (dot (f s) (f s) - 1)/2) (dot (f 0) v) 0 := by
  apply (((derivDot h h).sub_const 1).div_const 2).congr_deriv
  rw [dot_comm v]
  ring

theorem incidence_derivative (z w : Anchor) :
    fderiv ℝ incidence z w =
      (dot z.1.1 w.1.1, dot z.1.2 w.1.2, dot z.2 w.2,
        dot w.2 z.1.1 + dot z.2 w.1.1, dot w.2 z.1.2 + dot z.2 w.1.2) := by
  let f := fun s : ℝ ↦ z + s • w
  have hf : HasDerivAt f w 0 := by
    simpa [f] using ((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add z
  have e : f 0 = z := by simp [f]
  have hx := derivFst (derivFst hf)
  have hy := derivSnd (derivFst hf)
  have hm := derivSnd hf
  have h := (d_unit hx).prodMk ((d_unit hy).prodMk ((d_unit hm).prodMk
    ((derivDot hm hx).prodMk (derivDot hm hy))))
  rw [e] at h
  have k := ((incidence_smooth z).differentiableAt (by simp)).hasFDerivAt
  exact (k.comp_hasDerivAt_of_eq 0 hf e.symm).unique h

private theorem right_dot (x y m : Vec) (a b : ℝ) :
    dot x (a • y + b • m) = a * dot x y + b * dot x m := by
  simp [dot]
  ring

theorem incidence_submersion {z : Anchor} (hz : z ∈ anchors) :
    Function.Surjective (fderiv ℝ incidence z) := by
  rintro ⟨a,b,c,d,e⟩
  obtain ⟨⟨hx,hy⟩,hm,hu,hv⟩ := hz
  refine ⟨((a • z.1.1 + d • z.2, b • z.1.2 + e • z.2), c • z.2),?_⟩
  rw [incidence_derivative]
  have mul (x y : Vec) : dot x (c • y) = c * dot x y := dot_scale_right _ _ _
  simp only [right_dot, mul, dot_comm (c • z.2), hx, hy, hm, hu, hv,
    dot_comm z.1.1 z.2, dot_comm z.1.2 z.2, mul_one, mul_zero, add_zero, zero_add]

end Hopf.Ambient.Reduction
