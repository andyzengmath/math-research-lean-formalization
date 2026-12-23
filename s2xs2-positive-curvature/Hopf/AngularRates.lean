import Hopf.ChartShape
import Hopf.TorusFamily
import Hopf.LiftNormal
import Hopf.Riemann

/-!
# Rates along lines in centered coordinates

The angular columns give opposite derivatives of the dot product of the two sphere points.
For a common perpendicular axis, its pairings with chart velocities have zero derivative.
-/

noncomputable section

open scoped ContDiff

namespace Hopf.Ambient.Deformation

open Cheeger

attribute [local irreducible] timeBlock

def lineCos (p i : E) (s : ℝ) : ℝ :=
  dot (position p (s • i)).1 (position p (s • i)).2

def lineX (p i w : E) (m : Vec) (s : ℝ) : ℝ :=
  dot m (velocity p (s • i) w).1

def lineY (p i w : E) (m : Vec) (s : ℝ) : ℝ :=
  dot m (velocity p (s • i) w).2

private theorem lineCos_rate {p i : E} (hi : tangentAt p i) :
    HasDerivAt (lineCos p i) (dot i.1 p.2 + dot p.1 i.2) 0 := by
  have h : HasDerivAt (fun s : ℝ ↦ position p (s • i)) (proj p i) 0 := chart_center p i
  rw [proj_eq hi] at h
  apply (derivDot (derivFst h) (derivSnd h)).congr_deriv
  simp only [zero_smul, position_center]

theorem cosine_rates {z : Anchor} (hz : z ∈ anchors) :
    let p := z.1
    let m := z.2
    let S := dot m (cross p.1 p.2)
    HasDerivAt (lineCos p (torusU p m)) S 0 ∧ HasDerivAt (lineCos p (torusV p m)) (-S) 0 := by
  obtain ⟨hp, hm, hx, hy⟩ := hz
  let f := torusFrame z.1 z.2 hp hm hx hy
  constructor
  · apply (lineCos_rate (p := z.1) (i := torusU z.1 z.2) f.hu).congr_deriv
    simp only [torusU, dot, cross, zero3]
    ring
  · apply (lineCos_rate (p := z.1) (i := torusV z.1 z.2) f.hv).congr_deriv
    simp only [torusV, dot, cross, zero3]
    ring

private theorem dot_smul_vec (m x : Vec) (a : ℝ) : dot m (a • x) = a * dot m x :=
  dot_scale_right a m x

theorem height_rates {z : Anchor} (hz : z ∈ anchors) (i w : E) :
    HasDerivAt (lineX z.1 i w z.2) 0 0 ∧ HasDerivAt (lineY z.1 i w z.2) 0 0 := by
  obtain ⟨_, _, hx, hy⟩ := hz
  have h := velocity_derivative z.1 i w
  have hm := hasDerivAt_const (0 : ℝ) z.2
  have hzero (x : Vec) : dot (0 : Vec) x = 0 := by simp [dot]
  constructor
  · apply (derivDot hm (derivFst h)).congr_deriv
    simp only [hzero, acceleration, dot_smul_vec, hx, mul_zero, add_zero]
  · apply (derivDot hm (derivSnd h)).congr_deriv
    simp only [hzero, acceleration, dot_smul_vec, hy, mul_zero, add_zero]

theorem start_rates {z : Anchor} (hz : z ∈ anchors) (i : E) (r s : ℝ) :
    let w := axial z.2 r s
    lineCos z.1 i 0 = dot z.1.1 z.1.2 ∧
      lineX z.1 i w z.2 0 = r ∧ lineY z.1 i w z.2 0 = s := by
  obtain ⟨_, hm, hx, hy⟩ := hz
  have hw : tangentAt z.1 (axial z.2 r s) := by
    change dot z.1.1 (r • z.2) = 0 ∧ dot z.1.2 (s • z.2) = 0
    simp only [dot_smul_vec, dot_comm z.1.1 z.2, dot_comm z.1.2 z.2, hx, hy, mul_zero,
      and_self]
  simp only [lineCos, lineX, lineY, zero_smul, position_center, velocity, map_zero,
    ContinuousLinearMap.comp_apply, chart_fderiv_zero, proj_eq hw]
  simp only [axial, dot_smul_vec, hm, mul_one, and_self]

theorem lower_rate {p : E} (hp : unitSphereProduct p) (i u v w : E) :
    HasDerivAt (fun s : ℝ ↦ lower (fderiv ℝ (timeBlock 0 p) (s • i)) u v w)
      (lower (fderiv ℝ (fderiv ℝ (timeBlock 0 p)) 0 i) u v w) 0 := by
  have hl : HasDerivAt (fun s : ℝ ↦ s • i) i 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).smul_const i
  have hd := ((timeBlock_smooth 0 hp).fderiv_right (m := ∞) (by simp)).differentiable (by simp) 0
  have h := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)
  have he (a b c : E) :
      HasDerivAt (fun s : ℝ ↦ fderiv ℝ (timeBlock 0 p) (s • i) a b c)
        (fderiv ℝ (fderiv ℝ (timeBlock 0 p)) 0 i a b c) 0 := by
    have hab := (h.clm_apply (hasDerivAt_const (0 : ℝ) a)).clm_apply (hasDerivAt_const (0 : ℝ) b)
    simpa only [Function.comp_def, map_zero, add_zero] using
      hab.clm_apply (hasDerivAt_const (0 : ℝ) c)
  simpa only [lower_apply, Pi.add_apply, Pi.sub_apply] using
    (((he u v w).add (he v u w)).sub (he w u v)).div_const 2

end Hopf.Ambient.Deformation
