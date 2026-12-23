import Hopf.RemarkScale
import Hopf.RemarkMirror
import Hopf.RemarkRegular

/-!
# Sectional curvature and the initial area divisor
-/

noncomputable section
open Filter Set
open scoped ContDiff Topology

namespace Hopf.Ambient.Reduction.Auxiliary

open Cheeger Deformation Slope
open Cheeger.Parametric

variable {g : Auxiliary.Field} {b t : ℝ}

def secOf (g : Auxiliary.Field) (P : Plane) (t : ℝ) : ℝ :=
  frameSec g t (representative P)

def frameArea (g : Auxiliary.Field) (t : ℝ) (q : Columns) : ℝ :=
  areaSq (chartOf g t q.1 0) q.2.1 q.2.2

def areaRatio (g : Auxiliary.Field) (P : Plane) (t : ℝ) : ℝ :=
  let q := columns (representative P)
  frameArea g t q / frameArea g 0 q

def fixedArea (g : Auxiliary.Field) (P : Plane) (t : ℝ) : ℝ :=
  areaRatio g P t * secOf g P t

def third (g : Auxiliary.Field) (P : Plane) (t : ℝ) : ℝ :=
  secOf g P t / 3

attribute [local irreducible] representative chartOf

theorem Regular.initial_area (h : Regular g) (x : Frame ℝ) :
    0 < frameArea g 0 (columns x) := by
  change 0 < areaSq (chartOf g 0 x.p 0) x.u x.v
  rw [chartOf_zero h.zero,Pi.smul_apply,areaSq_smul]
  exact mul_pos (by norm_num) (area_pos zero_le_one x)

theorem Regular.initial_scale (h : Regular g) (P : Plane) : areaRatio g P 0 = 1 :=
  div_self (h.initial_area _).ne'

theorem Regular.initial_sec (h : Regular g) (P : Plane) :
    secOf g P 0 = Parametric.curvature 1 P := by
  have hi := half_metric_sectional zero_le_one (representative P)
  rw [plane_rep] at hi
  rw [secOf,frameSec,chartOf_zero h.zero]
  exact hi

theorem frame_area_ratio
    (hs : ∀ s p, unitSphereProduct p → Symmetric (chartOf g s p 0))
    (x : Frame ℝ) (t : ℝ) :
    areaRatio g (plane x) t = frameArea g t (columns x) / frameArea g 0 (columns x) := by
  let y := representative (plane x)
  obtain ⟨hp,a,b,c,d,hd,hu,hv⟩ := plane_eq_iff.mp (plane_rep (plane x))
  have he (s : ℝ) :
      frameArea g s (columns y) = (a*d-b*c)^2 * frameArea g s (columns x) := by
    change areaSq (chartOf g s (representative (plane x)).p 0)
      (representative (plane x)).u (representative (plane x)).v = _
    rw [hp,hu,hv]
    exact areaSq_basis _ (hs s _ x.hp) x.u x.v a b c d
  change frameArea g t (columns y) / frameArea g 0 (columns y) = _
  rw [he,he,mul_div_mul_left _ _ (pow_ne_zero 2 hd)]

theorem secOf_frame
    (hs : ∀ p, unitSphereProduct p → ∀ z, Symmetric (chartOf g t p z))
    (hc : ∀ p, unitSphereProduct p → ContDiff ℝ ∞ (chartOf g t p)) (x : Frame ℝ) :
    secOf g (plane x) t = frameSec g t x := by
  obtain ⟨hp,a,b,c,d,hd,hu,hv⟩ := plane_eq_iff.mp (plane_rep (plane x))
  have hf := derivative_symm ((hc _ x.hp).differentiable (by simp) 0) (hs _ x.hp)
  unfold secOf frameSec
  rw [hp,hu,hv]
  exact section_basis _ _ _ (hs _ x.hp 0) (christoffel_symm _ hf) _ _ a b c d hd

theorem fixedArea_frame (h : Regular g)
    (hs : ∀ s p, unitSphereProduct p → ∀ z, Symmetric (chartOf g s p z))
    (hc : ∀ p, unitSphereProduct p → ContDiff ℝ ∞ (chartOf g t p))
    (hp : ∀ p, unitSphereProduct p → Positive (chartOf g t p 0)) (x : Frame ℝ) :
    let H := chartOf g t x.p
    fixedArea g (plane x) t =
      curvNum (H 0) (fderiv ℝ (fderiv ℝ H) 0) (gamma H 0) x.u x.v / frameArea g 0 (columns x) := by
  have ha : 0 < frameArea g t (columns x) :=
    areaSq_pos _ (hs t _ x.hp 0) (hp _ x.hp) _ _ x.independent
  rw [fixedArea,frame_area_ratio (fun s p hu ↦ hs s p hu 0),secOf_frame (hs t) hc]
  let H := chartOf g t x.p
  let N := curvNum (H 0) (fderiv ℝ (fderiv ℝ H) 0) (gamma H 0) x.u x.v
  change frameArea g t (columns x) / frameArea g 0 (columns x) *
    (N / frameArea g t (columns x)) = N / frameArea g 0 (columns x)
  have hz := h.initial_area x
  field_simp

end Hopf.Ambient.Reduction.Auxiliary
