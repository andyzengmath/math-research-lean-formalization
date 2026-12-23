import Hopf.CheegerChart
import Hopf.PlaneHessian

/-!
# Sectional curvature for the Cheeger family

The centered chart gives a curvature quotient on independent vectors at each
nonnegative parameter. On frames, twice this quotient defines `F`.
-/

noncomputable section
open scoped ContDiff

namespace Hopf.Ambient.Cheeger.Parametric

def curvatureNum (t : ℝ) (p u v : E) : ℝ :=
  let H := centered t p
  curvNum (H 0) (fderiv ℝ (fderiv ℝ H) 0) (gamma H 0) u v

def value (t : ℝ) (p u v : E) : ℝ :=
  curvatureNum t p u v / areaSq (centered t p 0) u v

def sectional (t : ℝ) (x : Frame ℝ) : ℝ := value t x.p x.u x.v

def F (t : ℝ) (x : Frame ℝ) : ℝ := 2 * sectional t x

theorem area_pos {t : ℝ} (ht : 0 ≤ t) (x : Frame ℝ) :
    0 < areaSq (centered t x.p 0) x.u x.v :=
  areaSq_pos _ (centered_symm ht _ _) (centered_pos ht _) _ _ x.independent

theorem same_plane {t : ℝ} (ht : 0 ≤ t) {x y : Frame ℝ} (h : Deformation.SamePlane x y) :
    F t x = F t y := by
  obtain ⟨hp, a, b, c, d, hdet, hu, hv⟩ := h
  have hd := (centered_smooth ht y.p).differentiable (by simp) 0
  have hs := derivative_symm hd (centered_symm ht y.p)
  unfold F sectional
  rw [hp, hu, hv]
  exact congrArg (2 * ·) (section_basis _ _ _ (centered_symm ht _ _)
    (christoffel_symm _ hs) _ _ a b c d hdet)

section Smooth

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {x : X} {t : X → ℝ} {p z u v : X → E}

private theorem smooth_centered_d (ht : ContDiffAt ℝ ∞ t x) (hp : ContDiffAt ℝ ∞ p x)
    (hz : ContDiffAt ℝ ∞ z x) (hx : 0 ≤ t x) :
    ContDiffAt ℝ ∞ (fun y ↦ fderiv ℝ (centered (t y) (p y)) (z y)) x := by
  let H := fun y ↦ centered (t y) (p y)
  have h : ContDiffAt ℝ ∞ (Function.uncurry H) (x, z x) :=
    smooth_centered ht.fst' hp.fst' contDiffAt_snd hx
  exact h.fderiv hz (by simp)

theorem smooth_value (ht : ContDiffAt ℝ ∞ t x) (hp : ContDiffAt ℝ ∞ p x)
    (hu : ContDiffAt ℝ ∞ u x) (hv : ContDiffAt ℝ ∞ v x)
    (hx : 0 ≤ t x) (hi : Independent (u x) (v x)) :
    ContDiffAt ℝ ∞ (fun y ↦ value (t y) (p y) (u y) (v y)) x := by
  let H := fun y ↦ centered (t y) (p y)
  let C := fun y ↦ fderiv ℝ (H y)
  have hA : ContDiffAt ℝ ∞ (fun y ↦ H y 0) x := smooth_centered ht hp contDiffAt_const hx
  have hC : ContDiffAt ℝ ∞ (fun y ↦ C y 0) x := smooth_centered_d ht hp contDiffAt_const hx
  have hC' : ContDiffAt ℝ ∞ (Function.uncurry C) (x, (0 : E)) :=
    smooth_centered_d ht.fst' hp.fst' contDiffAt_snd hx
  have hD : ContDiffAt ℝ ∞ (fun y ↦ fderiv ℝ (C y) 0) x := hC'.fderiv contDiffAt_const (by simp)
  have hB : ContDiffAt ℝ ∞ (fun y ↦ gamma (H y) 0) x :=
    smooth_christoffel hA hC (centered_pos hx _).invertible
  change ContDiffAt ℝ ∞ (fun y ↦
    curvNum (H y 0) (fderiv ℝ (C y) 0) (gamma (H y) 0) (u y) (v y) /
      areaSq (H y 0) (u y) (v y)) x
  apply ContDiffAt.div
  · unfold curvNum
    fun_prop
  · unfold areaSq
    fun_prop
  · exact (areaSq_pos _ (centered_symm hx _ _) (centered_pos hx _) _ _ hi).ne'

end Smooth

theorem smooth_F {t : ℝ} (ht : 0 ≤ t) {x : ℝ → Frame ℝ} (hx : FrameCurve x) :
    ContDiffAt ℝ ∞ (fun s ↦ F t (x s)) 0 :=
  contDiffAt_const.mul (smooth_value contDiffAt_const hx.1 hx.2.1 hx.2.2 ht (x 0).independent)

end Hopf.Ambient.Cheeger.Parametric
