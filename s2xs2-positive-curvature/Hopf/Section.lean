import Hopf.Tangent
import Hopf.Normalized
import Hopf.SectionAlgebra

/-!
# Sectional curvature on the real frame space

We evaluate in the chart centered at the frame. The numerator uses ordinary
second derivatives and the Christoffel bilinear map. The denominator is
strictly positive for every independent pair in the common metric window.
-/

noncomputable section
open scoped ContDiff

namespace Hopf.Ambient

attribute [local irreducible] chartMetric gForm

def sectionValue (t r : ℝ) (p u v : E) : ℝ :=
  let H := chartMetric t r p
  let B := christoffel (H 0) (fderiv ℝ H 0)
  curvNum (H 0) (fderiv ℝ (fderiv ℝ H) 0) B u v / areaSq (H 0) u v

def sec (t r : ℝ) (x : Frame ℝ) : ℝ := sectionValue t r x.p x.u x.v

private theorem area_pos (A : Form) (hs : Symmetric A) (pos : Positive A)
    (u v : E) (hi : Independent u v) : 0 < areaSq A u v :=
  areaSq_pos A hs pos u v hi

theorem frame_area_pos {t r : ℝ} (h : Admissible t r) (x : Frame ℝ) :
    0 < areaSq (chartMetric t r x.p 0) x.u x.v :=
  area_pos (chartMetric t r x.p 0) (chartMetric_symm t r x.p 0)
    (@chartMetric_positive t r h x.p x.hp) x.u x.v x.independent

/-- All changes of basis, including orientation reversal. -/
theorem sectionValue_basis (t r : ℝ) {p : E} (hp : unitSphereProduct p)
    (u v : E) (a b c d : ℝ) (h : a*d - b*c ≠ 0) :
    sectionValue t r p (a • u + b • v) (c • u + d • v) = sectionValue t r p u v := by
  have hd := (chartMetric_smooth t r hp).differentiable (by simp) 0
  have hs := derivative_symm hd (chartMetric_symm t r p)
  exact section_basis _ _ _ (chartMetric_symm t r p 0) (christoffel_symm _ hs) u v a b c d h

section Smooth

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : X} {u v : X → E}

private theorem smooth_curvNum {A : X → Form} {D : X → MetricHessian} {B : X → Connection}
    (ha : ContDiffAt ℝ ∞ A x) (hd : ContDiffAt ℝ ∞ D x) (hb : ContDiffAt ℝ ∞ B x)
    (hu : ContDiffAt ℝ ∞ u x) (hv : ContDiffAt ℝ ∞ v x) :
    ContDiffAt ℝ ∞ (fun y ↦ curvNum (A y) (D y) (B y) (u y) (v y)) x := by
  unfold curvNum
  fun_prop

private theorem smooth_areaSq {A : X → Form} (ha : ContDiffAt ℝ ∞ A x)
    (hu : ContDiffAt ℝ ∞ u x) (hv : ContDiffAt ℝ ∞ v x) :
    ContDiffAt ℝ ∞ (fun y ↦ areaSq (A y) (u y) (v y)) x := by
  unfold areaSq
  fun_prop

private theorem smooth_ratio {A : X → Form} {C : X → MetricDerivative}
    {D : X → MetricHessian}
    (ha : ContDiffAt ℝ ∞ A x) (hc : ContDiffAt ℝ ∞ C x) (hd : ContDiffAt ℝ ∞ D x)
    (hu : ContDiffAt ℝ ∞ u x) (hv : ContDiffAt ℝ ∞ v x)
    (hs : Symmetric (A x)) (pos : Positive (A x)) (hi : Independent (u x) (v x)) :
    ContDiffAt ℝ ∞ (fun y ↦ curvNum (A y) (D y) (christoffel (A y) (C y)) (u y) (v y) /
      areaSq (A y) (u y) (v y)) x := by
  have hΓ := smooth_christoffel ha hc pos.invertible
  have hn := areaSq_pos _ hs pos _ _ hi
  exact (smooth_curvNum ha hd hΓ hu hv).div (smooth_areaSq ha hu hv) hn.ne'

/-- Joint regularity at each independent frame in the admissible range. -/
theorem smooth_sectionValue {t r : X → ℝ} {p : X → E}
    (ht : ContDiffAt ℝ ∞ t x) (hr : ContDiffAt ℝ ∞ r x)
    (hp : ContDiffAt ℝ ∞ p x) (hu : ContDiffAt ℝ ∞ u x) (hv : ContDiffAt ℝ ∞ v x)
    (hadm : Admissible (t x) (r x)) (hx : unitSphereProduct (p x))
    (hi : Independent (u x) (v x)) :
    ContDiffAt ℝ ∞ (fun y ↦ sectionValue (t y) (r y) (p y) (u y) (v y)) x := by
  exact smooth_ratio
    (A := fun y ↦ chartMetric (t y) (r y) (p y) 0)
    (C := fun y ↦ fderiv ℝ (chartMetric (t y) (r y) (p y)) 0)
    (D := fun y ↦ fderiv ℝ (fderiv ℝ (chartMetric (t y) (r y) (p y))) 0)
    (smooth_chartMetric ht hr hp contDiffAt_const hx)
    (smooth_chartMetric_d ht hr hp contDiffAt_const hx)
    (smooth_chartMetric_dd ht hr hp contDiffAt_const hx)
    hu hv (chartMetric_symm (t x) (r x) (p x) 0)
    (@chartMetric_positive (t x) (r x) hadm (p x) hx) hi

end Smooth

/-- Attainment follows from compactness and basis invariance, before any sign estimate. -/
theorem sec_minimum {t r : ℝ} (h : Admissible t r) :
    ∃ x : Frame ℝ, ∀ y : Frame ℝ, sec t r x ≤ sec t r y := by
  apply frame_minimum (sectionValue t r)
  · intro z hz
    have he : ContDiffAt ℝ ∞ (fun y : E × E × E ↦ sectionValue t r y.1 y.2.1 y.2.2) z :=
      smooth_sectionValue contDiffAt_const contDiffAt_const contDiffAt_fst
        contDiffAt_snd.fst contDiffAt_snd.snd h hz.1 (normal_frame z hz)
    exact he.continuousAt.continuousWithinAt
  · intro x a b c ha hc
    simpa only [zero_smul, add_zero] using
      sectionValue_basis t r x.hp x.u x.v a 0 b c (by simpa using mul_ne_zero ha hc)

end Hopf.Ambient
