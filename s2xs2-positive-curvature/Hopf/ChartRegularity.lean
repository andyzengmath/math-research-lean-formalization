import Hopf.Pullback

/-!
# Regularity of the chart metric and its derivatives

Use evaluation on constant vectors to pass between the derivatives of a
scalar pairing and the derivatives of the bundled form. Smoothness is joint
in both parameters, the center and the chart coordinate.
-/

noncomputable section
open scoped ContDiff

namespace Hopf.Ambient

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {x : X} {t r : X → ℝ} {p z u v : X → E}

theorem smooth_radial (hp : ContDiffAt ℝ ∞ p x) (hu : ContDiffAt ℝ ∞ u x) :
    ContDiffAt ℝ ∞ (fun y ↦ radial (p y) (u y)) x :=
  ((smooth_dot hp.fst hu.fst).smul hp.fst).prodMk ((smooth_dot hp.snd hu.snd).smul hp.snd)

theorem smooth_proj (hp : ContDiffAt ℝ ∞ p x) (hu : ContDiffAt ℝ ∞ u x) :
    ContDiffAt ℝ ∞ (fun y ↦ proj (p y) (u y)) x :=
  hu.sub (smooth_radial hp hu)

theorem smooth_velocity (hp : ContDiffAt ℝ ∞ p x) (hz : ContDiffAt ℝ ∞ z x)
    (hu : ContDiffAt ℝ ∞ u x) :
    ContDiffAt ℝ ∞ (fun y ↦ velocity (p y) (z y) (u y)) x := by
  let f := fun y ↦ chart (p y)
  have hh : ContDiffAt ℝ ∞ (Function.uncurry f) (x, proj (p x) (z x)) :=
    smooth_chart hp.fst' contDiffAt_snd
  exact (hh.fderiv (smooth_proj hp hz) (by simp)).clm_apply (smooth_proj hp hu)

theorem smooth_chartPair (ht : ContDiffAt ℝ ∞ t x) (hr : ContDiffAt ℝ ∞ r x)
    (hp : ContDiffAt ℝ ∞ p x) (hz : ContDiffAt ℝ ∞ z x)
    (hu : ContDiffAt ℝ ∞ u x) (hv : ContDiffAt ℝ ∞ v x) (hx : unitSphereProduct (p x)) :
    ContDiffAt ℝ ∞ (fun y ↦ chartPair (t y) (r y) (p y) (z y) (u y) (v y)) x := by
  have hd := (denominator_pos _ (chart_unit _ _ hx (proj_tangent hx (z x)))).ne'
  have h₁ := smooth_radial hp hu
  have h₂ := smooth_radial hp hv
  exact (smooth_g ht hr (smooth_chart hp (smooth_proj hp hz)) (smooth_velocity hp hz hu)
    (smooth_velocity hp hz hv) hd).add
    ((smooth_dot h₁.fst h₂.fst).add (smooth_dot h₁.snd h₂.snd))

theorem smooth_chartMetric (ht : ContDiffAt ℝ ∞ t x) (hr : ContDiffAt ℝ ∞ r x)
    (hp : ContDiffAt ℝ ∞ p x) (hz : ContDiffAt ℝ ∞ z x) (hx : unitSphereProduct (p x)) :
    ContDiffAt ℝ ∞ (fun y ↦ chartMetric (t y) (r y) (p y) (z y)) x := by
  apply smooth_operator
  apply smooth_operator
  simp only [chartMetric_apply]
  exact smooth_chartPair ht.fst'.fst' hr.fst'.fst' hp.fst'.fst' hz.fst'.fst'
    contDiffAt_snd.fst' contDiffAt_snd hx

theorem smooth_chartMetric_d (ht : ContDiffAt ℝ ∞ t x) (hr : ContDiffAt ℝ ∞ r x)
    (hp : ContDiffAt ℝ ∞ p x) (hz : ContDiffAt ℝ ∞ z x) (hx : unitSphereProduct (p x)) :
    ContDiffAt ℝ ∞ (fun y ↦ fderiv ℝ (chartMetric (t y) (r y) (p y)) (z y)) x := by
  let f := fun y ↦ chartMetric (t y) (r y) (p y)
  have hh : ContDiffAt ℝ ∞ (Function.uncurry f) (x, z x) :=
    smooth_chartMetric ht.fst' hr.fst' hp.fst' contDiffAt_snd hx
  exact hh.fderiv hz (by simp)

theorem smooth_chartMetric_dd (ht : ContDiffAt ℝ ∞ t x) (hr : ContDiffAt ℝ ∞ r x)
    (hp : ContDiffAt ℝ ∞ p x) (hz : ContDiffAt ℝ ∞ z x) (hx : unitSphereProduct (p x)) :
    ContDiffAt ℝ ∞ (fun y ↦
      fderiv ℝ (fderiv ℝ (chartMetric (t y) (r y) (p y))) (z y)) x := by
  let f := fun y ↦ fderiv ℝ (chartMetric (t y) (r y) (p y))
  have hh : ContDiffAt ℝ ∞ (Function.uncurry f) (x, z x) :=
    smooth_chartMetric_d ht.fst' hr.fst' hp.fst' contDiffAt_snd hx
  exact hh.fderiv hz (by simp)

theorem chartMetric_smooth (t r : ℝ) {p : E} (hp : unitSphereProduct p) :
    ContDiff ℝ ∞ (chartMetric t r p) :=
  contDiff_iff_contDiffAt.mpr fun _ ↦
    smooth_chartMetric contDiffAt_const contDiffAt_const contDiffAt_const contDiffAt_id hp

end Hopf.Ambient
