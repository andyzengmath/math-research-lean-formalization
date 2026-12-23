import Hopf.Equator
import Hopf.TorusPhase

/-!
# Division by the quadratic time parameter

At zero shear the metric is polynomial of the form G₀ + t²(h − t q + t² k).
Interpolation at three fixed times bundles the quadratic factor as a field of
bilinear forms, including at time zero. The interpolating forms are used only
linearly, so there is no need to invert a metric at the interpolation times.
-/

noncomputable section
open scoped ContDiff
namespace Hopf.Ambient.Deformation

attribute [local irreducible] chartMetric gForm

def firstTensor (p u v : E) : ℝ :=
  hLabel eA p u v + hLabel eB (iota p) (iota u) (iota v)

def lastTensor (p u v : E) : ℝ :=
  kLabel eA p u v + kLabel eB (iota p) (iota u) (iota v)

def timeBlock (t : ℝ) (p z : E) : Form :=
  ((t+1)*(2-t)/2) • (chartMetric 1 0 p z - chartMetric 0 0 p z) +
    ((t-1)*(t-2)/6) • (chartMetric (-1) 0 p z - chartMetric 0 0 p z) +
    ((t-1)*(t+1)/12) • (chartMetric 2 0 p z - chartMetric 0 0 p z)

theorem timeBlock_apply (t : ℝ) (p z u v : E) :
    let q := chart p (proj p z)
    let U := velocity p z u
    let V := velocity p z v
    timeBlock t p z u v =
      firstTensor q U V - t * (rhoY eA q U * rhoY eA q V) + t^2 * lastTensor q U V := by
  simp only [timeBlock, add_apply, smul_apply, sub_apply, smul_eq_mul, chartMetric_apply,
    chartPair, g_initial, initial, firstTensor, lastTensor]
  ring

theorem timeBlock_zero (p z u v : E) :
    timeBlock 0 p z u v =
      firstTensor (chart p (proj p z)) (velocity p z u) (velocity p z v) := by
  simp only [timeBlock_apply, zero_mul, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, add_zero]

theorem chart_time (t : ℝ) (p z : E) :
    chartMetric t 0 p z = chartMetric 0 0 p z + t^2 • timeBlock t p z := by
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  simp only [add_apply, smul_apply, smul_eq_mul, chartMetric_apply, chartPair, g_initial,
    initial, timeBlock_apply, firstTensor, lastTensor]
  ring

section
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : X}
  {p z : X → E} {t : X → ℝ}

theorem smooth_timeBlock (ht : ContDiffAt ℝ ∞ t x) (hp : ContDiffAt ℝ ∞ p x)
    (hz : ContDiffAt ℝ ∞ z x) (hu : unitSphereProduct (p x)) :
    ContDiffAt ℝ ∞ (fun y ↦ timeBlock (t y) (p y) (z y)) x := by
  have h (s : ℝ) : ContDiffAt ℝ ∞
      (fun y ↦ chartMetric s 0 (p y) (z y) - chartMetric 0 0 (p y) (z y)) x :=
    (smooth_chartMetric contDiffAt_const contDiffAt_const hp hz hu).sub
      (smooth_chartMetric contDiffAt_const contDiffAt_const hp hz hu)
  have a : ContDiffAt ℝ ∞ (fun y ↦ (t y+1)*(2-t y)/2) x := by fun_prop
  have b : ContDiffAt ℝ ∞ (fun y ↦ (t y-1)*(t y-2)/6) x := by fun_prop
  have c : ContDiffAt ℝ ∞ (fun y ↦ (t y-1)*(t y+1)/12) x := by fun_prop
  exact ((a.smul (h 1)).add (b.smul (h (-1)))).add (c.smul (h 2))

theorem smooth_timeBlock_d (ht : ContDiffAt ℝ ∞ t x) (hp : ContDiffAt ℝ ∞ p x)
    (hz : ContDiffAt ℝ ∞ z x) (hu : unitSphereProduct (p x)) :
    ContDiffAt ℝ ∞ (fun y ↦ fderiv ℝ (timeBlock (t y) (p y)) (z y)) x := by
  let f := fun y ↦ timeBlock (t y) (p y)
  have h : ContDiffAt ℝ ∞ (Function.uncurry f) (x, z x) :=
    smooth_timeBlock ht.fst' hp.fst' contDiffAt_snd hu
  exact h.fderiv hz (by simp)

end

theorem timeBlock_smooth (t : ℝ) {p : E} (hp : unitSphereProduct p) :
    ContDiff ℝ ∞ (timeBlock t p) :=
  contDiff_iff_contDiffAt.mpr fun _ ↦
    smooth_timeBlock contDiffAt_const contDiffAt_const contDiffAt_id hp

theorem chart_time_d (t : ℝ) {p : E} (hp : unitSphereProduct p) (z : E) :
    fderiv ℝ (chartMetric t 0 p) z =
      fderiv ℝ (chartMetric 0 0 p) z + t^2 • fderiv ℝ (timeBlock t p) z := by
  have h := ((chartMetric_smooth 0 0 hp).differentiable (by simp) z).hasFDerivAt
  have k := ((timeBlock_smooth t hp).differentiable (by simp) z).hasFDerivAt
  rw [funext (chart_time t p)]
  exact (h.fun_add (k.const_smul (t^2))).fderiv

theorem chart_time_dd (t : ℝ) {p : E} (hp : unitSphereProduct p) (z : E) :
    fderiv ℝ (fderiv ℝ (chartMetric t 0 p)) z =
      fderiv ℝ (fderiv ℝ (chartMetric 0 0 p)) z +
        t^2 • fderiv ℝ (fderiv ℝ (timeBlock t p)) z := by
  have hd {f : E → Form} (h : ContDiff ℝ ∞ f) :
      DifferentiableAt ℝ (fderiv ℝ f) z :=
    (h.fderiv_right (m := ∞) (by simp)).differentiable (by simp) z
  have k := (hd (timeBlock_smooth t hp)).hasFDerivAt
  have h := (hd (chartMetric_smooth 0 0 hp)).hasFDerivAt
  rw [funext (chart_time_d t hp)]
  exact (h.fun_add (k.const_smul (t^2))).fderiv

theorem lower_time (t : ℝ) {p : E} (hp : unitSphereProduct p) (u v : E) :
    lower (fderiv ℝ (chartMetric t 0 p) 0) u v =
      lower (fderiv ℝ (chartMetric 0 0 p) 0) u v +
        t^2 • lower (fderiv ℝ (timeBlock t p) 0) u v := by
  rw [chart_time_d t hp]
  apply ContinuousLinearMap.ext
  intro w
  simp only [lower_apply, add_apply, smul_apply, smul_eq_mul]
  ring

end Hopf.Ambient.Deformation
