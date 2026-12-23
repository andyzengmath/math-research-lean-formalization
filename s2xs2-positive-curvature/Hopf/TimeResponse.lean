import Hopf.FirstChange
import Hopf.BackgroundCurvature

/-!
# The quadratic time factor on arbitrary frames

Each pairing difference involves both metrics but only one lowered variation.
The formula works at a moving frame without assuming that the background
curvature or the background Christoffel symbols vanish there.
-/

noncomputable section
namespace Hopf.Ambient.Deformation
open Cheeger

local instance : NormedAddCommGroup MetricDerivative := inferInstance
local instance : NormedSpace ℝ MetricDerivative := inferInstance

def timeNumerator (t : ℝ) (p u v : E) : ℝ :=
  let B := timeBlock t p
  numeratorChange (B 0) (fderiv ℝ B 0) (fderiv ℝ (fderiv ℝ B) 0)
    (gamma (chartMetric 0 0 p) 0) (gamma (chartMetric t 0 p) 0) u v

def timeArea (t : ℝ) (p u v : E) : ℝ :=
  let A := chartMetric 0 0 p 0
  let G := chartMetric t 0 p 0
  let B := timeBlock t p 0
  B u u * G v v + A u u * B v v - B u v * (G u v + A u v)

/-- Divided change of 18 times sectional curvature, defined also at zero time. -/
def response (t : ℝ) (p u v : E) : ℝ :=
  18 * (timeNumerator t p u v - sectionValue 0 0 p u v * timeArea t p u v) /
    areaSq (chartMetric t 0 p 0) u v

attribute [local irreducible] gamma chartMetric timeBlock lower

private theorem pairing_diff (A G B : Form) (R T : Connection) (K : MetricDerivative) (s : ℝ)
    (ha : Symmetric A) (hg : G = A + s • B)
    (hk : ∀ u v, G (T u v) = A (R u v) + s • lower K u v) (u v x y : E) :
    G (T u v) (T x y) = A (R u v) (R x y) + s * pairingChange B K R T u v x y := by
  have h := DFunLike.congr_fun (hk x y) (R u v)
  rw [hg] at h
  simp only [add_apply, smul_apply, smul_eq_mul] at h
  rw [hk, add_apply, smul_apply, smul_eq_mul, ha (R u v) (T x y),
    ha (R u v) (R x y), pairingChange]
  linear_combination h

private theorem angular_change {t : ℝ} (ha : Admissible t 0)
    {p : E} (hp : unitSphereProduct p) (u v : E) :
    chartMetric t 0 p 0 (gamma (chartMetric t 0 p) 0 u v) =
      chartMetric 0 0 p 0 (gamma (chartMetric 0 0 p) 0 u v) +
        t^2 • lower (fderiv ℝ (timeBlock t p) 0) u v := by
  rw [gamma, gamma, christoffel_lower (chartMetric_positive ha hp).invertible,
    christoffel_lower (chartMetric_positive admissible_zero hp).invertible, lower_time t hp]

private theorem component_add (s : ℝ) (H K : MetricHessian) (u v w x : E) :
    (H + s • K) u v w x = H u v w x + s * K u v w x := rfl

theorem numerator_time {t : ℝ} (ha : Admissible t 0) {p : E} (hp : unitSphereProduct p)
    (u v : E) :
    let H := chartMetric t 0 p
    curvNum (H 0) (fderiv ℝ (fderiv ℝ H) 0) (gamma H 0) u v =
      numerator p u v + t^2 * timeNumerator t p u v := by
  have h := pairing_diff _ _ _ _ _ _ _ (chartMetric_symm 0 0 p 0)
    (chart_time t p 0) (angular_change ha hp)
  simp only [timeNumerator, numeratorChange, numerator, curvNum, hessianPart, chart_time_dd t hp,
    component_add, h u v u v, h u u v v]
  ring

theorem area_time (t : ℝ) (p u v : E) :
    areaSq (chartMetric t 0 p 0) u v =
      areaSq (chartMetric 0 0 p 0) u v + t^2 * timeArea t p u v := by
  simp only [areaSq, timeArea, chart_time t p 0, add_apply, smul_apply, smul_eq_mul]
  ring

attribute [local irreducible] areaSq timeArea timeNumerator sec sectionValue

private theorem fraction_diff (s n d n' d' x y : ℝ) (hn : x = n + s*n')
    (hd : y = d + s*d') (hy : 0 < y) (hp : 0 < d) :
    18 * (x/y) = 18 * (n/d) + s * (18 * (n' - n/d * d') / y) := by
  field_simp
  rw [hn, hd]
  ring

theorem section_time {t : ℝ} (ha : Admissible t 0) (x : Frame ℝ) :
    18 * sec t 0 x = 18 * sec 0 0 x + t^2 * response t x.p x.u x.v := by
  have h := fraction_diff _ _ _ _ _ _ _ (numerator_time ha x.hp x.u x.v)
    (area_time t x.p x.u x.v) (frame_area_pos ha x) (frame_area_pos admissible_zero x)
  simpa only [sec, response, sectionValue, numerator, gamma] using h

end Hopf.Ambient.Deformation
