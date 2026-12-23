import Hopf.TimeFactor
import Hopf.TorusFamily
import Hopf.TorusConnection
import Hopf.TorusHessian

/-!
# Exact fourth-order factor on every original torus plane

The angular Christoffel symbols start in degree two. After extracting
that power, the raising operation still uses the full first deformation.
-/

noncomputable section
open scoped ContDiff
namespace Hopf.Ambient.Deformation

attribute [local irreducible] chartMetric timeBlock sec

def angularGamma (t : ℝ) (p : E) : Connection :=
  christoffel (chartMetric t 0 p 0) (fderiv ℝ (timeBlock t p) 0)

def numeratorFactor (t : ℝ) (z : Anchor) : ℝ :=
  let G := chartMetric t 0 z.1 0
  let W := angularGamma t z.1
  let U := torusU z.1 z.2
  let V := torusV z.1 z.2
  angularTerm z.1 z.2 + G (W U V) (W U V) - G (W U U) (W V V)

def torusArea (t : ℝ) (z : Anchor) : ℝ :=
  areaSq (chartMetric t 0 z.1 0) (torusU z.1 z.2) (torusV z.1 z.2)

/-- Factor of the normalized curvature, 18 times the sectional curvature. -/
def fixedFactor (t : ℝ) (z : Anchor) : ℝ := 18 * numeratorFactor t z / torusArea t z

def angularFrame (z : Anchor) (hz : z ∈ anchors) : Frame ℝ :=
  torusFrame z.1 z.2 hz.1 hz.2.1 hz.2.2.1 hz.2.2.2

theorem angularGamma_lower {t : ℝ} (ht : Admissible t 0) {p : E} (hp : unitSphereProduct p)
    (u v : E) : chartMetric t 0 p 0 (angularGamma t p u v) =
      lower (fderiv ℝ (timeBlock t p) 0) u v :=
  christoffel_lower (chartMetric_positive ht hp).invertible _ _ _

theorem gamma_factor (t : ℝ) {p : E} {m : V3 ℝ}
    (hp : unitSphereProduct p) (hm : dot m m = 1) (hx : dot m p.1 = 0)
    (hy : dot m p.2 = 0) {u v : E}
    (hu : u = torusU p m ∨ u = torusV p m) (hv : v = torusU p m ∨ v = torusV p m) :
    gamma (chartMetric t 0 p) 0 u v = t^2 • angularGamma t p u v := by
  have h : lower (fderiv ℝ (chartMetric 0 0 p) 0) u v = 0 := by
    rw [← christoffel_lower (chartMetric_positive admissible_zero hp).invertible]
    change chartMetric 0 0 p 0 (gamma (chartMetric 0 0 p) 0 u v) = 0
    rw [torus_gamma p m hp hm hx hy u v hu hv, map_zero]
  rw [gamma, christoffel_apply, lower_time t hp, h, zero_add, map_smul]
  rfl

theorem numerator_factor (t : ℝ) {z : Anchor} (hz : z ∈ anchors) :
    let H := chartMetric t 0 z.1
    curvNum (H 0) (fderiv ℝ (fderiv ℝ H) 0) (gamma H 0)
      (torusU z.1 z.2) (torusV z.1 z.2) = t^4 * numeratorFactor t z := by
  obtain ⟨a, b, c, d⟩ := torus_hessian t hz.1 hz.2.1 hz.2.2.1 hz.2.2.2
  have g := @gamma_factor t z.1 z.2 hz.1 hz.2.1 hz.2.2.1 hz.2.2.2
  simp only [curvNum, a, b, c, d, g (.inl rfl) (.inl rfl), g (.inl rfl) (.inr rfl),
    g (.inr rfl) (.inr rfl), map_smul, smul_apply, smul_eq_mul, numeratorFactor]
  ring

theorem fixed_factor (t : ℝ) {z : Anchor} (hz : z ∈ anchors) :
    18 * sec t 0 (angularFrame z hz) = t^4 * fixedFactor t z := by
  let H := chartMetric t 0 z.1
  rw [sec]
  change 18 * (curvNum (H 0) (fderiv ℝ (fderiv ℝ H) 0) (gamma H 0)
    (torusU z.1 z.2) (torusV z.1 z.2) / torusArea t z) = _
  rw [numerator_factor t hz, fixedFactor]
  ring

theorem torusArea_pos {t : ℝ} (ht : Admissible t 0) {z : Anchor} (hz : z ∈ anchors) :
    0 < torusArea t z := frame_area_pos ht (angularFrame z hz)

theorem torusArea_zero {z : Anchor} (hz : z ∈ anchors) : torusArea 0 z = 9/8 := by
  have hu : tangentAt z.1 (torusU z.1 z.2) := (angularFrame z hz).hu
  have hv : tangentAt z.1 (torusV z.1 z.2) := (angularFrame z hz).hv
  obtain ⟨a, b, c⟩ := star_torus_entries z.1 z.2 hz.1 hz.2.1 hz.2.2.1 hz.2.2.2
  rw [torusArea, areaSq, chartMetric_at_center 0 0 hu hu,
    chartMetric_at_center 0 0 hv hv, chartMetric_at_center 0 0 hu hv,
    g_origin, g_origin, g_origin, a, b, c]
  norm_num

end Hopf.Ambient.Deformation
