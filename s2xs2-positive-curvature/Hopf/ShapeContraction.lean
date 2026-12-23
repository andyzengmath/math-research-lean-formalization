import Hopf.ChartShape
import Hopf.ShapeValues
import Hopf.QuarticFactor
import Hopf.NormalInverse
import Hopf.Profile

/-!
# The fourth coefficient before varying the plane

The antipodal map negates the cosine and reverses the second normal
component. The mixed term between the two labels cancels on contraction
with the background inverse metric.
-/

noncomputable section
namespace Hopf.Ambient.Deformation

attribute [local irreducible] chartMetric angularGamma timeBlock shape

private theorem signed_data {p : E} {m : V3 ℝ} (hp : unitSphereProduct p)
    (hx : dot m p.1 = 0) (hy : dot m p.2 = 0) :
    unitSphereProduct (iota p) ∧ dot m (iota p).1 = 0 ∧ dot m (iota p).2 = 0 ∧
      dot (iota p).1 (iota p).2 = -dot p.1 p.2 ∧
      iota (torusU p m) = torusU (iota p) m ∧ iota (torusV p m) = torusV (iota p) m := by
  have h : dot (iota p).2 (iota p).2 = 1 := by
    have k := hp.2
    dsimp [iota, scale3, dot] at k ⊢
    linarith
  refine ⟨⟨hp.1, h⟩, hx, ?_, ?_, ?_, ?_⟩
  · simp [iota, dot_scale_right, hy]
  · simp [iota, dot_scale_right]
  · ext <;> simp [iota, torusU, zero3, scale3]
  · ext <;> simp [iota, torusV, cross, scale3] <;> ring

private theorem projected_heights {p : E} {m : V3 ℝ} (hx : dot m p.1 = 0)
    (hy : dot m p.2 = 0) (w : E) :
    dot m (proj p w).1 = dot m w.1 ∧ dot m (proj p w).2 = dot m w.2 ∧
    dot m (iota (proj p w)).1 = dot m w.1 ∧ dot m (iota (proj p w)).2 = -dot m w.2 := by
  have e (x v : V3 ℝ) (h : dot m x = 0) : dot m (v - dot x v • x) = dot m v := by
    have eq : dot m (v - dot x v • x) = dot m v - dot x v * dot m x := by
      simp [dot]
      ring
    rw [eq, h, mul_zero, sub_zero]
  have a : dot m (proj p w).1 = dot m w.1 := e p.1 w.1 hx
  have b : dot m (proj p w).2 = dot m w.2 := e p.2 w.2 hy
  exact ⟨a, b, a, by simp [iota, dot_scale_right, b]⟩

theorem normal_columns {p : E} {m : V3 ℝ} (hp : unitSphereProduct p)
    (hm : dot m m = 1) (hx : dot m p.1 = 0) (hy : dot m p.2 = 0) :
    let G := chartMetric 0 0 p 0
    let W := angularGamma 0 p
    let U := torusU p m
    let V := torusV p m
    let C := dot p.1 p.2
    let μ := dot eA m
    let ν := dot eB m
    (∀ w, G (W U U) w = (μ*shapeA C + ν*shapeA (-C)) * dot m w.1 +
      (μ*shapeB C - ν*shapeB (-C)) * dot m w.2) ∧
    (∀ w, G (W U V) w = (μ*shapeY C + ν*shapeY (-C)) * dot m w.1 +
      (-μ*shapeY C + ν*shapeY (-C)) * dot m w.2) ∧
    (∀ w, G (W V V) w = (-μ*shapeB C - ν*shapeB (-C)) * dot m w.1 +
      (-μ*shapeA C + ν*shapeA (-C)) * dot m w.2) := by
  have hu : tangentAt p (torusU p m) := (torusFrame p m hp hm hx hy).hu
  have hv : tangentAt p (torusV p m) := (torusFrame p m hp hm hx hy).hv
  obtain ⟨hp', hx', hy', hc, hu', hv'⟩ := signed_data hp hx hy
  dsimp only
  refine ⟨fun w ↦ ?_, fun w ↦ ?_, fun w ↦ ?_⟩
  all_goals
    obtain ⟨r, s, r', s'⟩ := projected_heights hx hy w
    obtain ⟨a, b, c⟩ := shape_values eA hp hm hx hy (proj p w)
    obtain ⟨a', b', c'⟩ := shape_values eB hp' hm hx' hy' (iota (proj p w))
    simp only [angularGamma_lower admissible_zero hp, block_lower hp, proj_eq hu, proj_eq hv,
      hu', hv', a, b, c, a', b', c', r, s, r', s', hc]
    ring

private theorem scalar_contraction (C μ ν : ℝ) :
    let a := μ*shapeA C + ν*shapeA (-C)
    let b := μ*shapeB C - ν*shapeB (-C)
    let d := μ*shapeY C + ν*shapeY (-C)
    let e := -μ*shapeY C + ν*shapeY (-C)
    let f := -μ*shapeB C - ν*shapeB (-C)
    let g := -μ*shapeA C + ν*shapeA (-C)
    μ^2 * intrinsic C + ν^2 * intrinsic (-C) + (d*d + e*e + C/3 * (d*e + e*d)) -
      (a*f + b*g + C/3 * (a*g + b*f)) = (μ^2*Profile.t0 C + ν^2*Profile.t0 (-C))/4 := by
  simp only [intrinsic, shapeA, shapeB, shapeY, Profile.t0]
  ring

theorem numeratorFactor_zero {z : Anchor} (hz : z ∈ anchors) :
    let C := dot z.1.1 z.1.2
    numeratorFactor 0 z = ((dot eA z.2)^2*Profile.t0 C + (dot eB z.2)^2*Profile.t0 (-C))/4 := by
  obtain ⟨a, b, c⟩ := normal_columns hz.1 hz.2.1 hz.2.2.1 hz.2.2.2
  have h := normal_pairing hz.1 hz.2.1 hz.2.2.1 hz.2.2.2 b b
  have k := normal_pairing hz.1 hz.2.1 hz.2.2.1 hz.2.2.2 a c
  simp only [numeratorFactor, angularTerm, h, k]
  exact scalar_contraction _ _ _

/-- The fourth coefficient of 18 times sectional curvature at the original plane. -/
def fixedCoefficient (z : Anchor) : ℝ :=
  let C := dot z.1.1 z.1.2
  4 * ((dot eA z.2)^2*Profile.t0 C + (dot eB z.2)^2*Profile.t0 (-C))

theorem fixedFactor_zero {z : Anchor} (hz : z ∈ anchors) :
    fixedFactor 0 z = fixedCoefficient z := by
  rw [fixedFactor, numeratorFactor_zero hz, torusArea_zero hz]
  simp only [fixedCoefficient]
  ring

end Hopf.Ambient.Deformation
