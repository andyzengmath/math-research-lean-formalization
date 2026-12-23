import Hopf.Parity
import Hopf.AngleDerivatives

/-!
# The zero and linear terms on the equator

The connection maps two angular vectors to a fixed tangent vector. Its
pairings with both angular generators vanish, so positivity forces the
vector to vanish. The four remaining Hessian entries vanish by the
explicit angular parametrization.
-/

noncomputable section

namespace Hopf.Ambient

attribute [local irreducible] chartMetric gForm

private theorem mirror_angular {p u : E} (h : u = Eu p ∨ u = Ev p) : mirror u = u := by
  rcases h with rfl | rfl
  · exact mirror_Eu p
  · exact mirror_Ev p

theorem equator_gamma {t : ℝ} (ha : Admissible t 0) (p : E) (hp : unitSphereProduct p)
    (hs : zs p = 0) (ht : zt p = 0) (u v : E)
    (hu : u = Eu p ∨ u = Ev p) (hv : v = Eu p ∨ v = Ev p) :
    gamma (chartMetric t 0 p) 0 u v = 0 := by
  let H := chartMetric t 0 p
  let W := gamma H 0 u v
  have pos : Positive (H 0) := @chartMetric_positive t 0 ha p hp
  have pull : ∀ z a b, H (mirror z) (mirror a) (mirror b) = H z a b := by
    intro z a b
    have eq := chartMetric_mirror t 0 p hp z a b
    rwa [neg_zero, (mirror_fixed_iff p).mpr ⟨hs, ht⟩] at eq
  have smooth := chartMetric_smooth t 0 hp
  have fixed : mirror W = W := by
    have e := gamma_linear_pullback mirror pull smooth smooth mirror_involutive pos.invertible u v
    rw [mirror_angular hu, mirror_angular hv] at e
    exact e.symm
  have tangent : tangentAt p W :=
    chart_christoffel_tangent t 0 hp 0 u v pos.invertible
  obtain ⟨a, b, hw⟩ := fixed_angular p hp hs ht W tangent fixed
  have orth (w : E) (hw : w = Eu p ∨ w = Ev p) : H 0 W w = 0 := by
    change H 0 (christoffel (H 0) (fderiv ℝ H 0) u v) w = _
    rw [christoffel_lower pos.invertible, lower_apply]
    simp only [H, angular_first t p hp hs ht u v w hu hv hw,
      angular_first t p hp hs ht v u w hv hu hw, angular_first t p hp hs ht w u v hw hu hv]
    norm_num
  change W = 0
  by_contra hn
  apply (pos W hn).ne'
  calc
    H 0 W W = H 0 W (a • Eu p + b • Ev p) := congrArg (H 0 W) hw
    _ = 0 := by
      rw [map_add, map_smul, map_smul, orth _ (.inl rfl), orth _ (.inr rfl)]
      simp

/-- The actual sectional curvature at the tangent plane of the distinguished torus. -/
theorem equator_zero {t : ℝ} (ha : Admissible t 0) (p : E) (hp : unitSphereProduct p)
    (hs : zs p = 0) (ht : zt p = 0) : sec t 0 (equatorFrame p hp hs ht) = 0 := by
  let H := chartMetric t 0 p
  let u := Eu p
  let v := Ev p
  change curvNum (H 0) (fderiv ℝ (fderiv ℝ H) 0) (gamma H 0) u v / areaSq (H 0) u v = 0
  have h := equator_gamma ha p hp hs ht
  obtain ⟨a, b, c, d⟩ := angular_second t p hp hs ht
  simp only [H, u, v, curvNum, a, b, c, d, h _ _ (.inl rfl) (.inr rfl),
    h _ _ (.inl rfl) (.inl rfl), h _ _ (.inr rfl) (.inr rfl), map_zero]
  simp

theorem axis_unit : unitSphereProduct ((eB, eB) : E) := by
  norm_num [unitSphereProduct, dot, eB]

theorem axis_perp : dot (eC : V3 ℝ) eB = 0 := by norm_num [dot, eC, eB]

/-- At (b,b) the infinitesimal rotation about b vanishes. -/
def axisFrame : Frame ℝ := equatorFrame (eB, eB) axis_unit axis_perp axis_perp

theorem axis_rotation : L axisFrame.p = 0 := by
  change orbit (eB, eB) eB = (0 : E)
  ext <;> simp [orbit, cross, eB]

theorem axis_shear (r : ℝ) (u : E) : shear axisFrame.p r u = u := by
  change u - (r * lam axisFrame.p u) • L axisFrame.p = u
  rw [axis_rotation, smul_zero, sub_zero]

theorem curve_axis (t r : ℝ) : curve t axisFrame r = 18 * sec t r axisFrame := by
  simp only [curve, sheared, axis_shear, sec]

/-- Common time interval for the two exact equalities needed in the upper estimate. -/
theorem axis_zero_and_linear :
    ∃ d : ℝ, 0 < d ∧ ∀ t : ℝ, |t| < d →
      sec t 0 axisFrame = 0 ∧ firstCoeff t axisFrame = 0 := by
  obtain ⟨d, hd, ha⟩ := admissible_box
  refine ⟨d, hd, ?_⟩
  intro t small
  have h := fun r ↦ ha t r small
  exact ⟨equator_zero (h 0 (by rwa [abs_zero])) _ axis_unit axis_perp axis_perp,
    equator_firstCoeff hd h _ axis_unit axis_perp axis_perp⟩

end Hopf.Ambient
