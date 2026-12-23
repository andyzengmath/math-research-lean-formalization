import Hopf.AxisConnection
import Hopf.AxisAngular
import Hopf.Hessian
import Hopf.Center

/-!
# Exact curvature of the comparison plane

At the pair (b,b), the connection contributes the squared length of the
second normal, multiplied by r². The same term occurs with opposite sign
in the Hessian. The resulting sectional curvature gives a one-sided bound
on the minimum with no remainder.
-/

noncomputable section

namespace Hopf.Ambient

attribute [local irreducible] chartMetric gForm sec curve firstCoeff secondCoeff

namespace Axis

/-- Only the last Hessian entry of the curvature numerator can be nonzero. -/
theorem hessian (t r : ℝ) :
    let K := chartMetric t r point
    let D := fderiv ℝ (fderiv ℝ K) 0
    D U V V U = 0 ∧ D V U U V = 0 ∧ D U U V V = 0 ∧
      D V V U U = 2 * r^2 * (K 0 N N - t^3) := by
  let H := chartMetric t 0 point
  let K := chartMetric t r point
  obtain ⟨hvu, huv, hvv, F, hF, hF₀, huu⟩ := axis_angular_change t r
  obtain ⟨a, b, c, d⟩ := relative_second H K U V (chartMetric_smooth t 0 axis_unit)
    (chartMetric_smooth t r axis_unit) hvu huv hvv F hF huu
  obtain ⟨a₀, b₀, c₀, d₀⟩ := angular_second t point axis_unit axis_perp axis_perp
  refine ⟨a.trans a₀, b.trans b₀, c.trans c₀, ?_⟩
  change fderiv ℝ (fderiv ℝ K) 0 V V U U = 2 * r^2 * (chartMetric t r point 0 N N - t^3)
  rw [d, show fderiv ℝ (fderiv ℝ H) 0 V V U U = 0 from d₀, hF₀, origin_fixed t r]
  ring

theorem numerator {t : ℝ} (ha : Admissible t 0) (r : ℝ) :
    let K := chartMetric t r point
    curvNum (K 0) (fderiv ℝ (fderiv ℝ K) 0) (gamma K 0) U V = r^2 * t^3 := by
  obtain ⟨a, b, c, d⟩ := hessian t r
  simp only [curvNum, a, b, c, d, gamma_uv ha r, gamma_vv ha r, map_zero, map_smul,
    smul_apply, smul_eq_mul]
  ring

end Axis

/-- For every r the coordinate expression has the same exact value.
When the full metric is admissible this is a genuine sectional curvature. -/
theorem axis_section {t : ℝ} (ha : Admissible t 0) (r : ℝ) :
    sec t r axisFrame = (8/9) * r^2 * t^3 := by
  let K := chartMetric t r Axis.point
  rw [sec]
  change curvNum (K 0) (fderiv ℝ (fderiv ℝ K) 0) (gamma K 0) Axis.U Axis.V /
    areaSq (K 0) Axis.U Axis.V = _
  rw [Axis.numerator ha r, Axis.area]
  ring

theorem axis_curve {t : ℝ} (ha : Admissible t 0) :
    curve t axisFrame = fun r ↦ 16 * r^2 * t^3 := by
  funext r
  rw [curve_axis, axis_section ha]
  ring

/-- These are the actual first derivative and half the second derivative. -/
theorem axis_coefficients {t : ℝ} (ha : Admissible t 0) :
    firstCoeff t axisFrame = 0 ∧ secondCoeff t axisFrame = 16*t^3 := by
  have h : deriv (curve t axisFrame) = fun r ↦ 32 * r * t^3 := by
    rw [axis_curve ha]
    funext r
    have h₂ := (((hasDerivAt_id' r).pow 2).const_mul 16).mul_const (t^3)
    apply h₂.deriv.trans
    ring
  rw [firstCoeff, secondCoeff, h]
  have h₁ := ((hasDerivAt_id' (0 : ℝ)).const_mul 32).mul_const (t^3)
  rw [h₁.deriv]
  constructor <;> ring

theorem axis_center_bound (m : ℝ) (hm : 0 ≤ m) :
    ∃ δ : ℝ, 0 < δ ∧ CenterBound m δ axisFrame := by
  obtain ⟨δ, hd, h⟩ := admissible_box
  refine ⟨δ, hd, ?_⟩
  intro t ht he
  have ha := h t 0 ((abs_of_pos ht).trans_lt he) (by rwa [abs_zero])
  rw [(axis_coefficients ha).2, sub_self, abs_zero]
  positivity

/-- The upper bound holds on an entire common box, including both zero axes. -/
theorem exact_upper_minimum :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t r : ℝ, |t| < δ → |r| < δ →
      Admissible t r ∧ ∃ x, (∀ y, sec t r x ≤ sec t r y) ∧
        sec t r x ≤ (8/9) * r^2 * t^3 := by
  obtain ⟨δ, hd, h⟩ := admissible_box
  refine ⟨δ, hd, ?_⟩
  intro t r ht hr
  have ha := h t r ht hr
  obtain ⟨x, hx⟩ := sec_minimum ha
  exact ⟨ha, x, hx, (hx axisFrame).trans_eq (axis_section (h t 0 ht (by rwa [abs_zero])) r)⟩

/-- With the all-frame spatial estimate the minimum approaches the leading term from below. -/
theorem one_sided_of_spatial {a m δ : ℝ} (hc : Constants a m) (hd : 0 < δ)
    (hs : SpatialBounds a m δ) :
    ∃ ε c k : ℝ, 0 < ε ∧ 0 < c ∧ 0 < k ∧
      ∀ t r : ℝ, 0 < t → t < ε → 0 < |r| → |r| ≤ c*t^4 →
        Admissible t r ∧ (∀ y, 0 < sec t r y) ∧
        ∃ x, (∀ y, sec t r x ≤ sec t r y) ∧
          (8/9 - k*t)*r^2*t^3 ≤ sec t r x ∧ sec t r x ≤ (8/9)*r^2*t^3 := by
  obtain ⟨ε, c, k, he, hc', hk, h⟩ := theoremI_of_spatial hc hd hs
  obtain ⟨d, hd', hg⟩ := admissible_box
  refine ⟨min ε d, c, k, lt_min he hd', hc', hk, ?_⟩
  intro t r ht he' hr hr'
  obtain ⟨hε, ht'⟩ := lt_min_iff.mp he'
  obtain ⟨ha, hp, x, hx, hi⟩ := h t r ht hε hr hr'
  have h₀ := hg t 0 ((abs_of_pos ht).trans_lt ht') (by rwa [abs_zero])
  refine ⟨ha, hp, x, hx, ?_, (hx axisFrame).trans_eq (axis_section h₀ r)⟩
  linarith only [(abs_le.mp hi).1]

end Hopf.Ambient
