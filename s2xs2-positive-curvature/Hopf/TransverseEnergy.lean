import Hopf.FlagDifferential

/-!
# Uniform control in area coordinates

The determinant of the restriction of the Cheeger background to an
orthonormal Euclidean pair is at most 9/4. This yields universal constants
for the curvature and the second variation measured by the lifted areas.
-/

noncomputable section
namespace Hopf.Ambient.Cheeger

attribute [local irreducible] chartMetric sec areaX areaY areaRot energy

def areaNormSq (z : Total) : ℝ := dot6 z.1 z.1 + dot z.2 z.2

private theorem star_unit_bound {p u : E} (hp : unitSphereProduct p) (hu : dot6 u u = 1) :
    0 ≤ star p u u ∧ star p u u ≤ 3/2 := by
  have h := solve_nonneg hp (orbitAdj p u)
  have he : star p u u =
      3/2 * (dot6 u u - dot (solve3 p (orbitAdj p u)) (orbitAdj p u)) := by
    rw [star, starOp, dot6_comm, dot6_scale_right, dot6_comm, dot6_sub_left, orbit_adjoint]
  constructor
  · rw [lift_metric hp]
    exact mul_nonneg (by norm_num) (pair_nonneg _)
  · rw [he, hu, dot_comm]
    linarith only [h]

theorem weight_lower {x : Frame ℝ} (ho : columns x ∈ normalFrames) : 2/3 ≤ weight x := by
  have a := star_unit_bound x.hp (u := x.u) ho.2.2.2.1
  have b := star_unit_bound x.hp (u := x.v) ho.2.2.2.2.2
  have g : areaSq (chartMetric 0 0 x.p 0) x.u x.v ≤ 9/4 := by
    rw [areaSq, chartMetric_at_center 0 0 x.hu x.hu, chartMetric_at_center 0 0 x.hv x.hv,
      chartMetric_at_center 0 0 x.hu x.hv, g_origin, g_origin, g_origin]
    linarith only [mul_le_mul a.2 b.2 b.1 (by norm_num), sq_nonneg (star x.p x.u x.v)]
  rw [weight, le_div_iff₀ (frame_area_pos admissible_zero x)]
  linarith only [g]

private theorem energy_controls {x : Frame ℝ} (ho : columns x ∈ normalFrames)
    (a b c : Vec) : areaNormSq ((a, b), c) ≤ 3 * (weight x * energy x.p a b c) := by
  have e := mul_le_mul_of_nonneg_right (weight_lower ho) (energy_nonneg x.hp a b c)
  simp only [areaNormSq, dot6]
  linarith only [e, energy_lower x.hp a b c, dot_self_nonneg a, dot_self_nonneg b]

/-- A lower bound for the actual background curvature, valid at every normalized frame. -/
theorem background_lower {x : Frame ℝ} (ho : columns x ∈ normalFrames) :
    areaNormSq (areaTriple x) ≤ 3 * sec 0 0 x := by
  rw [background_formula]
  exact energy_controls ho _ _ _

/-- Normalization is required only at the initial frame of the curve. -/
theorem second_lower {x : ℝ → Frame ℝ} (hx : FrameCurve x) (hz : OnTorus (x 0))
    (ho : columns (x 0) ∈ normalFrames) :
    2 * areaNormSq (areaSpeed x) ≤ 3 * deriv (deriv (fun s ↦ sec 0 0 (x s))) 0 := by
  rw [areaSpeed_components hx, (background_second hx hz).2]
  have e := energy_controls ho (deriv (fun s ↦ areaX (x s)) 0)
    (deriv (fun s ↦ areaY (x s)) 0) (deriv (fun s ↦ areaRot (x s)) 0)
  linarith only [e]

end Hopf.Ambient.Cheeger
