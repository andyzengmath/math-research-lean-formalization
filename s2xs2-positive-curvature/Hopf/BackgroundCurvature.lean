import Hopf.FlatPlane
import Hopf.LiftNormal

/-!
# Nonnegative sectional curvature of the background

The vertical equation gives the square of the skew part using the same
three-dimensional inverse as the metric. Thus the sectional curvature has
a formula in the three cross products alone, with no metric derivatives.
-/

noncomputable section
namespace Hopf.Ambient.Cheeger

attribute [local irreducible] chartMetric gForm field position

theorem vertical_solve {p : E} (hp : unitSphereProduct p) (w a : Vec) :
    pair (vertical p (solve3 p w)) (vertical p a) = dot w a := by
  let b := solve3 p w
  have h : w - orbitAdj p (orbit p b) = (2 : ℝ) • b := solve3_spec p hp w
  have hsub (x y : Vec) : dot a (x-y) = dot a x - dot a y := by simp [dot]; ring
  have hneg (x : E) : dot a (orbitAdj p (-x)) = -dot a (orbitAdj p x) := by
    simp [dot, orbitAdj, add3, cross]
    ring
  have he := congrArg (dot a) h
  rw [hsub] at he
  change _ = dot a (scale3 2 b) at he
  rw [dot_scale_right] at he
  rw [pair_vertical]
  change 2 * dot b a - dot a (orbitAdj p (-(orbit p b))) = dot w a
  rw [hneg, dot_comm b, dot_comm w]
  linarith only [he]

theorem solve_nonneg {p : E} (hp : unitSphereProduct p) (w : Vec) :
    0 ≤ dot w (solve3 p w) := by
  rw [← vertical_solve hp]
  exact pair_nonneg _

theorem energy_lower {p : E} (hp : unitSphereProduct p) (a b c : Vec) :
    dot a a + dot b b + 1/2 * dot c c ≤ energy p a b c := by
  unfold energy
  exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (solve_nonneg hp _))

theorem energy_nonneg {p : E} (hp : unitSphereProduct p) (a b c : Vec) :
    0 ≤ energy p a b c := by
  apply le_trans _ (energy_lower hp a b c)
  linarith only [dot_self_nonneg a, dot_self_nonneg b, dot_self_nonneg c]

theorem energy_zero_iff {p : E} (hp : unitSphereProduct p) (a b c : Vec) :
    energy p a b c = 0 ↔ a = 0 ∧ b = 0 ∧ c = 0 := by
  constructor
  · intro h
    have e := (energy_lower hp a b c).trans_eq h
    rw [← dot_zero_iff a, ← dot_zero_iff b, ← dot_zero_iff c]
    refine ⟨?_, ?_, ?_⟩ <;>
      linarith only [e, dot_self_nonneg a, dot_self_nonneg b, dot_self_nonneg c]
  · rintro ⟨rfl, rfl, rfl⟩
    simp [energy, dot]

/-- Evaluate the vertical square by testing against the inverse inertia operator. -/
theorem curl_square {p : E} (hp : unitSphereProduct p) (u v : E) :
    let w := defect (field p u 0) (field p v 0)
    let T := vertical p (curl p u v)
    pair T T = 4 * dot w (solve3 p w) := by
  let w := defect (field p u 0) (field p v 0)
  have h := vertical_solve hp w (curl p u v)
  rw [pair_symm, curl_pairing hp] at h
  dsimp only
  rw [curl_pairing hp]
  dsimp only [w] at h
  linarith only [h]

def areaX (x : Frame ℝ) : Vec := cross (lift x.p x.u).1.1 (lift x.p x.v).1.1

def areaY (x : Frame ℝ) : Vec := cross (lift x.p x.u).1.2 (lift x.p x.v).1.2

def areaRot (x : Frame ℝ) : Vec := cross (lift x.p x.u).2 (lift x.p x.v).2

def weight (x : Frame ℝ) : ℝ := 3/2 / areaSq (chartMetric 0 0 x.p 0) x.u x.v

theorem weight_pos (x : Frame ℝ) : 0 < weight x :=
  div_pos (by norm_num) (frame_area_pos admissible_zero x)

theorem numerator_background (x : Frame ℝ) :
    numerator x.p x.u x.v = 3/2 * energy x.p (areaX x) (areaY x) (areaRot x) := by
  rw [lift_curvature x.hp, curl_square x.hp, field_center x.hu, field_center x.hv]
  have eq : defect (lift x.p x.u) (lift x.p x.v) = areaX x + areaY x + areaRot x := rfl
  rw [eq]
  simp only [energy, areas, areaX, areaY, areaRot, crossSq]
  ring

/-- The actual coordinate curvature on every independent tangent frame. -/
theorem background_formula (x : Frame ℝ) :
    sec 0 0 x = weight x * energy x.p (areaX x) (areaY x) (areaRot x) := by
  change numerator x.p x.u x.v / areaSq (chartMetric 0 0 x.p 0) x.u x.v = _
  rw [numerator_background, weight]
  ring

theorem background_nonneg (x : Frame ℝ) : 0 ≤ sec 0 0 x := by
  rw [background_formula]
  exact mul_nonneg (weight_pos x).le (energy_nonneg x.hp _ _ _)

theorem background_zero_iff_cross (x : Frame ℝ) :
    sec 0 0 x = 0 ↔ zeroCross (lift x.p x.u) (lift x.p x.v) := by
  rw [background_formula, mul_eq_zero, or_iff_right (weight_pos x).ne', energy_zero_iff x.hp]
  rfl

end Hopf.Ambient.Cheeger
