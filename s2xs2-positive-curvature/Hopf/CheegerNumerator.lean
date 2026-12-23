import Hopf.CheegerAreas
import Hopf.CheegerSection
import Hopf.CheegerSquares

/-!
# The curvature numerator and its three square terms

For F = 2 sec, the Gram determinant is positive. The vertical correction
is nonnegative and vanishes whenever all three area vectors vanish.
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Cheeger.Parametric

variable {t : ℝ}

attribute [local irreducible] centered lifted sphereMap horizontal metric

/-- Three horizontal areas with the physical angular normalization in (2.2). -/
def horizontalAreas (t : ℝ) (x : Frame ℝ) : ℝ :=
  let X := horizontal t x.p x.u
  let Y := horizontal t x.p x.v
  areas X Y + 1/(4*t) * crossSq X.2 Y.2

theorem curvature_formula (ht : 0 < t) (x : Frame ℝ) :
    curvatureNum t x.p x.u x.v = horizontalAreas t x + 3/4 * correction t x := by
  have h := oneill (submersion_data ht.le x.hp) (presentation ht x.hp)
    x.hp (radius_pos ht).ne' (sphereMap_center t x.p)
    (fun _ hw ↦ sphereMap_tangent t hw) x.u x.v
  dsimp only at h
  rw [sphereMap_center, lifted_center _ x.hu, lifted_center _ x.hv, radius_sq ht.le,
    stretch_areas ht.le, ← stretch_vertical, stretch_pair ht] at h
  rw [curvatureNum, h]
  simp only [horizontalAreas, correction, rotation, stretch]
  field_simp
  ring

theorem physical_areas (ht : 0 < t) (x : Frame ℝ) :
    let y := reference ht.le x
    horizontalAreas t x =
      dot (areaX y) (areaX y) + dot (areaY y) (areaY y) + 4*t^3 * dot (areaRot y) (areaRot y) := by
  obtain ⟨ha, hb, _⟩ := areas_reference ht.le x
  dsimp only [horizontalAreas]
  rw [angular_area ht.le]
  simp only [areas, crossSq, ha, hb]
  field_simp
  ring

private theorem raw_nonneg (ht : 0 < t) (x : Frame ℝ) : 0 ≤ horizontalAreas t x := by
  rw [physical_areas ht]
  exact add_nonneg (add_nonneg (dot_self_nonneg _) (dot_self_nonneg _))
    (mul_nonneg (by positivity) (dot_self_nonneg _))

private theorem raw_zero (ht : 0 < t) (x : Frame ℝ) :
    horizontalAreas t x = 0 ↔ OnTorus x := by
  let X := horizontal t x.p x.u
  let Y := horizontal t x.p x.v
  have hn (u v : Vec) : 0 ≤ crossSq u v := dot_self_nonneg _
  have h : 0 < 1 / (4*t) := by positivity
  rw [← horizontal_zero ht x]
  change (crossSq X.1.1 Y.1.1 + crossSq X.1.2 Y.1.2) + _ * crossSq X.2 Y.2 = 0 ↔ _
  rw [add_eq_zero_iff_of_nonneg (add_nonneg (hn _ _) (hn _ _)) (mul_nonneg h.le (hn _ _)),
    add_eq_zero_iff_of_nonneg (hn _ _) (hn _ _), mul_eq_zero, or_iff_right h.ne',
    and_assoc]
  simp only [crossSq, dot_zero_iff, zeroCross, X, Y]

theorem curvature_nonneg (ht : 0 < t) (x : Frame ℝ) : 0 ≤ F t x := by
  rw [F, sectional, value, curvature_formula ht]
  exact mul_nonneg (by norm_num) (div_nonneg
    (add_nonneg (raw_nonneg ht x) (mul_nonneg (by norm_num) (correction_nonneg ht x)))
    (area_pos ht.le x).le)

theorem curvature_zero_iff (ht : 0 < t) (x : Frame ℝ) : F t x = 0 ↔ OnTorus x := by
  rw [F, sectional, value, curvature_formula ht, mul_eq_zero,
    or_iff_right (by norm_num : 2 ≠ (0 : ℝ)),
    div_eq_zero_iff, or_iff_left (area_pos ht.le x).ne',
    add_eq_zero_iff_of_nonneg (raw_nonneg ht x)
      (mul_nonneg (by norm_num) (correction_nonneg ht x)), raw_zero ht]
  exact and_iff_left_of_imp fun h ↦ by rw [zero_correction ht h, mul_zero]

theorem reference_lower (ht : 0 < t) (x : Frame ℝ) :
    min 1 (4*t^3) * areaNormSq (areaTriple (reference ht.le x)) ≤
      curvatureNum t x.p x.u x.v := by
  rw [curvature_formula ht, physical_areas ht]
  apply le_add_of_le_of_nonneg _ (mul_nonneg (by norm_num) (correction_nonneg ht x))
  rw [areaNormSq, mul_add]
  exact add_le_add
    (mul_le_of_le_one_left (add_nonneg (dot_self_nonneg _) (dot_self_nonneg _)) (min_le_left _ _))
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (dot_self_nonneg _))

end Hopf.Ambient.Cheeger.Parametric
