import Hopf.LatitudeChange
import Hopf.Sheared

/-!
# Sectional curvature under the longitude shear
-/

noncomputable section

namespace Hopf.Ambient.Latitude
open Surface
open Normal (Space Motion side point)

private theorem sphere_rotation (u z : ℝ) (hz : Real.cos z ≠ 0) :
    cross eB (Real.cos z * Real.cos u, Real.cos z * Real.sin u, Real.sin z) =
      sphereVelocity u z (-Real.sin u * (Real.sin z / Real.cos z)) (-Real.cos u) := by
  have h : Real.cos z * (-Real.sin u * (Real.sin z / Real.cos z)) =
      -Real.sin u * Real.sin z := by field_simp
  ext <;> dsimp only [cross, eB, sphereVelocity]
  · rw [h]
    linear_combination -Real.sin z * Real.sin_sq_add_cos_sq u
  · rw [h]
    ring
  · ring

/-- Coordinates of the ambient rotation about the second axis at a nonpolar point. -/
theorem L_chart (y : Space) (hn : Nonpolar y) :
    L (chart y) = d (drift y.1 y.2, rotationField .first y.1) chart y := by
  rw [chart_velocity]
  exact Prod.ext (sphere_rotation _ _ hn.1) (sphere_rotation _ _ hn.2)

private theorem point_pair (x : Param) (v : Motion) : point x v = (x, v.1) := by
  simp [point, Normal.hor, Normal.ver]

private theorem point_normalize (x : Param) (v : Motion) (r : ℝ) :
    point x (normalize x v r) = point x v := rfl

private theorem side_pair (v : Motion) (i : Param) : side v i = (i, Normal.incline v i) := by
  simp [side, Normal.hor, Normal.ver]

/-- Only the first longitude contributes to the shear one-form. -/
theorem lam_column (x : Param) (v : Motion) (i : Param) :
    lam (chart (point x v)) (column x v i) = Real.cos v.1.1 ^ 2 * i.1 := by
  rw [column, chart_velocity, point_pair, side_pair]
  simp only [lam, chart, latitude, cross, dot, eC, sphereVelocity]
  linear_combination Real.cos v.1.1 ^ 2 * i.1 * Real.sin_sq_add_cos_sq x.1

private theorem side_change (r : ℝ) (x : Param) (v : Motion) (hd : factor x v.1 r ≠ 0) :
    side v eU - weight v.1 r • (drift x v.1, rotationField .first x) =
      factor x v.1 r • side (normalize x v r) eU -
        (weight v.1 r * (drift x v.1).2) • side (normalize x v r) eV := by
  simp only [side_pair, Normal.incline, Normal.combine_u, Normal.combine_v]
  apply Prod.ext
  · change eU - _ • drift x v.1 = _ • eU - _ • eV
    ext <;> simp [eU, eV, factor]
  · change v.2.1 - weight v.1 r • rotationField .first x =
        factor x v.1 r • ((factor x v.1 r)⁻¹ • _) - _ • v.2.2
    rw [smul_smul, mul_inv_cancel₀ hd, one_smul]
    exact (add_sub_cancel_right _ _).symm

/-- The first sheared column in the normalized graph basis. -/
theorem shear_column_u (r : ℝ) (x : Param) (v : Motion)
    (hn : Nonpolar (point x v)) (hd : factor x v.1 r ≠ 0) :
    shear (chart (point x v)) r (column x v eU) =
      factor x v.1 r • column x (normalize x v r) eU -
        (weight v.1 r * (drift x v.1).2) • column x (normalize x v r) eV := by
  have hL : L (chart (point x v)) =
      d (drift x v.1, rotationField .first x) chart (point x v) := by
    simpa only [point_pair] using L_chart (point x v) hn
  change column x v eU - (r * lam _ _) • L _ = _
  rw [lam_column, show eU.1 = 1 from rfl, mul_one, hL]
  have h := congrArg (fderiv ℝ chart (point x v)) (side_change r x v hd)
  simpa only [column, d, point_normalize, weight, map_sub, map_smul] using h

/-- The second sheared column is unchanged by normalization. -/
theorem shear_column_v (r : ℝ) (x : Param) (v : Motion) :
    shear (chart (point x v)) r (column x v eV) = column x (normalize x v r) eV := by
  change column x v eV - (r * lam _ _) • L _ = _
  rw [lam_column, show eV.1 = 0 from rfl, mul_zero, mul_zero, zero_smul, sub_zero]
  simp only [column, side_pair, Normal.incline, Normal.combine_v]
  rfl

theorem shear_section (t r : ℝ) (x : Param) (v : Motion)
    (hn : Nonpolar (point x v)) (hd : factor x v.1 r ≠ 0) :
    sheared t r (chart (point x v), column x v eU, column x v eV) =
      18 * sectionValue t r (chart (point x (normalize x v r)))
        (column x (normalize x v r) eU) (column x (normalize x v r) eV) := by
  unfold sheared
  dsimp only
  rw [shear_column_u r x v hn hd, shear_column_v]
  rw [point_normalize]
  apply congrArg (fun c : ℝ ↦ 18 * c)
  simpa only [neg_smul, ← sub_eq_add_neg, zero_smul, one_smul, zero_add] using
    sectionValue_basis t r (unit (point x v)) (column x (normalize x v r) eU)
      (column x (normalize x v r) eV) (factor x v.1 r) (-(weight v.1 r * (drift x v.1).2))
      0 1 (by simpa using hd)

end Hopf.Ambient.Latitude
