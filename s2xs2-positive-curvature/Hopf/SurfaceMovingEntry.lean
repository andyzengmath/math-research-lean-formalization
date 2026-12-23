import Hopf.SurfaceMetricRate

/-!
# First and second variations after applying the rotation
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Surface

attribute [local irreducible] g gForm baseForm perturb initial lieForm

variable {w : Param → Param}

theorem mixed_entry (t : ℝ) (x : Param) (hw : ContDiff ℝ ∞ w) (i j y : Param) :
    let N := fun z ↦ vert (w z)
    let A := lieForm t
    let c := crossEntry A N
    let F := innerL t N
    let n := N y
    entryRate t (moving x w) eU eV i j y =
      fderiv ℝ (perturb t) (belt y) n (d i belt y) (d j belt y) +
        2 * (i.1 * lowerL t (belt y) (d j belt y) n + j.1 * lowerL t (belt y) (d i belt y) n) -
        offset x y * (d i (c j) y + d j (c i) y - 2 * loweredShape A n i j y) -
        i.1 * (d j F y + c j y) - j.1 * (d i F y + c i y) := by
  have hs := (smooth_vert (hw.contDiffAt (x := y))).differentiableAt (by simp)
  have hl := (smooth_lie_at t (belt y)).differentiableAt (by simp)
  dsimp only
  rw [rate_formula t hw, field_U, pullRate_perturb,
    pullRate_eq hl (lie_symmetric t) hs, crossRate_eq t hs, crossRate_eq t hs,
    show eU.2 = 0 from rfl]
  ring

theorem turn_pullRate (t : ℝ) (x i j y : Param) :
    pullRate (lieForm t) (rotationSpeed x belt) i j y =
      -offset x y * pullRate (lieForm t) orbitBelt i j y -
        i.1 * crossEntry (lieForm t) orbitBelt j y -
        j.1 * crossEntry (lieForm t) orbitBelt i y := by
  have h := (smooth_belt_at y).differentiableAt (by simp)
  rw [pullRate, pullRate, crossEntry, crossEntry, d_rotationSpeed h,
    d_rotationSpeed h, d_orbit, d_orbit]
  simp only [rotationSpeed, orbitBelt, map_smul, smul_apply, smul_eq_mul, map_add, add_apply]
  rw [lie_symmetric t _ (d i belt y) (L (belt y))]
  ring

theorem turn_crossRate (t : ℝ) (x j y : Param) :
    crossRate t (rotationSpeed x belt) j y =
      -offset x y * crossEntry (lieForm t) orbitBelt j y -
        j.1 * innerL t orbitBelt y := by
  rw [← crossRate_orbit, crossRate, crossRate, innerL,
    d_rotationSpeed ((smooth_belt_at y).differentiableAt (by simp)), d_orbit]
  simp only [rotationSpeed, orbitBelt, ← generator_apply, map_smul, smul_apply, smul_eq_mul,
    map_add]
  ring

theorem turn_perturb (t : ℝ) (x i j y : Param) :
    pullRate (perturb t) (rotationSpeed x belt) i j y =
      -offset x y * pullRate (perturb t) orbitBelt i j y := by
  rw [pullRate_perturb, pullRate_perturb]
  simp only [rotationSpeed, orbitBelt, map_smul, smul_apply, smul_eq_mul]

/-- Half the second shear derivative before taking its angular curl. -/
theorem shear_entry (t : ℝ) (x : Param) (hw : ContDiff ℝ ∞ w) (i j y : Param) :
    let A := lieForm t
    let c := crossEntry A orbitBelt
    entryRate t (moving x w) eV eV i j y / 2 =
      offset x y ^ 2 / 2 * pullRate A orbitBelt i j y +
      offset x y * (i.1 * c j y + j.1 * c i y - pullRate (perturb t) orbitBelt i j y) +
      i.1 * j.1 * innerL t orbitBelt y + qTerm t (belt y) (d i belt y) (d j belt y) := by
  dsimp only
  rw [rate_formula t hw, field_V, turn_perturb, turn_pullRate, turn_crossRate, turn_crossRate,
    show eV.2 = 1 from rfl]
  ring

end Hopf.Ambient.Surface
