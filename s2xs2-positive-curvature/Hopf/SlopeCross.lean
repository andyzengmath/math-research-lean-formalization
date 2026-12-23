import Hopf.SlopeCoordinates

/-!
# The three lifted areas of a graph over the angular plane

The sphere areas depend linearly on the slopes. In the rotation area
the quadratic term is parallel to the common axis.
-/

noncomputable section
namespace Hopf.Ambient.Slope
open Cheeger Deformation

private theorem back {m x : Vec} (hm : dot m m = 1) (hx : dot m x = 0) :
    cross (cross m x) m = x := by
  have h : cross (cross m x) m = dot m m • x - dot m x • m := by
    ext <;> simp [cross, dot] <;> ring
  simp only [h, hm, hx, one_smul, zero_smul, sub_zero]

private theorem sphere_cross {m x : Vec} (hm : dot m m = 1) (hx : dot m x = 0)
    (u v a b : ℝ) :
    cross (u • cross m x + a • m) (v • cross m x + b • m) = (u*b - a*v) • x := by
  have pair (X : Vec) :
      cross (u • X + a • m) (v • X + b • m) = (u*b - a*v) • cross X m := by
    ext <;> simp [cross] <;> ring
  rw [pair, back hm hx]

private theorem sphere_moment {m x : Vec} (hx : dot x x = 1) (ha : dot m x = 0)
    (u a : ℝ) :
    cross x (u • cross m x + a • m) = u • m - a • cross m x := by
  have h : cross x (u • cross m x + a • m) =
      u • (dot x x • m - dot m x • x) - a • cross m x := by
    ext <;> simp [cross, dot] <;> ring
  simp only [h, hx, ha, one_smul, zero_smul, sub_zero]

private theorem total_moment {z : Anchor} (hz : z ∈ anchors) (u v a b : ℝ) :
    orbitAdj z.1 (torusVector z.1 z.2 u v + axial z.2 a b) =
      (u+v) • z.2 - a • cross z.2 z.1.1 - b • cross z.2 z.1.2 := by
  change cross z.1.1 (u • cross z.2 z.1.1 + a • z.2) +
    cross z.1.2 (v • cross z.2 z.1.2 + b • z.2) = _
  rw [sphere_moment hz.1.1 hz.2.2.1, sphere_moment hz.1.2 hz.2.2.2, add_smul]
  abel

private theorem rot_cross (m X Y : Vec) (A B G H : ℝ) :
    (1/4 : ℝ) • cross (-(A+G) • X - (G-A) • Y)
      (m - (B+H) • X - (B-H) • Y) =
      (-A/4) • (cross X m - cross Y m) + (-G/4) • (cross X m + cross Y m) +
        ((A*B-G*H)/2) • cross X Y := by
  ext <;> simp [cross] <;> ring

private theorem rotation_cross {z : Anchor} (hz : z ∈ anchors) (A B G H : ℝ) :
    (1/4 : ℝ) • cross (orbitAdj z.1 (dColumn z A G)) (orbitAdj z.1 (horizE z B H)) =
      rotationArea z.1 z.2 A G ((A*B-G*H)/2 * dot z.2 (cross z.1.1 z.1.2)) := by
  have h (m x y : Vec) : cross (cross m x) (cross m y) = dot m (cross x y) • m := by
    ext <;> simp [cross, dot] <;> ring
  rw [dColumn, horizE, total_moment hz, total_moment hz,
    show (-1 : ℝ)+1 = 0 by norm_num, show (1/2 : ℝ)+1/2 = 1 by norm_num,
    zero_smul, one_smul, zero_sub, ← neg_smul, rot_cross,
    back hz.2.1 hz.2.2.1, back hz.2.1 hz.2.2.2, h, smul_smul]
  rfl

theorem lift_areas {z : Anchor} (hz : z ∈ anchors) {x : Frame ℝ} (hp : x.p = z.1)
    (A B G H : ℝ) (hu : (lift z.1 x.u).1 = dColumn z A G)
    (hv : (lift z.1 x.v).1 = horizE z B H) :
    let h := A/2 + B
    let k := G/2 + H
    let S := dot z.2 (cross z.1.1 z.1.2)
    areaX x = (-h-k) • z.1.1 ∧ areaY x = (h-k) • z.1.2 ∧
      areaRot x = rotationArea z.1 z.2 A G ((A*B-G*H)/2 * S) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [areaX, hp, hu, hv]
    exact (sphere_cross hz.2.1 hz.2.2.1 (-1) (1/2) (A+G) (B+H)).trans
      (congrArg (fun s : ℝ ↦ s • z.1.1) (by ring))
  · rw [areaY, hp, hu, hv]
    exact (sphere_cross hz.2.1 hz.2.2.2 1 (1/2) (G-A) (B-H)).trans
      (congrArg (fun s : ℝ ↦ s • z.1.2) (by ring))
  · have e (u v : Vec) : cross u v = (1/4 : ℝ) • cross ((2 : ℝ) • u) ((2 : ℝ) • v) := by
      ext <;> simp [cross] <;> ring
    rw [areaRot, hp, e, ← lift_moment hz.1, ← lift_moment hz.1, hu, hv, rotation_cross hz]

end Hopf.Ambient.Slope
