import Hopf.CoeffBackLift
import Hopf.CheegerNumerator

/-! Horizontal area vectors in the difference, sum and axial directions. -/

noncomputable section
open scoped ContDiff
namespace Hopf.Ambient.Reduction.Auxiliary
open Cheeger Deformation Slope
open Cheeger.Parametric

namespace CoeffBack

def parts (z : Anchor) (a b r : ℝ) : Vec :=
  a • (z.1.1 - z.1.2) + b • (z.1.1 + z.1.2) + r • z.2

def area₁ (x : Frame ℝ) : Vec :=
  cross (Parametric.horizontal 1 x.p x.u).1.1 (Parametric.horizontal 1 x.p x.v).1.1

def area₂ (x : Frame ℝ) : Vec :=
  cross (Parametric.horizontal 1 x.p x.u).1.2 (Parametric.horizontal 1 x.p x.v).1.2

def area₃ (x : Frame ℝ) : Vec :=
  cross (Parametric.horizontal 1 x.p x.u).2 (Parametric.horizontal 1 x.p x.v).2

private theorem back {m x : Vec} (hm : dot m m = 1) (hx : dot m x = 0) :
    cross (cross m x) m = x := by
  have h : cross (cross m x) m = dot m m • x - dot m x • m := by
    ext <;> simp [cross, dot] <;> ring
  simp only [h, hm, hx, one_smul, zero_smul, sub_zero]

private theorem sphere_cross {m x : Vec} (hm : dot m m = 1) (hx : dot m x = 0)
    (u v a b : ℝ) :
    cross (u • cross m x + a • m) (v • cross m x + b • m) = (u*b-a*v) • x := by
  have pair (X : Vec) :
      cross (u • X + a • m) (v • X + b • m) = (u*b-a*v) • cross X m := by
    ext <;> simp [cross] <;> ring
  rw [pair, back hm hx]

private theorem sphere_moment {m x : Vec} (hx : dot x x = 1) (ha : dot m x = 0)
    (u a : ℝ) : cross x (u • cross m x + a • m) = u • m - a • cross m x := by
  have h : cross x (u • cross m x + a • m) =
      u • (dot x x • m - dot m x • x) - a • cross m x := by
    ext <;> simp [cross, dot] <;> ring
  simp only [h, hx, ha, one_smul, zero_smul, sub_zero]

private theorem total_moment {z : Anchor} (hz : z ∈ anchors) (u v a b : ℝ) :
    orbitAdj z.1 (column z u v a b) =
      (u+v) • z.2 - a • cross z.2 z.1.1 - b • cross z.2 z.1.2 := by
  change cross z.1.1 (u • cross z.2 z.1.1 + a • z.2) +
    cross z.1.2 (v • cross z.2 z.1.2 + b • z.2) = _
  rw [sphere_moment hz.1.1 hz.2.2.1, sphere_moment hz.1.2 hz.2.2.2, add_smul]
  abel

private theorem rot_cross (m X Y : Vec) (A B G H : ℝ) :
    cross (-(A+G) • X - (G-A) • Y) ((2/3:ℝ) • m - (B+H) • X - (B-H) • Y) =
      (-2*A/3) • (cross X m - cross Y m) + (-2*G/3) • (cross X m + cross Y m) +
        (2*(A*B-G*H)) • cross X Y := by
  ext <;> simp [cross] <;> ring

theorem graph_areas {z : Anchor} (hz : z ∈ anchors) {x : Frame ℝ} (hp : x.p = z.1)
    (A B G H : ℝ) (hu : primal 1 z.1 x.u = column z (-1) 1 (A+G) (G-A))
    (hv : primal 1 z.1 x.v = column z (1/3) (1/3) (B+H) (B-H)) :
    let h := A/3+B
    let k := G/3+H
    let r := 2*(A*B-G*H)*dot z.2 (cross z.1.1 z.1.2)
    area₁ x = (-h-k) • z.1.1 ∧ area₂ x = (h-k) • z.1.2 ∧
      area₃ x = parts z (-2*A/3) (-2*G/3) r := by
  dsimp only
  simp only [area₁, area₂, area₃, Parametric.horizontal, hp, hu, hv, one_smul]
  refine ⟨?_, ?_, ?_⟩
  · exact (sphere_cross hz.2.1 hz.2.2.1 (-1) (1/3) (A+G) (B+H)).trans
      (congrArg (fun s : ℝ ↦ s • z.1.1) (by ring))
  · exact (sphere_cross hz.2.1 hz.2.2.2 1 (1/3) (G-A) (B-H)).trans
      (congrArg (fun s : ℝ ↦ s • z.1.2) (by ring))
  · have axis (m x y : Vec) : cross (cross m x) (cross m y) = dot m (cross x y) • m := by
      ext <;> simp [cross, dot] <;> ring
    rw [total_moment hz, total_moment hz, show (-1:ℝ)+1=0 by norm_num,
      show (1/3:ℝ)+1/3=2/3 by norm_num, zero_smul, zero_sub, ← neg_smul, rot_cross,
      back hz.2.1 hz.2.2.1, back hz.2.1 hz.2.2.2, axis, smul_smul]
    rfl

end CoeffBack
end Hopf.Ambient.Reduction.Auxiliary
