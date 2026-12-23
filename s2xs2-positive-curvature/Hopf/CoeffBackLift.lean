import Hopf.CoeffRay
import Hopf.SlopeNumerator

/-! Horizontal components of the four-slope frame for Cheeger parameter one. -/

noncomputable section
open scoped ContDiff
namespace Hopf.Ambient.Reduction.Auxiliary
open Cheeger Deformation Slope
open Cheeger.Parametric

namespace CoeffBack

def column (z : Anchor) (u v r s : ℝ) : E :=
  torusVector z.1 z.2 u v + axial z.2 r s

private theorem normal_down {z : Anchor} (hz : z ∈ anchors) (r s : ℝ) :
    let c := dot z.1.1 z.1.2
    downMap 1 z.1 (axial z.2 r s) = axial z.2 (2*r+c*s) (c*r+2*s) := by
  rcases z with ⟨⟨x,y⟩,m⟩
  obtain ⟨⟨hx,hy⟩, _, hmx, hmy⟩ := hz
  change dot x x = 1 at hx
  change dot y y = 1 at hy
  change dot m x = 0 at hmx
  change dot m y = 0 at hmy
  have turn (a b : Vec) (k : ℝ) :
      cross (cross a (k • m)) b = (k * dot a b) • m - (k * dot m b) • a := by
    ext <;> simp [cross, dot] <;> ring
  have add (a b w : Vec) : cross (a+b) w = cross a w + cross b w := by
    ext <;> simp [cross] <;> ring
  change (r • m + cross (1 • (cross x (r • m) + cross y (s • m))) x,
    s • m + cross (1 • (cross x (r • m) + cross y (s • m))) y) = _
  simp only [one_smul, add, turn, hmx, hmy, hx, hy, dot_comm y x]
  ext <;> dsimp [axial] <;> ring

theorem primal_column {z : Anchor} (hz : z ∈ anchors) (u v a b : ℝ) :
    let c := dot z.1.1 z.1.2
    primal 1 z.1 (column z (u+(u+v)) (v+(u+v)) (a+b) (b-a)) =
      column z u v (a/(2-c)+b/(2+c)) (b/(2+c)-a/(2-c)) := by
  let c := dot z.1.1 z.1.2
  obtain ⟨lo,hi⟩ := bounds hz
  have hp : 2+c ≠ 0 := by dsimp [c]; linarith
  have hm : 2-c ≠ 0 := by dsimp [c]; linarith
  apply (downMap_invertible (by norm_num : 0 ≤ (1:ℝ)) z.1).inverse_apply_eq.mpr
  simp only [column, map_add, down_torusVector 1 hz.1 hz.2.2, normal_down hz, one_mul]
  congr 2 <;> simp only [c] at hp hm <;> field_simp [hp, hm] <;> ring

theorem graph_primal {z : Anchor} (hz : z ∈ anchors) (α β γ δ : ℝ) :
    let c := dot z.1.1 z.1.2
    let A := α/(2-c)
    let B := β/(2+c)
    let G := γ/(2+c)
    let H := δ/(2-c)
    primal 1 z.1 (dColumn z α γ) = column z (-1) 1 (A+G) (G-A) ∧
      primal 1 z.1 (eColumn z β δ) = column z (1/3) (1/3) (B+H) (B-H) := by
  constructor
  · simpa only [show (-1:ℝ)+1=0 by norm_num, add_zero, column, dColumn] using
      primal_column hz (-1) 1 α γ
  · have h := primal_column hz (1/3) (1/3) δ β
    norm_num only at h
    simpa only [column, eColumn, add_comm] using h

end CoeffBack
end Hopf.Ambient.Reduction.Auxiliary
