import Hopf.SlopeCoordinates

/-!
# Sphere components of the horizontal lifts of the two graph columns

The normal coordinates of `down` split into the difference and sum of the two
axial components. Their eigenvalues are (3 − C)/2 and (3 + C)/2.
-/

noncomputable section
namespace Hopf.Ambient.Slope
open Cheeger Deformation

private def liftComponents (z : Anchor) (u v r s : ℝ) : E :=
  torusVector z.1 z.2 u v + axial z.2 r s

private theorem turn {x y m : Vec} (hx : dot x x = 1) (hmx : dot m x = 0)
    (hmy : dot m y = 0) (u r : ℝ) :
    cross (cross x (u • cross m x + r • m)) y =
      u • cross m y + (r * dot x y) • m := by
  have h : cross (cross x (u • cross m x + r • m)) y =
      (u * dot x x) • cross m y - (u * dot m x) • cross x y +
        (r * dot x y) • m - (r * dot m y) • x := by
    ext <;> dsimp [dot, cross] <;> ring
  simpa [hx, hmx, hmy] using h

private theorem down_components {z : Anchor} (hz : z ∈ anchors) (u v r s : ℝ) :
    let C := dot z.1.1 z.1.2
    down z.1 (liftComponents z u v r s) =
      liftComponents z (u + (u+v)/2) (v + (u+v)/2) ((3*r + C*s)/2) ((C*r + 3*s)/2) := by
  rcases z with ⟨⟨x, y⟩, m⟩
  rcases hz with ⟨⟨hx, hy⟩, _, hmx, hmy⟩
  change dot x x = 1 at hx
  change dot y y = 1 at hy
  change dot m x = 0 at hmx
  change dot m y = 0 at hmy
  let X := u • cross m x + r • m
  let Y := v • cross m y + s • m
  have split (a b t : Vec) :
      cross ((1/2 : ℝ) • (a + b)) t = (1/2 : ℝ) • (cross a t + cross b t) := by
    ext <;> dsimp [cross] <;> ring
  change (X + cross ((1/2 : ℝ) • (cross x X + cross y Y)) x,
    Y + cross ((1/2 : ℝ) • (cross x X + cross y Y)) y) = _
  rw [split, split]
  simp only [X, Y, turn hx hmx hmx, turn hx hmx hmy, turn hy hmy hmx, turn hy hmy hmy,
    hx, hy, dot_comm y x]
  ext <;> dsimp [liftComponents, torusVector, axial, scale3] <;> ring

private theorem down_scaled {z : Anchor} (hz : z ∈ anchors) (u v a b : ℝ) :
    let C := dot z.1.1 z.1.2
    down z.1 (liftComponents z u v (liftScale C a + liftScale (-C) b)
      (liftScale (-C) b - liftScale C a)) =
      liftComponents z (u + (u+v)/2) (v + (u+v)/2) (a+b) (b-a) := by
  dsimp only
  rw [down_components hz]
  set C := dot z.1.1 z.1.2
  have h : 8 ≤ 9 - C^2 := eight_le_denominator z.1 hz.1
  have h₁ : 3 - C ≠ 0 := by intro he; nlinarith
  have h₂ : 3 + C ≠ 0 := by intro he; nlinarith
  congr 1 <;> simp only [liftScale, sub_neg_eq_add] <;> field_simp [h₁, h₂] <;> ring

/-- At every anchor the graph's two columns have these sphere components upstairs. -/
theorem horizontal {z : Anchor} (hz : z ∈ anchors) (α β γ δ : ℝ) :
    let C := dot z.1.1 z.1.2
    (lift z.1 (dColumn z α γ)).1 = dColumn z (liftScale C α) (liftScale (-C) γ) ∧
      (lift z.1 (eColumn z β δ)).1 = horizE z (liftScale (-C) β) (liftScale C δ) := by
  have inverse {P w : E} (h : down z.1 P = w) : (lift z.1 w).1 = P := by
    rw [← h, Cheeger.lift_down hz.1]
  constructor <;> apply inverse
  · have H := down_scaled hz (-1) 1 α γ
    norm_num [liftComponents, dColumn] at H ⊢
    exact H
  · have H := down_scaled hz (1/2) (1/2) δ β
    norm_num [liftComponents, horizE, eColumn, add_comm] at H ⊢
    exact H

end Hopf.Ambient.Slope
