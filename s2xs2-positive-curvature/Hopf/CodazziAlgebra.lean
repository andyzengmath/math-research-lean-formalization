import Hopf.NormalLift
import Hopf.ShapeRows
import Hopf.SlopeMargin

/-!
# The two alternating derivatives in four-slope coordinates

Each normal input has two axial components. The change from the angular
generators to the graph generators couples these components by a half sum
and a half difference.
-/

noncomputable section
namespace Hopf.Ambient.Deformation
open Profile

def altU (C S μ ν r s : ℝ) : ℝ :=
  S * rateZ μ ν C r s - (-S) * rateY μ ν C r s +
    rowY μ ν C (S*normalY C r s/16) (7*S*normalX C r s/16) -
    rowZ μ ν C (-7*S*normalY C r s/16) (-S*normalX C r s/16)

def altV (C S μ ν r s : ℝ) : ℝ :=
  -S * rateX μ ν C r s - S * rateY μ ν C r s +
    rowY μ ν C (-7*S*normalY C r s/16) (-S*normalX C r s/16) -
    rowX μ ν C (S*normalY C r s/16) (7*S*normalX C r s/16)

set_option maxHeartbeats 1800000 in
private theorem first_column {C : ℝ} (lo : -1 ≤ C) (hi : C ≤ 1) (S μ ν r s : ℝ) :
    16 * altU C S μ ν r s =
      μ*(ell1 C S*(-r+s) + ell2 C S*(r+s)) +
      ν*(ell1 (-C) (-S)*(-r-s) + ell2 (-C) (-S)*(r-s)) := by
  have hp : 0 < 3 + C := by linarith
  have hm : 0 < 3 - C := by linarith
  simp only [altU, rowY, rowZ, rateY, rateZ, shapeA, shapeB, shapeY,
    normalX, normalY, ell1, ell2, sub_neg_eq_add, ← sub_eq_add_neg]
  field_simp
  ring

set_option maxHeartbeats 1800000 in
private theorem second_column {C : ℝ} (lo : -1 ≤ C) (hi : C ≤ 1) (S μ ν r s : ℝ) :
    16 * altV C S μ ν r s =
      μ*(ell1 C S*(r-s) + ell2 C S*(r+s)) +
      ν*(ell1 (-C) (-S)*(r+s) + ell2 (-C) (-S)*(r-s)) := by
  have hp : 0 < 3 + C := by linarith
  have hm : 0 < 3 - C := by linarith
  simp only [altV, rowX, rowY, rateX, rateY, shapeA, shapeB, shapeY,
    normalX, normalY, ell1, ell2, sub_neg_eq_add, ← sub_eq_add_neg]
  field_simp
  ring

theorem mixed_algebra {C : ℝ} (lo : -1 ≤ C) (hi : C ≤ 1) (S μ ν α β γ δ : ℝ) :
    2 * (altU C S μ ν ((β+δ-α-γ)/2) ((β-δ-γ+α)/2) +
      altV C S μ ν ((β+δ+α+γ)/2) ((β-δ+γ-α)/2)) =
      Slope.mixed C S μ ν α β γ δ / 4 := by
  unfold Slope.mixed
  linear_combination
    first_column lo hi S μ ν ((β+δ-α-γ)/2) ((β-δ-γ+α)/2) / 8 +
    second_column lo hi S μ ν ((β+δ+α+γ)/2) ((β-δ+γ-α)/2) / 8

end Hopf.Ambient.Deformation
