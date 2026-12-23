import Hopf.RemarkCoefficients

/-!
# Algebra of one two-dimensional slope block
-/

noncomputable section
open Filter Set
open scoped ContDiff Topology

namespace Hopf.Ambient.Reduction.Auxiliary

open Cheeger Deformation Slope
open Cheeger.Parametric

/-- The unperturbed slope term in the normalized curvature numerator. -/
def slopeQuad (c X Y : ℝ) : ℝ :=
  (16 + 12*c - c^2) / (3*(2-c)*(2+c)^2) * X^2 -
  2*(5*c+8) / ((2-c)^2*(2+c)) * X*Y +
  (6*c+15) / (2-c)^3 * Y^2

/-- Mixed time and slope term for a label with unit axial component. -/
def slopeLinear (c s X Y : ℝ) : ℝ :=
  s*(c^3 - 3*c^2 + 26*c + 24) / (6*(2-c)^2*(2+c)^2) * X -
  s*(11*c + 14) / (2*(2-c)^3*(2+c)) * Y

/-- Pure time term for a label with unit axial component. -/
def slopeCenter (c : ℝ) : ℝ :=
  (c^6 - 6*c^5 + 7*c^4 - 42*c^3 - 47*c^2 + 12*c + 84) /
    (48*(2-c)^3*(2+c)^2)

def slopeBlock (c s d X Y : ℝ) : ℝ :=
  slopeQuad c X Y + d * slopeLinear c s X Y + d^2 * slopeCenter c

end Hopf.Ambient.Reduction.Auxiliary
