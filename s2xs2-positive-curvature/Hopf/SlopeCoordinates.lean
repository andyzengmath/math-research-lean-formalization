import Hopf.TorusFamily
import Hopf.FlagCoordinates

/-!
# Graph coordinates at a plane tangent to a common great-circle torus

The angular basis is D = -U + V and E = U + V. Its two normal graph
rows are α d + γ e and β e + δ d, with d = (m,-m) and e = (m,m).
-/

noncomputable section
namespace Hopf.Ambient.Slope
open Cheeger Deformation

def dColumn (z : Anchor) (α γ : ℝ) : E :=
  torusVector z.1 z.2 (-1) 1 + axial z.2 (α + γ) (γ - α)

def eColumn (z : Anchor) (β δ : ℝ) : E :=
  torusVector z.1 z.2 1 1 + axial z.2 (β + δ) (β - δ)

/-- The two normal components of the lift use opposite signs of the cosine. -/
def liftScale (C a : ℝ) : ℝ := 2*a/(3-C)

def horizE (z : Anchor) (B H : ℝ) : E :=
  torusVector z.1 z.2 (1/2) (1/2) + axial z.2 (B + H) (B - H)

def rotationArea (p : E) (m : Vec) (A G r : ℝ) : Vec :=
  (-A/4) • (p.1 - p.2) + (-G/4) • (p.1 + p.2) + r • m

/-- Squared sphere areas, half the squared rotation area and the vertical correction
on the difference channel. The sum channel uses the negative cosine. -/
def channel (C h A : ℝ) : ℝ :=
  2*h^2 + (1-C)/16*A^2 + 6*(1-C)/(3+C)*(h + A/4)^2

end Hopf.Ambient.Slope
