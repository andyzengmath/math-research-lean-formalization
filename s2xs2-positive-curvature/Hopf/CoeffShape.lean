import Hopf.CoeffEntries

/-!
# The intrinsic term and the lowered shape coefficients
-/

noncomputable section
open Filter Set
open scoped ContDiff Topology

namespace Hopf.Ambient.Reduction.Auxiliary

open Cheeger Deformation Slope
open Cheeger.Parametric

open Surface

/-- Angular derivatives use Dc = 2s and Ds = -2c in the difference angle. -/
def alphaRate (c s : ℝ) : ℝ :=
  let u := nWeight c
  let w := nWeight (-c)
  (-4*c*s*u*w - 2*s^3*u^2*w + 2*s^3*u*w^2)/3

def correctionSecond (c s : ℝ) : ℝ :=
  (-4*c + 4*c*nWeight (-c)^2 - 8*s^2*nWeight (-c)^3)/8

/-- The contribution from the curl of one mode and its correction to the
unnormalized Gauss numerator, after subtracting the pure slope term. -/
def intrinsicPart (c s d X Y : ℝ) : ℝ :=
  d * (s*nWeight (-c)^2/3 * X +
    (alphaRate c s - 8*s*(1+c)*nWeight (-c)^3/12) * Y) -
  d^2/12 * correctionSecond c s

/-- The lower components of the first variation of the second fundamental form. -/
def shapeU (c : ℝ) : ℝ := -(1-c)*nWeight (-c)/12

def shapeV (c : ℝ) : ℝ := -c*(5+c)*nWeight c^2/4

def shapeUV (c s : ℝ) : ℝ :=
  (2*c-1)*nWeight (-c)^2/12 - s^2*nWeight c*nWeight (-c)/6

/-- One mode has its diagonal entries on the sum normal, the mixed entry on the
difference normal. The second mode exchanges these two normal coordinates. -/
def shapeEntry (c s : ℝ) (i j n : Param) : ℝ :=
  (shapeU c * i.1*j.1 + shapeV c * i.2*j.2) * n.1 +
    shapeUV c s * (i.1*j.2 + i.2*j.1) * n.2

def spinWeight (c s : ℝ) : ℝ := s*(nWeight c + nWeight (-c))/6

/-- The first-kind normal connection of the half-Cheeger metric. -/
def connectionEntry (c s : ℝ) (i n w : Param) : ℝ :=
  spinWeight c s * i.1 * (n.2*w.1 - n.1*w.2) +
    i.2 * (-s*nWeight c^2*n.1*w.1 + s*nWeight (-c)^2*n.2*w.2)

end Hopf.Ambient.Reduction.Auxiliary
