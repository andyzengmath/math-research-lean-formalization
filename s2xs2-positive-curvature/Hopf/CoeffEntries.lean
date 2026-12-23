import Hopf.CoeffCoords

/-!
# The angular and normal entries in sum and difference coordinates
-/

noncomputable section
open Filter Set
open scoped ContDiff Topology

namespace Hopf.Ambient.Reduction.Auxiliary

open Cheeger Deformation Slope
open Cheeger.Parametric

open Surface

def cAxis (z : Anchor) : ℝ := dot z.1.1 z.1.2
def sAxis (z : Anchor) : ℝ := dot (cross z.2 z.1.1) z.1.2

/-- The two normal metric entries are nWeight c and nWeight (-c). -/
def nWeight (c : ℝ) : ℝ := 1 / (2+c)

def normalPair (c : ℝ) (n w : Param) : ℝ :=
  nWeight c * n.1*w.1 + nWeight (-c) * n.2*w.2

/-- Height derivative in direction n, with angular and vertical slots i,w. -/
def halfMixed (c s : ℝ) (n i w : Param) : ℝ :=
  s * (i.1 * (nWeight c * n.2*w.1 - nWeight (-c) * n.1*w.2) / 3 +
       i.2 * (nWeight c * n.1*w.1 - nWeight (-c) * n.2*w.2))

/-- Mixed entry of one bending mode per unit axial component of its label. -/
def bendEntry (c s : ℝ) (i n : Param) : ℝ :=
  s * (-nWeight (-c) * i.1*n.2/12 + nWeight c * i.2*n.1/4)

/-- Vertical derivative of the angular restriction of the same mode. -/
def bendHeight (c s : ℝ) (n i j : Param) : ℝ :=
  (1-c)*nWeight (-c)/6 * n.1*i.1*j.1 +
  s^2*nWeight c*nWeight (-c)/3 * n.2*(i.1*j.2 + i.2*j.1) -
  (1-c)*nWeight c/2 * n.1*i.2*j.2

theorem cAxis_abs {z : Anchor} (hz : z ∈ anchors) : |cAxis z| ≤ 1 := cosine_le hz

theorem sAxis_sq {z : Anchor} (hz : z ∈ anchors) :
    cAxis z ^ 2 + sAxis z ^ 2 = 1 := by
  have h : dot (cross z.2 z.1.1) z.1.2 ^ 2 =
      dot z.2 z.2 * (dot z.1.1 z.1.1 * dot z.1.2 z.1.2 - dot z.1.1 z.1.2 ^ 2) -
      dot z.2 z.1.1 * (dot z.2 z.1.1 * dot z.1.2 z.1.2 - dot z.2 z.1.2 * dot z.1.1 z.1.2) +
      dot z.2 z.1.2 * (dot z.2 z.1.1 * dot z.1.1 z.1.2 - dot z.2 z.1.2 * dot z.1.1 z.1.1) := by
    simp only [dot, cross]
    ring
  rw [cAxis,sAxis,h,hz.1.1,hz.1.2,hz.2.1,hz.2.2.1,hz.2.2.2]
  ring

end Hopf.Ambient.Reduction.Auxiliary
