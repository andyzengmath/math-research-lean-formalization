import Hopf.RemarkInputs
import Hopf.ProfileJet

/-!
# A fixed-base graph through the torus plane
-/

noncomputable section
open Filter Set
open scoped ContDiff Topology

namespace Hopf.Ambient.Reduction.Auxiliary

open Cheeger Deformation Slope
open Cheeger.Parametric

/-- The difference and sum of the two longitude vectors, with four normal slopes.
The path parameter also multiplies the slopes. -/
def slopeRay (z : Axes) (v : Four) (t : ℝ) : Frame ℝ :=
  graph z.val z.property (t*v.1) (t*v.2.1) (t*v.2.2.1) (t*v.2.2.2)

/-- The quadratic Taylor coefficient when varying the metric and the plane together. -/
def rayCoeff (K : Path) (z : Axes) (v : Four) : ℝ :=
  deriv (deriv (fun t ↦ K (plane (slopeRay z v t)) t)) 0 / 2

theorem slopeRay_zero (z : Axes) (v : Four) :
    slopeRay z v 0 = center z.val z.property := by
  simp [slopeRay,center]

theorem slopeRay_curve (z : Axes) (v : Four) : FrameCurve (slopeRay z v) :=
  graph_curve z.property _ _ _ _

theorem slopeRay_speed (z : Axes) (v : Four) :
    frameSpeed (slopeRay z v) = slopeVector z.val.2 v :=
  graph_speed z.property _ _ _ _

end Hopf.Ambient.Reduction.Auxiliary
