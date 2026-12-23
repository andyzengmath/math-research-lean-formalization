import Hopf.CoeffSurface
import Hopf.CoeffGauss
import Hopf.CoeffAngular
import Hopf.CoeffContract
import Hopf.CoeffAlgebra
import Hopf.CoeffSimultaneous
import Hopf.CoeffBackground

/-!
# The complete coefficient on a moving plane
-/

noncomputable section
open Filter Set
open scoped ContDiff Topology

namespace Hopf.Ambient.Reduction.Auxiliary

open Cheeger Deformation Slope
open Cheeger.Parametric

open Surface

variable {g : Field} {P Q : E → Form} {a b k : Vec → ℝ}

attribute [local irreducible] secOf jetBend slopeQuad slopeCenter slopeLinear

private theorem tilt_zero (h : Regular g) (z : Axes) (v : Four) :
    deriv (deriv (fun t : ℝ ↦ raySection g z v (0,t))) 0 / 2 =
      slopeQuad (cAxis z.val) (-v.2.2.1) v.2.2.2 +
        slopeQuad (-cAxis z.val) (-v.1) v.2.1 := by
  rw [show (fun t : ℝ ↦ raySection g z v (0,t)) =
      (fun t : ℝ ↦ Parametric.curvature 1 (plane (slopeRay z v t))) from
    funext fun t ↦ h.initial_sec _]
  exact ray_background z v

/-- The metric varies at speed one while all four graph slopes vary along v.
The identity holds also at collinear pairs, before taking any minimum. -/
theorem ModeData.ray (h : ModeData g P Q a b k) (z : Axes) (v : Four) :
    rayCoeff (secOf g) z v =
      twoBlocks (cAxis z.val) (sAxis z.val) (a z.val.2) (b z.val.2) v := by
  have hG := (h.path.rayGauss z v).second
  have hz := z.property
  rw [tilt_zero h.path.regular,h.curl_eq hz,jetCurl_eq hz,h.bend_eq hz,
    jet_algebra (cAxis_abs hz) (sAxis_sq hz)] at hG
  unfold rayCoeff
  refine hG.trans ?_
  unfold twoBlocks slopeBlock
  ring

end Hopf.Ambient.Reduction.Auxiliary
