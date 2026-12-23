import Hopf.SurfaceLoweredRate
import Hopf.SurfaceTimeOrders
import Hopf.SurfaceShear

/-!
# The shear law and all twenty equatorial identities
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Surface

open Deformation

theorem shear_law (x : Param) {w : Param → Param} (hw : ContDiff ℝ ∞ w) :
    ShearLaw (moving x w) x := by
  intro i j hi hj
  refine ⟨loweredRate 1 x i j, ?_⟩
  filter_upwards [speed_shear_tangent hw x i j, speed_shear_lower hw x i j hi hj] with t ht he
  exact ⟨ht, fun n hn ↦ (he n hn).trans (loweredRate_time t x i j n hi hj)⟩

/-- The two fourth-order tilt tests, the four second-order height tests
and the fourth-order quadratic residual on the entire equatorial torus. -/
theorem rotation_identities : RotationJets :=
  rotationJets_of_factors
    (fun x w hw ↦ mixed_factor x w hw (shear_law x hw))
    (fun x k ↦ rotation_factor x k (shear_law x (rotation_global k)))
    (fun x ↦ quadratic_factor x (shear_law x (rotation_global .first)))

end Hopf.Ambient.Surface
