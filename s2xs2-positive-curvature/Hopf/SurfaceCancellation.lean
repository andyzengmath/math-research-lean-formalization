import Hopf.SurfaceQuadraticCurl
import Hopf.SurfaceNormalFlux

/-!
# Angular cancellations at all equatorial pairs
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Surface

variable {w : Param → Param}

theorem curl_mixed_time (x : Param) (hw : ContDiff ℝ ∞ w) (t : ℝ) :
    curl eU eV (entryRate t (moving x w) eU eV) x =
      t^2 * (-2 * correctionCurl w x + 4 * (secondFlux w x +
        t * d eU (cubicColumn w) x + t^2 * fourthFlux w x)) := by
  rw [mixed_curl t x hw, normalFlux_eq hw.contDiffAt]
  ring

/-- Both rotation slopes lose their quadratic and cubic terms. -/
theorem curl_rotation_time (x : Param) (k : AngleRotation) (t : ℝ) :
    curl eU eV (entryRate t (moving x (rotationField k)) eU eV) x =
      t^4 * (4 * fourthFlux (rotationField k) x) := by
  have e : correctionCurl (rotationField k) x = 2 * secondFlux (rotationField k) x :=
    (angle_paired k x).1
  rw [curl_mixed_time x (rotation_global k), e, cubic_rotation]
  ring

/-- The shear contributes the same cubic term at every longitude pair. -/
theorem curl_quadratic_time (x : Param) (hw : ContDiff ℝ ∞ w) (t : ℝ) :
    curl eU eV (entryRate t (moving x w) eV eV) x / 2 =
      -2 * t^3 - 2 * t^4 * quarticColumn (rotationField .first) eV eV x := by
  have e : 2 * shearFlux x = shapeZ angleD₁ (rotationField .first) x :=
    (angle_paired .first x).2
  have c : cubicColumn (rotationField .first) x = 2 * Real.cos x.2 ^ 2 := by
    change -2 * Real.cos x.2 * -Real.cos x.2 = _
    ring
  rw [quadratic_curl t x hw, normalShape_vv]
  dsimp only
  rw [← e, c]
  have m : d eV (d eV (fun y : Param ↦ Real.cos y.2 ^ 2)) x = 2 - 4 * Real.cos x.2 ^ 2 := by
    linarith only [angle_cubic x]
  rw [m]
  ring

end Hopf.Ambient.Surface
