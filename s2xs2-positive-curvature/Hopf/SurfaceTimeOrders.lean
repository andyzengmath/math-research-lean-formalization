import Hopf.SurfaceCancellation
import Hopf.SurfaceFactors
import Hopf.SurfaceBend

/-!
# Time factors of the two sheared curvature coefficients
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Surface

attribute [local irreducible] gForm

theorem mixed_factor (x : Param) (w : Param → Param) (hw : ContDiff ℝ ∞ w)
    (hl : ShearLaw (moving x w) x) :
    HasTimeFactor 2 (fun t ↦ variation t (moving x w) x eU eV) := by
  obtain ⟨F,hF,e⟩ := bend_mixed (moving_smooth x hw) (moving_zero x w) hl
  let C (t : ℝ) := -2 * correctionCurl w x + 4 * (secondFlux w x +
    t * d eU (cubicColumn w) x + t^2 * fourthFlux w x)
  have hC : ContDiffAt ℝ ∞ C 0 := by unfold C; fun_prop
  refine ⟨fun t ↦ 16 * (-C t / 2 + F t), by fun_prop, ?_⟩
  filter_upwards [e] with t he
  rw [variation, curl_mixed_time x hw, ← bendTerm, he]
  unfold C
  ring

theorem rotation_factor (x : Param) (k : AngleRotation)
    (hl : ShearLaw (moving x (rotationField k)) x) :
    HasTimeFactor 4 (fun t ↦ variation t (moving x (rotationField k)) x eU eV) := by
  obtain ⟨F,hF,e⟩ := bend_tilt k x hl
  refine ⟨fun t ↦ 16 * (-2 * fourthFlux (rotationField k) x + F t), by fun_prop, ?_⟩
  filter_upwards [e] with t he
  rw [variation, curl_rotation_time x k, ← bendTerm, he]
  ring

theorem quadratic_factor (x : Param) (hl : ShearLaw (moving x (rotationField .first)) x) :
    HasTimeFactor 4 (fun t ↦
      variation t (moving x (rotationField .first)) x eV eV / 2 - 16 * t ^ 3) := by
  obtain ⟨F,hF,e⟩ := bend_quadratic hl
  refine ⟨fun t ↦ 8 * (2 * quarticColumn (rotationField .first) eV eV x + F t), by fun_prop, ?_⟩
  filter_upwards [e] with t he
  rw [variation, neg_div, curl_quadratic_time x (rotation_global .first), ← bendTerm, he]
  ring

end Hopf.Ambient.Surface
