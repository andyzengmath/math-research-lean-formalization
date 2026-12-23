import Hopf.EnergyJet
import Hopf.FlatIdentification
import Hopf.FrameCurve

/-!
# Second variation at a flat frame

For a smooth path of actual frames the second derivative of background
sectional curvature is a positive quadratic form in the three area velocities.
This is a test for vanishing of that derivative, including at collinear pairs.
-/

noncomputable section
namespace Hopf.Ambient.Cheeger

attribute [local irreducible] sec chartMetric areaX areaY areaRot weight

theorem background_second {x : ℝ → Frame ℝ} (hx : FrameCurve x) (hz : OnTorus (x 0)) :
    deriv (fun s ↦ sec 0 0 (x s)) 0 = 0 ∧
      deriv (deriv (fun s ↦ sec 0 0 (x s))) 0 =
        2 * weight (x 0) * energy (x 0).p
          (deriv (fun s ↦ areaX (x s)) 0) (deriv (fun s ↦ areaY (x s)) 0)
          (deriv (fun s ↦ areaRot (x s)) 0) := by
  have hzero : areaX (x 0) = 0 ∧ areaY (x 0) = 0 ∧ areaRot (x 0) = 0 := by
    unfold areaX areaY areaRot
    exact zero_of_torus (x 0) hz
  obtain ⟨ha, hb, hc⟩ := areas_smooth hx
  have eq := funext (fun s ↦ background_formula (x s))
  rw [eq]
  exact energy_second _ _ _ _ _ hx.1 ha hb hc (weight_smooth hx)
    (denominator_pos _ (x 0).hp).ne' hzero.1 hzero.2.1 hzero.2.2

/-- The second derivative vanishes exactly when all three lifted area
vectors vanish to first order. -/
theorem background_second_zero_iff {x : ℝ → Frame ℝ} (hx : FrameCurve x)
    (hz : OnTorus (x 0)) :
    deriv (deriv (fun s ↦ sec 0 0 (x s))) 0 = 0 ↔
      deriv (fun s ↦ areaX (x s)) 0 = 0 ∧ deriv (fun s ↦ areaY (x s)) 0 = 0 ∧
        deriv (fun s ↦ areaRot (x s)) 0 = 0 := by
  have hp : 0 < 2 * weight (x 0) := mul_pos (by norm_num) (weight_pos _)
  rw [(background_second hx hz).2, mul_eq_zero, or_iff_right hp.ne', energy_zero_iff (x 0).hp]

end Hopf.Ambient.Cheeger
