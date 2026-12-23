import Hopf.SurfaceLaw
import Hopf.PowerWindow
import Hopf.Regular

/-!
# Strict positive curvature of the rotation family

The signed window, sharp uniform minimum and the two examples all use
the same metric and the same centered-chart sectional curvature.
-/

noncomputable section
open scoped ContDiff
namespace Hopf.Ambient

open Deformation

attribute [local irreducible] sec g

/-- The curvature and minimum statements of Theorem I. -/
theorem theoremI : CurvatureConclusion :=
  theoremI_of_rotation_jets Surface.rotation_identities

/-- The comparison plane gives an upper bound with zero error. -/
theorem sharp_minimum :
    ∃ ε c k : ℝ, 0 < ε ∧ 0 < c ∧ 0 < k ∧
      ∀ t r : ℝ, 0 < t → t < ε → 0 < |r| → |r| ≤ c*t^4 →
        Admissible t r ∧ (∀ y, 0 < sec t r y) ∧
        ∃ x, (∀ y, sec t r x ≤ sec t r y) ∧
          (8/9 - k*t)*r^2*t^3 ≤ sec t r x ∧ sec t r x ≤ (8/9)*r^2*t^3 := by
  obtain ⟨_,_,_,hc,hd,hs⟩ :=
    spatial_of_scaled (scaled_control_of_rotation_jets Surface.rotation_identities)
  exact one_sided_of_spatial hc hd hs

/-- The two examples following Theorem I, using one radius and error constant. -/
theorem power_examples :
    ∃ δ k : ℝ, 0 < δ ∧ 0 < k ∧ ∀ t : ℝ, 0 < t → t < δ →
      (Admissible t (t^15) ∧ (∀ y, 0 < sec t (t^15) y) ∧
        ∃ x, (∀ y, sec t (t^15) x ≤ sec t (t^15) y) ∧
          |sec t (t^15) x - (8/9)*t^33| ≤ k*t^34) ∧
      (Admissible t (t^5) ∧ (∀ y, 0 < sec t (t^5) y) ∧
        ∃ x, (∀ y, sec t (t^5) x ≤ sec t (t^5) y) ∧
          |sec t (t^5) x - (8/9)*t^13| ≤ k*t^14) := by
  obtain ⟨δ,k,hd,hk,h⟩ := power_window theoremI
  exact ⟨δ,k,hd,hk,fun t ht he ↦
    ⟨h t _ 15 (by decide) ht he (abs_of_pos (pow_pos ht 15)),
      h t _ 5 le_rfl ht he (abs_of_pos (pow_pos ht 5))⟩⟩

/-- A single smooth metric in the given family for all points and tangent planes.
The coordinate coefficients are rational and their denominator is bounded away from zero. -/
theorem positive_metric :
    Rationality.Regular (fun i ↦ g i.t i.r i.p.val i.u i.v) ∧
    (∀ i : Rationality.Input, 8 ≤ denominator i.p.val) ∧
    ∃ t : ℝ, 0 < t ∧ Admissible t (t^5) ∧
      (∀ p : E, unitSphereProduct p → ContDiffAt ℝ ∞ (gForm t (t^5)) p) ∧
      ∀ z : Frame ℝ, 0 < sec t (t^5) z := by
  obtain ⟨δ,_,hd,_,h⟩ := power_examples
  have ht := half_pos hd
  obtain ⟨ha,hp,_⟩ := (h _ ht (half_lt_self hd)).2
  exact ⟨g_rational.1,g_rational.2,δ/2,ht,ha,
    fun p hq ↦ Surface.smooth_gForm contDiffAt_const contDiffAt_const contDiffAt_id hq,hp⟩

end Hopf.Ambient
