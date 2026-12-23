import Hopf.LatitudeCoefficients
import Hopf.LatitudeUniform
import Hopf.SurfaceLaw

/-!
# Uniform bounds for the translated coefficients
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Latitude
open Surface

open Cheeger Deformation
open Normal (Motion jet)

attribute [local irreducible] bStar I verticalSlope quadraticValue heightSq tiltHeights

/-- Transfer the signed time estimates to all six transverse coordinates and to
the full two-dimensional subspace of directions from the common axis. -/
theorem transverse_bounds :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x : Param,
      (∀ v : Motion, |bStar t x v| ≤ K * t^2 * ‖v‖) ∧
      (∀ v : Motion, heightsMap v ∈ tiltHeights (angularFrame x) →
        |bStar t x v| ≤ K * t^4 * ‖v‖) ∧
      |I t x - Normal.κ * t^3| ≤ K * t^4 := by
  obtain ⟨C,hC,h⟩ := uniform_jets
  refine ⟨C / 9, by positivity, ?_⟩
  filter_upwards [small_shear_window, h] with t ht hj
  intro x
  have hn : columns (angularFrame x) ∈ normalFrames := angular_normal _ _ _ _
  have hz : heightSq (columns (angularFrame x)) = 0 := angular_height _ _ _ _
  have jets := rotation_jets_iff.mp rotation_identities (angularFrame x) hz
  obtain ⟨low,high,q⟩ := hj _ hn hz jets
  have scale (v : Motion) {s : ℝ}
      (hv : |verticalSlope (angularFrame x) (heightsMap v) t| ≤ C * s * ‖heightsMap v‖) :
      |bStar t x v| ≤ C / 9 * s * ‖v‖ := by
    rw [(coefficients ht x v).1, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 9),
      heightsMap.norm_map] at hv
    linarith only [hv]
  refine ⟨fun v ↦ scale v (low _), fun v hv ↦ scale v (high _ hv), ?_⟩
  have he : quadraticValue t (columns (angularFrame x)) - 16 * t^3 =
      9 * (I t x - Normal.κ * t^3) := by
    rw [(coefficients ht x 0).2, Normal.κ]
    ring
  rw [he, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 9)] at q
  linarith only [q]

/-- Proposition 5.4 with one constant and a common open interval for all longitude pairs. -/
theorem estimates :
    ∃ δ K : ℝ, 0 < δ ∧ 0 < K ∧ ∀ t : ℝ, |t| < δ → ∀ x : Param,
      (∀ v : Motion, |bStar t x v| ≤ K * t^2 * ‖v‖) ∧
      (∀ i : AngleRotation, |bStar t x (jet (rotationField i) x)| ≤ K * t^4) ∧
      |I t x - 16/9 * t^3| ≤ K * t^4 := by
  obtain ⟨K,hK,h⟩ := transverse_bounds
  obtain ⟨δ,hd,near⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨δ,K,hd,hK,fun t ht x ↦ ?_⟩
  obtain ⟨low,high,q⟩ := near (y := t) (by simpa [Real.dist_eq] using ht) x
  refine ⟨low,fun i ↦ ?_,q⟩
  exact (high _ (heights_rotation i x)).trans
    (mul_le_of_le_one_right (by positivity) (rotation_norm i x))

end Hopf.Ambient.Latitude
