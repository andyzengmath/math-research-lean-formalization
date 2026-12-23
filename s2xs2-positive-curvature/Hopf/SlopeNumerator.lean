import Hopf.SlopeCross
import Hopf.SlopeBlocks
import Hopf.SlopeEnergy
import Hopf.SlopeGram
import Hopf.TorusChart

/-!
# Exact background numerator for all four slopes

The two matrices in the second variation appear here without a small-slope
assumption. The remaining contribution is a single nonnegative quartic.
-/

noncomputable section
namespace Hopf.Ambient.Slope
open Cheeger Deformation

attribute [local irreducible] lift sec energy chartMetric areaSq areaX areaY areaRot

theorem bounds {z : Anchor} (hz : z ∈ anchors) :
    -1 ≤ dot z.1.1 z.1.2 ∧ dot z.1.1 z.1.2 ≤ 1 := by
  have h : 8 ≤ 9 - (dot z.1.1 z.1.2)^2 := eight_le_denominator z.1 hz.1
  constructor <;> nlinarith

theorem graph_numerator {z : Anchor} (hz : z ∈ anchors) (α β γ δ : ℝ) :
    let C := dot z.1.1 z.1.2
    numerator z.1 (dColumn z α γ) (eColumn z β δ) =
      quadratic C α β γ δ + quartic C α β γ δ := by
  let C := dot z.1.1 z.1.2
  let S := dot z.2 (cross z.1.1 z.1.2)
  have circle : C^2 + S^2 = 1 := phase_unit hz.1 hz.2.1 hz.2.2.1 hz.2.2.2
  obtain ⟨lo, hi⟩ := bounds hz
  let A := liftScale C α
  let B := liftScale (-C) β
  let G := liftScale (-C) γ
  let H := liftScale C δ
  let x := graph z hz α β γ δ
  obtain ⟨hu, hv⟩ := horizontal hz α β γ δ
  obtain ⟨ax, ay, ar⟩ := lift_areas (x := x) hz rfl A B G H hu hv
  have l : -1 ≤ -C := by dsimp only [C]; linarith
  have u : -C ≤ 1 := by dsimp only [C]; linarith
  have first : 3/2 * channel C (A/2+B) A = Profile.slopeForm C α β := channel_eq lo hi α β
  have other := channel_eq l u γ δ
  simp only [neg_neg] at other
  change 3/2 * channel (-C) (G/2+H) G = Profile.slopeForm (-C) γ δ at other
  change numerator x.p x.u x.v = quadratic C α β γ δ + quartic C α β γ δ
  rw [numerator_background, ax, ay, ar]
  change 3/2 * energy z.1 _ _ _ = _
  rw [energy_split hz, mul_add, mul_add, first, other, ← residual_eq circle]
  rfl

theorem graph_numerator_lower {z : Anchor} (hz : z ∈ anchors) (α β γ δ : ℝ) :
    quadratic (dot z.1.1 z.1.2) α β γ δ ≤
      numerator z.1 (dColumn z α γ) (eColumn z β δ) := by
  rw [graph_numerator hz]
  exact le_add_of_nonneg_right (quartic_nonneg (phase_unit hz.1 hz.2.1 hz.2.2.1 hz.2.2.2) _ _ _ _)

theorem graph_formula {z : Anchor} (hz : z ∈ anchors) (α β γ δ : ℝ) :
    let C := dot z.1.1 z.1.2
    sec 0 0 (graph z hz α β γ δ) =
      (quadratic C α β γ δ + quartic C α β γ δ) / gram C α β γ δ := by
  rw [sec]
  change numerator z.1 (dColumn z α γ) (eColumn z β δ) /
    areaSq (chartMetric 0 0 z.1 0) (dColumn z α γ) (eColumn z β δ) = _
  rw [graph_numerator hz, graph_gram hz]

private theorem quartic_vanishes {C α β γ δ : ℝ} (lo : -1 ≤ C) (hi : C ≤ 1)
    (h : quadratic C α β γ δ = 0) : quartic C α β γ δ = 0 := by
  by_cases e : C = 1
  · simp [quartic, e]
  by_cases f : C = -1
  · simp [quartic, f]
  rw [quadratic_zero lo hi, ite_eq_right e, ite_eq_right f] at h
  simp [quartic, h.1.1, h.2.1]

/-- Every null direction of the fixed-base form gives zero curvature
along the whole straight line in graph coordinates. -/
theorem graph_zero_iff {z : Anchor} (hz : z ∈ anchors) (α β γ δ : ℝ) :
    sec 0 0 (graph z hz α β γ δ) = 0 ↔ quadratic (dot z.1.1 z.1.2) α β γ δ = 0 := by
  obtain ⟨lo, hi⟩ := bounds hz
  have hQ := quadratic_nonneg lo hi α β γ δ
  have hR := quartic_nonneg (phase_unit hz.1 hz.2.1 hz.2.2.1 hz.2.2.2) α β γ δ
  rw [graph_formula hz, div_eq_zero_iff, or_iff_left (gram_pos hz α β γ δ).ne',
    add_eq_zero_iff_of_nonneg hQ hR]
  exact ⟨And.left, fun h ↦ ⟨h, quartic_vanishes lo hi h⟩⟩

end Hopf.Ambient.Slope
