import Hopf.ProfileData

/-!
# The two slope blocks with their actual labels
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Reduction

open Cheeger Deformation Slope

open Profile

def slopeTerm (z : Anchor) (v : Four) : ℝ :=
  let C := dot z.1.1 z.1.2
  let S := dot z.2 (cross z.1.1 z.1.2)
  4 * (quadratic C v.1 v.2.1 v.2.2.1 v.2.2.2 +
    mixed C S (dot eA z.2) (dot eB z.2) v.1 v.2.1 v.2.2.1 v.2.2.2) + fixedCoefficient z

theorem slope_split (z : Anchor) (α β γ δ : ℝ) :
    let C := dot z.1.1 z.1.2
    let S := dot z.2 (cross z.1.1 z.1.2)
    slopeTerm z (α, β, γ, δ) =
      4 * slopeNumerator C S (dot eA z.2) α β +
      4 * slopeNumerator (-C) (-S) (dot eB z.2) γ δ := by
  dsimp only [slopeTerm, quadratic, mixed, fixedCoefficient, slopeNumerator]
  ring

/-- The factor nine converts the manuscript profile to the 18 sec convention. -/
theorem slope_minimum {z : Anchor} (hz : z ∈ anchors) (hc : |dot z.1.1 z.1.2| < 1) :
    (∀ v, 9 * normalProfile z ≤ slopeTerm z v) ∧
      ∃ u, slopeTerm z u = 9 * normalProfile z := by
  let C := dot z.1.1 z.1.2
  let S := dot z.2 (cross z.1.1 z.1.2)
  let a := dot eA z.2
  let b := dot eB z.2
  have hcir : C^2 + S^2 = 1 := phase_eq hz
  obtain ⟨hl,hu⟩ := abs_lt.mp hc
  have h₁ := slopeMinimum C S a hcir hl hu
  have h₂ := slopeMinimum (-C) (-S) b (by simpa only [neg_sq] using hcir)
    (neg_lt_neg hu)
    (by change -dot z.1.1 z.1.2 < 1; linarith only [hl])
  change (∀ v, 9 * (a^2 * j C + b^2 * j (-C)) ≤ slopeTerm z v) ∧ _
  constructor
  · rintro ⟨α, β, γ, δ⟩
    rw [slope_split]
    linarith only [h₁.2 α β, h₂.2 γ δ]
  · refine ⟨(alphaMin C S a, betaMin C S a, alphaMin (-C) (-S) b, betaMin (-C) (-S) b), ?_⟩
    rw [slope_split]
    unfold normalProfile
    linarith only [h₁.1, h₂.1]

theorem endpoint_values (z : Anchor) :
    (dot z.1.1 z.1.2 = 1 →
      normalProfile z = (dot eA z.2)^2 * (8/27) + (dot eB z.2)^2 * (40/27)) ∧
    (dot z.1.1 z.1.2 = -1 →
      normalProfile z = (dot eA z.2)^2 * (40/27) + (dot eB z.2)^2 * (8/27)) := by
  obtain ⟨h,k⟩ := seamValues (R := ℝ)
  constructor <;> intro e <;> simp only [normalProfile, e, neg_neg, h, k]

end Hopf.Ambient.Reduction
