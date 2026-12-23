import Hopf.GraphRemainder
import Hopf.InteriorForm

/-!
# The first deformation on actual moving planes in the interior

The weighted polynomial retains a fixed fraction of the slope form at
all cosines. On any closed interior interval the latter dominates the
full squared slope norm, so the uniform relative error can be absorbed.
-/

noncomputable section
namespace Hopf.Ambient.Deformation
open Cheeger Slope

attribute [local irreducible] sec graphPlane

theorem graphPolynomial_lower {z : Anchor} (hz : z ∈ anchors) (t : ℝ) (w : Four) :
    graphQ z w / 128 + 4/7 * t^4 * tiltSq z ≤ graphPolynomial t z w := by
  by_cases h : t = 0
  · obtain ⟨lo, hi⟩ := bounds hz
    have hw : 0 ≤ graphQ z w := quadratic_nonneg lo hi _ _ _ _
    rw [h, graphPolynomial]
    norm_num
    linarith only [hw]
  let q := (t^2)⁻¹ • w
  have e : w = t^2 • q := (smul_inv_smul₀ (pow_ne_zero 2 h) w).symm
  have b : graphQ z q / 128 + 4/7 * tiltSq z ≤
      4 * (graphQ z q + graphL z q) + fixedCoefficient z :=
    slope_margin hz q.1 q.2.1 q.2.2.1 q.2.2.2
  rw [graphPolynomial, e, graphQ_smul, graphL_smul]
  linarith only [mul_le_mul_of_nonneg_left b (show 0 ≤ t^4 by positivity)]

private theorem weight_vanish (z : Anchor) (t : ℝ) (w : Four) :
    ‖w‖^2 + t^4 * tiltSq z = 0 ↔ w = 0 ∧ (t = 0 ∨ tiltSq z = 0) := by
  rw [add_eq_zero_iff_of_nonneg (sq_nonneg _) (mul_nonneg (by positivity) (tilt_nonneg z))]
  simp

private theorem polynomial_vanish (z : Anchor) (t : ℝ) (w : Four)
    (h : w = 0 ∧ (t = 0 ∨ tiltSq z = 0)) : graphPolynomial t z w = 0 := by
  rcases h with ⟨rfl, rfl | h⟩
  · simp [graphPolynomial, graphQ, quadratic, Profile.slopeForm]
  · obtain ⟨a, b⟩ := tilt_zero h
    simp [graphPolynomial, graphQ, quadratic, Profile.slopeForm, graphL, mixed,
      fixedCoefficient, a, b]

private theorem absorb_joint {m b Q T W P F B : ℝ} (h₀ : 0 ≤ m) (hm : m * W ≤ Q)
    (hb : b ≤ m/256) (hc : b ≤ 2/7) (hw : 0 ≤ W) (ht : 0 ≤ T)
    (hP : Q/128 + 4/7*T ≤ P) (he : |F - P| ≤ b * (W + T))
    (hB : |B - 4*Q| ≤ b*W) :
    b * (W + T) ≤ F ∧ B/2048 + T/4 ≤ F := by
  have w := mul_le_mul_of_nonneg_right hb hw
  have t := mul_le_mul_of_nonneg_right hc ht
  constructor
  · linarith only [hm, hP, (abs_le.mp he).1, w, t]
  · linarith only [hm, hP, (abs_le.mp he).1, (abs_le.mp hB).2, w, t, ht, mul_nonneg h₀ hw]

/-- Uniform lower bound and zero criterion on a common neighborhood of the zero slope,
for every pair of sphere points whose cosine lies in the chosen closed interior interval. -/
theorem interior_graph_estimate {c : ℝ} (hc : 0 ≤ c) (hu : c < 1) :
    ∃ b δ : ℝ, 0 < b ∧ 0 < δ ∧ ∀ t, |t| < δ → Admissible t 0 ∧
      ∀ (z : Anchor) (hz : z ∈ anchors), |dot z.1.1 z.1.2| ≤ c →
        ∀ w : Four, ‖w‖ < δ^2 →
          b * (‖w‖^2 + t^4 * tiltSq z) ≤ 18 * sec t 0 (graphPlane z hz w) ∧
          18 * sec 0 0 (graphPlane z hz w) / 2048 + t^4 * tiltSq z / 4 ≤
            18 * sec t 0 (graphPlane z hz w) ∧
          (sec t 0 (graphPlane z hz w) = 0 ↔ w = 0 ∧ (t = 0 ∨ tiltSq z = 0)) := by
  obtain ⟨m, hm, bound⟩ := interior_form hc hu
  let b := min (m/256) (2/7)
  have hb : 0 < b := by unfold b; positivity
  obtain ⟨δ, hd, h⟩ := graph_uniform hb
  refine ⟨b, δ, hb, hd, fun t ht ↦ ⟨(h t ht).1, ?_⟩⟩
  intro z hz hC w hw
  have e := (h t ht).2 z hz w hw
  have q : m * ‖w‖^2 ≤ graphQ z w := bound _ hC w
  have T : 0 ≤ t^4 * tiltSq z := mul_nonneg (by positivity) (tilt_nonneg z)
  have g := graphPolynomial_lower hz t w
  rw [mul_assoc (4/7 : ℝ) (t^4)] at g
  have e₀ := (h 0 (by rwa [abs_zero])).2 z hz w hw
  norm_num [graphPolynomial] at e₀
  obtain ⟨lower, compare⟩ :=
    absorb_joint hm.le q (min_le_left _ _) (min_le_right _ _) (sq_nonneg _) T g e e₀
  refine ⟨lower, compare, ?_⟩
  rw [← weight_vanish]
  constructor
  · intro zero
    rw [zero, mul_zero] at lower
    exact le_antisymm (nonpos_of_mul_nonpos_right lower hb) (add_nonneg (sq_nonneg _) T)
  · intro zero
    rw [polynomial_vanish z t w ((weight_vanish z t w).mp zero), sub_zero, zero, mul_zero] at e
    exact (mul_eq_zero.mp (abs_nonpos_iff.mp e)).resolve_left (by norm_num)

end Hopf.Ambient.Deformation
