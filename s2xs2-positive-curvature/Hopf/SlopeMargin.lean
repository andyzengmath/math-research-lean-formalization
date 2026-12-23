import Hopf.SlopeBlocks
import Hopf.TorusBound

/-!
# A uniform margin in the slope comparison

Retain a fixed fraction of the slope form when completing the square.
The formulas for the mixed coefficients in this file are the scalar
inputs of Proposition 3.1.
-/

noncomputable section
namespace Hopf.Ambient.Slope
open Profile Deformation

private theorem t0_upper {C : ℝ} (lo : -1 ≤ C) (hi : C ≤ 1) :
    t0 C ≤ 60 := by
  have h : |C| ≤ 1 := abs_le.mpr ⟨lo, hi⟩
  have ub (n : ℕ) : C^n ≤ 1 := by
    refine (le_abs_self _).trans ?_
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) h
  unfold t0
  linarith only [ub 5, ub 4, ub 3, sq_nonneg C, hi]

private theorem numerator_lower {C S : ℝ} (circle : C^2 + S^2 = 1) (μ a b : ℝ) :
    (2/7) * μ^2 ≤ slopeNumerator C S μ a b := by
  have lo : -1 ≤ C := by nlinarith [sq_nonneg S]
  have hi : C ≤ 1 := by nlinarith [sq_nonneg S]
  by_cases h : S = 0
  · have hQ : 0 ≤ slopeForm C a b := by
      have g := quadratic_nonneg lo hi a b 0 0
      simpa [quadratic, slopeForm] using g
    have k := mul_le_mul_of_nonneg_right (t0_lower C S circle) (sq_nonneg μ)
    simp only [slopeNumerator, ell1, ell2, h, zero_mul, zero_div, neg_zero, add_zero, mul_zero]
    linarith only [hQ, k]
  have l : -1 < C := by nlinarith [sq_pos_of_ne_zero h]
  have u : C < 1 := by nlinarith [sq_pos_of_ne_zero h]
  have k := mul_le_mul_of_nonneg_left (j_lower C S circle lo hi) (sq_nonneg μ)
  linarith only [k, (slopeMinimum C S μ circle l u).2 a b]

theorem numerator_margin {C S : ℝ} (circle : C^2 + S^2 = 1) (μ a b : ℝ) :
    slopeForm C a b / 512 + μ^2 / 7 ≤ slopeNumerator C S μ a b := by
  have lo : -1 ≤ C := by nlinarith [sq_nonneg S]
  have hi : C ≤ 1 := by nlinarith [sq_nonneg S]
  have k := mul_le_mul_of_nonneg_left (t0_upper lo hi) (sq_nonneg μ)
  have scaled := numerator_lower circle (512/511*μ) a b
  unfold slopeNumerator at scaled ⊢
  linarith only [k, scaled, sq_nonneg μ]

/-- The mixed column proposed in the article, in D,E order for the two labels. -/
def mixed (C S μ ν α β γ δ : ℝ) : ℝ :=
  μ*(ell1 C S*α + ell2 C S*β) + ν*(ell1 (-C) (-S)*γ + ell2 (-C) (-S)*δ)

theorem slope_margin {z : Anchor} (hz : z ∈ anchors) (α β γ δ : ℝ) :
    let C := dot z.1.1 z.1.2
    let S := dot z.2 (cross z.1.1 z.1.2)
    let L := mixed C S (dot eA z.2) (dot eB z.2) α β γ δ
    quadratic C α β γ δ / 128 + 4/7 * tiltSq z ≤
      4*(quadratic C α β γ δ + L) + fixedCoefficient z := by
  have circle := phase_unit hz.1 hz.2.1 hz.2.2.1 hz.2.2.2
  have h := numerator_margin circle (dot eA z.2) α β
  have k := numerator_margin (C := -dot z.1.1 z.1.2)
    (S := -dot z.2 (cross z.1.1 z.1.2)) (by simpa only [neg_sq] using circle)
    (dot eB z.2) γ δ
  simp only [slopeNumerator, fixedCoefficient, mixed, quadratic, tiltSq] at h k ⊢
  linarith only [h, k]

end Hopf.Ambient.Slope
