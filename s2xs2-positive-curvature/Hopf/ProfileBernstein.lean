import Hopf.Profile
import Hopf.Analysis

/-! # The Bernstein certificate for the scalar curvature profile in Proposition 3.1 -/

namespace Hopf.Ambient.Reduction

namespace Bernstein

/-- The two rows for `105 * P(±z)`, ordered by increasing Bernstein index. -/
def positiveRow : List ℕ :=
  [203175, 286770, 407135, 545292, 632100, 546720, 245760, 33600]

def negativeRow : List ℕ :=
  [203175, 119580, 72755, 81678, 115164, 93400, 20160, 235200]

/-- Power coefficients of `Profile.P`, in increasing degree. -/
def powerCoefficients : List ℤ := [1935, 5573, 7354, -6326, -16721, -307, 8712, 100]

theorem power_expansion (z : ℝ) :
    Profile.P z = ∑ i ∈ Finset.range 8, (powerCoefficients.getD i 0 : ℝ) * z ^ i := by
  norm_num [Profile.P, powerCoefficients, List.getD, Finset.sum_range_succ]
  ring

/-- The degree-seven power-to-Bernstein conversion in the article, with its factor of 105. -/
def convertedCoefficient (s : ℚ) (k : ℕ) : ℚ :=
  105 * ∑ i ∈ Finset.range (k + 1),
    s ^ i * (powerCoefficients.getD i 0 : ℚ) * (k.choose i : ℚ) / (Nat.choose 7 i : ℚ)

theorem coefficient_rows : ∀ k : Fin 8,
    convertedCoefficient 1 k = (positiveRow.getD k.val 0 : ℚ) ∧
    convertedCoefficient (-1) k = (negativeRow.getD k.val 0 : ℚ) := by
  norm_num [Fin.forall_fin_succ, convertedCoefficient, Finset.sum_range_succ, Nat.choose,
    powerCoefficients, positiveRow, negativeRow, List.getD]

/-- The degree-seven Bernstein basis functions on the unit interval. -/
def weight (z : ℝ) (k : ℕ) : ℝ :=
  (Nat.choose 7 k : ℝ) * z ^ k * (1 - z) ^ (7 - k)

theorem weight_nonneg {z : ℝ} (lo : 0 ≤ z) (hi : z ≤ 1) (k : ℕ) : 0 ≤ weight z k :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg lo _))
    (pow_nonneg (sub_nonneg.mpr hi) _)

theorem weight_sum (z : ℝ) : ∑ k ∈ Finset.range 8, weight z k = 1 := by
  norm_num [Finset.sum_range_succ, weight, Nat.choose]
  ring

def combination (row : List ℕ) (z : ℝ) : ℝ :=
  ∑ k ∈ Finset.range 8, (row.getD k 0 : ℝ) * weight z k

theorem positive_identity (z : ℝ) : 105 * Profile.P z = combination positiveRow z := by
  norm_num [Profile.P, combination, positiveRow, List.getD, Finset.sum_range_succ, weight,
    Nat.choose]
  ring

theorem negative_identity (z : ℝ) : 105 * Profile.P (-z) = combination negativeRow z := by
  norm_num [Profile.P, combination, negativeRow, List.getD, Finset.sum_range_succ, weight,
    Nat.choose]
  ring

theorem row_bounds : ∀ k : Fin 8,
    20160 ≤ positiveRow.getD k.val 0 ∧ 20160 ≤ negativeRow.getD k.val 0 := by
  decide

private theorem combination_lower (row : List ℕ) (h : ∀ k : Fin 8, 20160 ≤ row.getD k.val 0)
    {z : ℝ} (lo : 0 ≤ z) (hi : z ≤ 1) : 20160 ≤ combination row z := by
  calc
    (20160 : ℝ) = 20160 * ∑ k ∈ Finset.range 8, weight z k := by rw [weight_sum, mul_one]
    _ = ∑ k ∈ Finset.range 8, 20160 * weight z k := by rw [Finset.mul_sum]
    _ ≤ combination row z := by
      apply Finset.sum_le_sum
      intro k hk
      have hentry := h ⟨k, Finset.mem_range.mp hk⟩
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hentry) (weight_nonneg lo hi k)

end Bernstein

open Bernstein

/-- Both halves of the closed interval satisfy the printed polynomial bound. -/
theorem polynomial_lower {C : ℝ} (lo : -1 ≤ C) (hi : C ≤ 1) : 192 ≤ Profile.P C := by
  rcases le_total 0 C with pos | neg
  · have h := combination_lower positiveRow (fun k ↦ (row_bounds k).1) pos hi
    linarith only [h, positive_identity C]
  · have h := combination_lower negativeRow (fun k ↦ (row_bounds k).2)
      (neg_nonneg.mpr neg) (show -C ≤ 1 by linarith)
    have he := negative_identity (-C)
    rw [neg_neg] at he
    linarith only [h, he]

/-- The denominator of `Profile.j` is positive and at most `216 * 7` on this interval. -/
theorem rational_lower {C : ℝ} (lo : -1 ≤ C) (hi : C ≤ 1) : 8/63 ≤ Profile.j C := by
  change (8 : ℝ) / 63 ≤ Profile.P C / (216 * (6 - C))
  apply (le_div_iff₀ (by linarith : 0 < 216 * (6 - C))).mpr
  linarith [polynomial_lower lo hi]

end Hopf.Ambient.Reduction
