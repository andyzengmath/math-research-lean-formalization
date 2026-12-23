import Hopf.SlopeCoordinates
import Hopf.Profile

/-!
# The two slope blocks and the residual square

The angular cosine can equal either endpoint. Only the sums and
differences of 3 and the cosine occur in the denominators here.
-/

noncomputable section
namespace Hopf.Ambient.Slope
open Profile

def quadratic (C α β γ δ : ℝ) : ℝ :=
  slopeForm C α β + slopeForm (-C) γ δ

def quartic (C α β γ δ : ℝ) : ℝ :=
  15/2 * (1-C^2) / (9-C^2)^2 * (α*β-γ*δ)^2

theorem channel_eq {C : ℝ} (lo : -1 ≤ C) (hi : C ≤ 1) (α β : ℝ) :
    let A := liftScale C α
    let B := liftScale (-C) β
    3/2 * channel C (A/2 + B) A = slopeForm C α β := by
  have hp : 0 < 3+C := by linarith
  have hm : 0 < 3-C := by linarith
  simp only [channel, liftScale, slopeForm, q11, q12, q22, sub_neg_eq_add]
  field_simp [hp, hm]
  ring

theorem residual_eq {C S : ℝ} (circle : C^2 + S^2 = 1) (α β γ δ : ℝ) :
    let A := liftScale C α
    let B := liftScale (-C) β
    let G := liftScale (-C) γ
    let H := liftScale C δ
    3/2 * (5/4 * ((A*B - G*H)/2 * S)^2) = quartic C α β γ δ := by
  have hc : 1-C^2 = S^2 := by linarith
  have h : 9-C^2 = (3-C)*(3+C) := by ring
  simp only [quartic, liftScale, sub_neg_eq_add, hc, h, div_eq_mul_inv, ← inv_pow, mul_inv_rev]
  ring

theorem quartic_nonneg {C S : ℝ} (circle : C^2 + S^2 = 1) (α β γ δ : ℝ) :
    0 ≤ quartic C α β γ δ := by
  rw [← residual_eq circle]
  positivity

private theorem block_nonneg {C : ℝ} (lo : -1 ≤ C) (hi : C ≤ 1) (a b : ℝ) :
    0 ≤ slopeForm C a b := by
  rw [← channel_eq lo hi]
  have : 0 ≤ 1-C := by linarith
  have : 0 < 3+C := by linarith
  unfold channel
  positivity

private theorem block_zero {C a b : ℝ} (lo : -1 ≤ C) (hi : C ≤ 1) :
    slopeForm C a b = 0 ↔ if C = 1 then a+b = 0 else a = 0 ∧ b = 0 := by
  by_cases h : C = 1
  · subst C
    have e : slopeForm (1 : ℝ) a b = 3/4*(a+b)^2 := by
      norm_num [slopeForm, q11, q12, q22]
      ring
    simp [e]
  rw [ite_eq_right h]
  rcases lo.eq_or_lt with e | he
  · subst C
    have e : slopeForm (-1 : ℝ) a b = 3 * (a/4+b)^2 + 3/64*a^2 + 9*(3*a/8+b)^2 := by
      norm_num [slopeForm, q11, q12, q22]
      ring
    rw [e]
    constructor
    · intro hz
      have ha : a = 0 := by
        nlinarith [sq_nonneg (a/4+b), sq_nonneg (3*a/8+b)]
      exact ⟨ha, by rw [ha] at hz; nlinarith⟩
    · rintro ⟨rfl, rfl⟩
      norm_num
  constructor
  · intro hz
    by_contra! hn
    exact (slopeForm_pos C a b he (lt_of_le_of_ne hi h)
      (or_iff_not_imp_left.mpr (fun ha ↦ hn (not_ne_iff.mp ha)))).ne' hz
  · rintro ⟨rfl, rfl⟩
    simp [slopeForm]

theorem quadratic_nonneg {C : ℝ} (lo : -1 ≤ C) (hi : C ≤ 1) (α β γ δ : ℝ) :
    0 ≤ quadratic C α β γ δ :=
  add_nonneg (block_nonneg lo hi α β) (block_nonneg (by linarith) (by linarith) γ δ)

theorem quadratic_zero {C α β γ δ : ℝ} (lo : -1 ≤ C) (hi : C ≤ 1) :
    quadratic C α β γ δ = 0 ↔
      (if C = 1 then α + β = 0 else α = 0 ∧ β = 0) ∧
      (if C = -1 then γ + δ = 0 else γ = 0 ∧ δ = 0) := by
  have lo' : -1 ≤ -C := by linarith
  have hi' : -C ≤ 1 := by linarith
  have h : (-C = 1) = (C = -1) := propext (by constructor <;> intro h <;> linarith)
  simp only [quadratic, add_eq_zero_iff_of_nonneg (block_nonneg lo hi α β)
    (block_nonneg lo' hi' γ δ), block_zero lo hi, block_zero lo' hi', h]

end Hopf.Ambient.Slope
