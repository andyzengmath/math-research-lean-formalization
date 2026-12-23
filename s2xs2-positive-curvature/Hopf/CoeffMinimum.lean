import Hopf.CoeffBlock

/-!
# Attained minimum of a single slope block
-/

noncomputable section

namespace Hopf.Ambient.Reduction.Auxiliary

private def kappa (c : ℝ) : ℝ := 3 * (5 + 2*c) / (2 - c)^3

private def rho (c : ℝ) : ℝ := (2 - c) * (8 + 5*c) / (3 * (2 + c) * (5 + 2*c))

private def tau (c s : ℝ) : ℝ := s * (14 + 11*c) / (12 * (2 + c) * (5 + 2*c))

private def pivot (c : ℝ) : ℝ := 2 * (1 + c) * (4 + c) / (3 * (2 + c)^2 * (5 + 2*c))

private def shift (c s : ℝ) : ℝ := s * (2 + 7*c + 2*c^2) / (8 * (1 + c) * (4 + c))

private theorem slopeBlock_squares {c s : ℝ} (hc : |c| < 1) (hs : c^2 + s^2 = 1)
    (d X Y : ℝ) :
    slopeBlock c s d X Y = d^2 * wulleWeight c +
      kappa c * (Y - rho c * X - d * tau c s)^2 + pivot c * (X + d * shift c s)^2 := by
  obtain ⟨hl, hu⟩ := abs_lt.mp hc
  have hm : 2 - c ≠ 0 := by linarith
  have hp : 2 + c ≠ 0 := by linarith
  have hq : 5 + 2*c ≠ 0 := by linarith
  have h₁ : 1 + c ≠ 0 := by linarith
  have h₄ : 4 + c ≠ 0 := by linarith
  have hqRev : 5 + c*2 ≠ 0 := by linarith
  have hs₂ : s^2 = 1 - c^2 := by linarith
  have hxx : (16 + 12*c - c^2) / (3*(2-c)*(2+c)^2) = pivot c + kappa c * (rho c)^2 := by
    unfold pivot kappa rho
    field_simp [hm, hp, hq]
    ring_nf
  have hxy : 2*(5*c+8) / ((2-c)^2*(2+c)) = 2 * kappa c * rho c := by
    unfold kappa rho
    field_simp [hm, hp, hq]
    ring_nf
  have hyy : (6*c+15) / (2-c)^3 = kappa c := by unfold kappa; ring
  have hx : s*(c^3 - 3*c^2 + 26*c + 24) / (6*(2-c)^2*(2+c)^2) =
      2 * kappa c * rho c * tau c s + 2 * pivot c * shift c s := by
    unfold kappa rho tau pivot shift
    field_simp [hm, hp, hq, h₁, h₄]
    ring_nf
  have hy : s*(11*c + 14) / (2*(2-c)^3*(2+c)) = 2 * kappa c * tau c s := by
    unfold kappa tau
    field_simp [hm, hp, hq]
    ring_nf
  let a₀ := (28 + 32*c + 10*c^2 - 5*c^3 - 2*c^4) / (48*(2+c)^2*(5+2*c))
  have hcenter : slopeCenter c = a₀ + kappa c * (tau c s)^2 := by
    unfold slopeCenter kappa tau
    dsimp only [a₀]
    simp only [div_pow, mul_pow, hs₂]
    field_simp [hm, hp, hq]
    ring_nf
  have hweight : a₀ = wulleWeight c + pivot c * (shift c s)^2 := by
    unfold wulleWeight pivot shift
    dsimp only [a₀]
    simp only [div_pow, mul_pow, hs₂]
    field_simp [hp, hq, h₁, h₄]
    ring_nf
  unfold slopeBlock slopeQuad slopeLinear
  rw [hxx, hxy, hyy, hx, hy, hcenter, hweight]
  ring

/-- The scalar slope block attains its global lower bound at a common pair of slopes. -/
theorem slopeBlock_min {c s : ℝ} (hc : |c| < 1) (hs : c^2 + s^2 = 1) (d : ℝ) :
    (∀ X Y : ℝ, d^2 * wulleWeight c ≤ slopeBlock c s d X Y) ∧
      ∃ X Y : ℝ, slopeBlock c s d X Y = d^2 * wulleWeight c := by
  obtain ⟨hl, hu⟩ := abs_lt.mp hc
  have hm : 0 < 2 - c := by linarith
  have hp : 0 < 2 + c := by linarith
  have hq : 0 < 5 + 2*c := by linarith
  have h₁ : 0 < 1 + c := by linarith
  have h₄ : 0 < 4 + c := by linarith
  have hk : 0 ≤ kappa c := by unfold kappa; positivity
  have ha : 0 ≤ pivot c := by unfold pivot; positivity
  constructor
  · intro X Y
    rw [slopeBlock_squares hc hs]
    linarith [mul_nonneg hk (sq_nonneg (Y - rho c * X - d * tau c s)),
      mul_nonneg ha (sq_nonneg (X + d * shift c s))]
  · let X := -(d * shift c s)
    refine ⟨X, rho c * X + d * tau c s, ?_⟩
    rw [slopeBlock_squares hc hs]
    dsimp only [X]
    ring

end Hopf.Ambient.Reduction.Auxiliary
