import Hopf.Scaled

/-!
# Absorbing scalar jet bounds

The two weighted distance bounds give both components of `Scaled` with a common constant.
-/

namespace Hopf.Ambient.Deformation

private theorem sq_jet_bound {x C a b c : ℝ} (h : |x| ≤ C * (a + b + c)) :
    x^2 ≤ 3 * C^2 * (a^2 + b^2 + c^2) := by
  have sum_sq : (a + b + c)^2 ≤ 3 * (a^2 + b^2 + c^2) := by
    linarith only [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
  calc
    x^2 = |x|^2 := (sq_abs x).symm
    _ ≤ (C * (a + b + c))^2 := pow_le_pow_left₀ (abs_nonneg x) h 2
    _ = C^2 * (a + b + c)^2 := mul_pow _ _ _
    _ ≤ C^2 * (3 * (a^2 + b^2 + c^2)) := mul_le_mul_of_nonneg_left sum_sq (sq_nonneg C)
    _ = _ := by ring

/-- Absorb the two scalar jet bounds into a single uniform scaled estimate. -/
theorem jet_absorption {C D : ℝ} (hc : 0 < C) (hd : 0 < D) :
    ∃ M : ℝ, 0 < M ∧ ∀ t b w s l i : ℝ, 0 < t → 0 ≤ b → 0 ≤ w → 0 ≤ s →
      t^4 * w^2 ≤ D * b → s^2 ≤ D * b →
      |l| ≤ C * (w^2 + t^2 * s + t^4 * w) →
      |i - 16*t^3| ≤ C * (t^4 + w) → Scaled M t b l i := by
  let K := 1 + D + D^2
  have hK : 0 < K := by dsimp [K]; positivity
  have h₁ : 1 ≤ K := by dsimp [K]; linarith only [hd, sq_nonneg D]
  have hD : D ≤ K := by dsimp [K]; linarith only [sq_nonneg D]
  have hD₂ : D^2 ≤ K := by dsimp [K]; linarith only [hd]
  refine ⟨3 * C^2 * K, by positivity, ?_⟩
  intro t b w s l i ht hb _hw _hs hw hs hl hi
  have coef : 0 ≤ 3 * C^2 := by positivity
  have t₁₂ : 0 ≤ t^12 := by positivity
  have wK := hw.trans (mul_le_mul_of_nonneg_right hD hb)
  have sK := hs.trans (mul_le_mul_of_nonneg_right hD hb)
  have wK₂ : (t^4 * w^2)^2 ≤ K * b^2 := calc
    _ ≤ (D * b)^2 := pow_le_pow_left₀ (by positivity) hw 2
    _ = D^2 * b^2 := mul_pow _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right hD₂ (sq_nonneg b)
  constructor
  · calc
      t^8 * l^2 ≤ t^8 * (3 * C^2 * ((w^2)^2 + (t^2 * s)^2 + (t^4 * w)^2)) :=
        mul_le_mul_of_nonneg_left (sq_jet_bound hl) (by positivity)
      _ = 3 * C^2 * ((t^4 * w^2)^2 + t^12 * s^2 + t^12 * (t^4 * w^2)) := by ring
      _ ≤ 3 * C^2 * (K * b^2 + t^12 * (K * b) + t^12 * (K * b)) :=
        mul_le_mul_of_nonneg_left (add_le_add (add_le_add wK₂
          (mul_le_mul_of_nonneg_left sK t₁₂)) (mul_le_mul_of_nonneg_left wK t₁₂)) coef
      _ = 3 * C^2 * K * b * (2*t^12 + b) := by ring
  · have hi₂ : (i - 16*t^3)^2 ≤ 3 * C^2 * ((t^4)^2 + w^2) := by
      have h : |i - 16*t^3| ≤ C * (t^4 + w + 0) := by simpa using hi
      simpa using sq_jet_bound h
    have timeK : t^12 ≤ K * t^12 := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right h₁ t₁₂
    calc
      t^4 * (i - 16*t^3)^2 ≤ t^4 * (3 * C^2 * ((t^4)^2 + w^2)) :=
        mul_le_mul_of_nonneg_left hi₂ (by positivity)
      _ = 3 * C^2 * (t^12 + t^4 * w^2) := by ring
      _ ≤ 3 * C^2 * (K * t^12 + K * b) := mul_le_mul_of_nonneg_left (add_le_add timeK wK) coef
      _ = 3 * C^2 * K * (t^12 + b) := by ring

end Hopf.Ambient.Deformation
