import Hopf.Scaled

/-!
# Polynomial coefficient bounds from the local expansion

Both estimates use the same local displacement. Coercivity controls its weighted square by
the initial value, and the two phase identities determine the centers of the error intervals.
-/

namespace Hopf

private theorem linear_bound {t w d m l : ℝ} (ht : 0 < t) (hu : t ≤ 1)
    (hl : Within l 0 (m * (t^2*w + t^4*d + w^2 + d^2))) :
    t^8*l^2 ≤ 4*m^2 * (t^12*(w^2 + t^4*d^2) + (w^2 + t^4*d^2)^2) := by
  have sq := sq_le_sq' (by simpa only [zero_sub] using hl.1) (by simpa only [zero_add] using hl.2)
  have four (x y z u : ℝ) : (x+y+z+u)^2 ≤ 4*(x^2+y^2+z^2+u^2) := by
    nlinarith only [sq_nonneg (x-y), sq_nonneg (z-u), sq_nonneg (x+y-z-u)]
  have quartic : t^8*w^4 + t^8*d^4 ≤ (w^2 + t^4*d^2)^2 := by
    have hw := mul_le_mul_of_nonneg_right (pow_le_one₀ (n := 8) ht.le hu)
      (show 0 ≤ w^4 by positivity)
    have hwd : 0 ≤ w^2*(t^4*d^2) := by positivity
    linarith only [hw, hwd]
  calc
    t^8*l^2 ≤ t^8 * (m * (t^2*w + t^4*d + w^2 + d^2))^2 :=
      mul_le_mul_of_nonneg_left sq (by positivity)
    _ = (t^8*m^2) * (t^2*w + t^4*d + w^2 + d^2)^2 := by ring
    _ ≤ (t^8*m^2) * (4*((t^2*w)^2 + (t^4*d)^2 + (w^2)^2 + (d^2)^2)) :=
      mul_le_mul_of_nonneg_left (four _ _ _ _) (by positivity)
    _ = 4*m^2 * (t^12*(w^2 + t^4*d^2) + (t^8*w^4 + t^8*d^4)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add_right quartic _) (by positivity)

private theorem scalar_bound {t w d m i : ℝ} (ht : 0 < t) (hu : t ≤ 1)
    (hi : Within i (16*t^3) (m * (t^4 + w + d))) :
    t^4*(i - 16*t^3)^2 ≤ 3*m^2 * (t^12 + (w^2 + t^4*d^2)) := by
  have sq : (i - 16*t^3)^2 ≤ (m * (t^4 + w + d))^2 :=
    sq_le_sq' (by linarith only [hi.1]) (by linarith only [hi.2])
  have three (x y z : ℝ) : (x+y+z)^2 ≤ 3*(x^2+y^2+z^2) := by
    linarith only [sq_nonneg (x-y), sq_nonneg (y-z), sq_nonneg (x-z)]
  have hw : t^4*w^2 ≤ w^2 := by
    simpa using mul_le_mul_of_nonneg_right (pow_le_one₀ (n := 4) ht.le hu) (sq_nonneg w)
  calc
    t^4*(i - 16*t^3)^2 ≤ t^4 * (m * (t^4 + w + d))^2 :=
      mul_le_mul_of_nonneg_left sq (by positivity)
    _ = (t^4*m^2) * (t^4 + w + d)^2 := by ring
    _ ≤ (t^4*m^2) * (3*((t^4)^2 + w^2 + d^2)) :=
      mul_le_mul_of_nonneg_left (three _ _ _) (by positivity)
    _ = 3*m^2 * (t^12 + (t^4*w^2 + t^4*d^2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add_right (add_le_add_left hw _) _) (by positivity)

/-- Each local expansion gives both scaled estimates, with one constant for both coefficients. -/
theorem scaled_of_local {a m t b l i : ℝ} (hc : Constants a m) (ht : 0 < t)
    (hu : t ≤ 1) (hs : 2*m*t ≤ 1) (h : Local a m t b l i) :
    Scaled ((4*m/a)^2) t b l i := by
  obtain ⟨z, w, d, μ, ν, _, _, lo, hi, red, hl, hi₂⟩ := h
  rw [Phase.tiltTerm_zero] at hl
  rw [Phase.scalarTerm_eq] at hi₂
  let E := w^2 + t^4*d^2
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hco : a*E ≤ b := coercivity hc ht hs z lo hi red
  have ha := hc.pos
  have ha₁ : a ≤ 1 := by linarith only [hc.small]
  have hae : 0 ≤ a*E := mul_nonneg ha.le hE
  have hb : 0 ≤ b := hae.trans hco
  have hlin : a^2*E ≤ b := calc
    _ = a*(a*E) := by ring
    _ ≤ 1*(a*E) := mul_le_mul_of_nonneg_right ha₁ hae
    _ = a*E := one_mul _
    _ ≤ b := hco
  have hquad := (sq_le_sq₀ hae hb).2 hco
  have htime := mul_le_mul_of_nonneg_left hlin (show 0 ≤ t^12 by positivity)
  have hfirst : a^2 * (t^12*E + E^2) ≤ b*(2*t^12+b) := by
    linarith only [htime, hquad, mul_nonneg hb (pow_nonneg ht.le 12)]
  have ha₂ : a^2 ≤ 1 := pow_le_one₀ ha.le ha₁
  have hsecond : a^2 * (t^12 + E) ≤ t^12 + b := by
    linarith only [hlin, mul_le_mul_of_nonneg_right ha₂ (pow_nonneg ht.le 12)]
  have scale {p q r s : ℝ} (h : p ≤ r*s) (hr : 0 ≤ r) (hk : r ≤ (4*m)^2)
      (hs : a^2*s ≤ q) (hq : 0 ≤ q) : p ≤ (4*m/a)^2*q := by
    rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos ha)]
    calc
      p*a^2 ≤ (r*s)*a^2 := mul_le_mul_of_nonneg_right h (sq_nonneg _)
      _ = r*(a^2*s) := by ring
      _ ≤ r*q := mul_le_mul_of_nonneg_left hs hr
      _ ≤ (4*m)^2*q := mul_le_mul_of_nonneg_right hk hq
  constructor
  · rw [mul_assoc]
    exact scale (linear_bound ht hu hl) (by positivity) (by linarith only [sq_nonneg m])
      hfirst (by positivity)
  · exact scale (scalar_bound ht hu hi₂) (by positivity) (by linarith only [sq_nonneg m])
      hsecond (by positivity)

end Hopf
