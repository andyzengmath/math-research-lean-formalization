import Hopf.Uniform
import Hopf.Analysis

/-!
# Two inequalities in the initial value and the two sheared coefficients

The coefficients are those of 18 times sectional curvature. The two positive
powers of t on the right have different multipliers. This forces the initial
value to be nonnegative, including where the second residual is zero.
-/

namespace Hopf

/-- Here b is the initial value, l the first derivative, and i half the second derivative. -/
def Scaled (M t b l i : ℝ) : Prop :=
  t^8 * l^2 ≤ M * b * (2*t^12 + b) ∧
    t^4 * (i - 16*t^3)^2 ≤ M * (t^12 + b)

variable {M K t b l i : ℝ}

theorem Scaled.nonneg (h : Scaled M t b l i) (hM : 0 < M) (ht : 0 < t) : 0 ≤ b := by
  have e : 0 ≤ t^12 + b := nonneg_of_mul_nonneg_right
    (le_trans (by positivity) h.2) hM
  have hp : 0 < 2*t^12 + b := by linarith [pow_pos ht 12]
  have ha : 0 ≤ M * b := nonneg_of_mul_nonneg_left (le_trans (by positivity) h.1) hp
  exact nonneg_of_mul_nonneg_right ha hM

theorem Scaled.mono (h : Scaled M t b l i) (hM : 0 < M) (ht : 0 < t) (hk : M ≤ K) :
    Scaled K t b l i := by
  have hb := h.nonneg hM ht
  exact ⟨h.1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk hb)
    (by positivity)), h.2.trans (mul_le_mul_of_nonneg_right hk (by positivity))⟩

end Hopf
