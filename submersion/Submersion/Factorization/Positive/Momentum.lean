module

public import Submersion.Factorization.Positive.Scales

/-!
# Scalar momentum and its first-order budget

For f = s² and z = f'/2 the raw discriminant f A − z² has derivative
3 f B. Subtracting the cubic correction controls this derivative even
when the radial velocity is large compared with the acceleration.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Factorization.Positive

def corrected (f z A B D L : ℝ) :=
  f*A - z^2 - B*z^3 / D^2 + 100*L^2*f^2 / D

def correctedRate (f z A B C D W L θ : ℝ) :=
  3*f*B - (C*z^3 + 3*B*z^2*A) / D^2 + 2*B*z^3*W / D^3 +
    100*((2*L*θ*f^2 + 4*L^2*f*z) / D - L^2*f^2*W / D^2)

namespace Jet

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  (J : Jet H) (L θ : ℝ)

def energy := corrected J.f J.z J.A J.B (J.D L) L
def energyRate := correctedRate J.f J.z J.A J.B J.C (J.D L) (J.Ddot L θ) L θ
def Q := √(J.energy L)
def Qdot := J.energyRate L θ / (2*J.Q L)

variable {J L θ}

namespace Bounds

theorem rescale (h : J.Bounds L) :
    J.energy L = J.s^2 * J.speed L^2 * rad (J.ratio L) (J.radial L) (J.cubic L) := by
  have p := h.speed_pos
  rw [energy, corrected, J.f_eq, J.z_eq, h.v_scale, h.A_scale, h.B_scale, ← h.sq]
  unfold rad ratio
  field_simp

theorem energy_pos (h : J.Bounds L) : 0 < J.energy L := by
  rw [h.rescale]
  exact mul_pos (mul_pos (sq_pos_of_pos h.sp) (sq_pos_of_pos h.speed_pos)) h.shape.rad_pos

theorem Q_pos (h : J.Bounds L) : 0 < J.Q L := Real.sqrt_pos.mpr h.energy_pos

theorem Q_sq (h : J.Bounds L) : J.Q L ^ 2 = J.energy L := Real.sq_sqrt h.energy_pos.le

theorem Q_scale (h : J.Bounds L) :
    (J.Q L / (J.s*J.speed L))^2 = rad (J.ratio L) (J.radial L) (J.cubic L) := by
  rw [div_pow, mul_pow, h.Q_sq, h.rescale, mul_comm (J.s^2 * _)]
  exact mul_div_cancel_right₀ _ (mul_pos (sq_pos_of_pos h.sp) (sq_pos_of_pos h.speed_pos)).ne'

/-- The shift by the geometric momentum leaves the radial acceleration. -/
theorem radial_error (h : J.Bounds L) :
    |J.Q L^2 - J.area - J.s^3*J.a| ≤ 106*L*J.s^3 := by
  have p := h.speed_pos
  have mul := mul_le_mul_of_nonneg_left h.shape.error
    (mul_nonneg (sq_nonneg J.s) (sq_nonneg (J.speed L)))
  rw [← abs_of_nonneg (mul_nonneg (sq_nonneg J.s) (sq_nonneg (J.speed L))),
    ← abs_mul, mul_sub, ← h.rescale,
    abs_of_nonneg (mul_nonneg (sq_nonneg J.s) (sq_nonneg (J.speed L)))] at mul
  have eq : J.s^2 * J.speed L^2 * (1 - 4*J.ratio L - J.radial L^2) =
      J.area + J.s^3*J.a := by
    have e := h.A_scale
    rw [h.A_eq] at e
    rw [h.area_eq, ratio, Jet.radial]
    field_simp
    linear_combination -J.s^2 * e
  rw [h.Q_sq, sub_sub, ← eq]
  refine mul.trans_eq ?_
  rw [ratio]
  field_simp

end Bounds

namespace Budget

theorem normalized_rate (h : J.Budget L θ) :
    J.energyRate L θ = J.s^2 * L * J.speed L *
      change (J.ratio L) (J.radial L) (J.cubic L) (J.fourthScale L) (J.drift L θ) := by
  have p := h.pos
  have d := h.speed_pos
  have e : J.C = J.fourthScale L * L^2 := (div_mul_cancel₀ _ (sq_pos_of_pos h.pos).ne').symm
  rw [energyRate, correctedRate, J.f_eq, J.z_eq, h.toBounds.v_scale, h.toBounds.A_scale,
    h.toBounds.B_scale, e, h.Ddot_scale, ← h.toBounds.sq]
  unfold change ratio drift
  field_simp
  ring

theorem Qdot_le (h : J.Budget L θ) : |J.Qdot L θ| ≤ 2500*L*J.s := by
  have b := h.toBounds
  have p := h.pos
  have s := b.sp
  have d := b.speed_pos
  have q := b.Q_pos
  have e := b.shape.change_bound (div_nonneg q.le (mul_pos s d).le) b.Q_scale
    b.fourth_scale h.drift_le
  rw [Qdot, abs_div, abs_of_pos (by positivity : 0 < 2*J.Q L), div_le_iff₀ (by positivity)]
  rw [h.normalized_rate, abs_mul, abs_of_pos (by positivity : 0 < J.s^2 * L * J.speed L)]
  refine (mul_le_mul_of_nonneg_left e (by positivity)).trans_eq ?_
  field_simp
  ring

end Budget
end Jet

end Submersion.Factorization.Positive
