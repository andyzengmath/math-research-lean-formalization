module

public import Submersion.Factorization.Positive.Shear
public import Submersion.Factorization.Gram
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Pointwise jet data of a Hilbert-valued square root

The quantities s, v and a are the length, radial velocity and radial
component of the acceleration. The transverse parts need no derivatives
of a unit vector. All estimates use scalar projections.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Factorization.Positive

open scoped InnerProductSpace

theorem radial_bound {s v a c L : ℝ} (sp : 0 < s) (p : 0 < L)
    (pos : ∀ x, 0 ≤ quartic s v a c (L^2) x) : -2*L ≤ a := by
  have root (x : ℝ) (eq : s*x^2 + v*x = L) : 0 ≤ 2*L^2 + L*a + s*c/3*x := by
    have z := pos x
    rw [quartic, eq] at z
    linarith only [z, congrArg (fun r ↦ r*a) eq]
  let d := √(v^2+4*s*L)
  have dd : d^2 = v^2+4*s*L := Real.sq_sqrt (by positivity)
  have gt : |v| < d := Real.lt_sqrt_of_sq_lt (by rw [sq_abs]; nlinarith)
  have rp := root ((d-v)/(2*s)) (by field_simp; linarith only [dd])
  have rn := root ((-d-v)/(2*s)) (by field_simp; linarith only [dd])
  have xx : 0 < (d-v)/(2*s) := div_pos (by linarith [le_abs_self v]) (by positivity)
  have yy : (-d-v)/(2*s) < 0 := div_neg_of_neg_of_pos (by linarith [neg_le_abs v])
    (by positivity)
  apply (mul_le_mul_iff_of_pos_left p).mp
  rcases le_total (s*c/3) 0 with h | h
  · linarith only [rp, mul_nonpos_of_nonpos_of_nonneg h xx.le]
  · linarith only [rn, mul_nonpos_of_nonneg_of_nonpos h yy.le]

theorem transverse_bound {b T d L : ℝ} (h4 : |T^2/4 + b*d/3| ≤ L^2)
    (pos : ∀ x, 0 ≤ quartic 0 b T d (L^2) x) : T^2 ≤ 4*L^2 := by
  by_cases hz : b = 0
  · subst b
    linarith only [(abs_le.mp h4).2]
  have e := pos (-T/(2*b))
  unfold quartic at e
  have val : (0 * (-T / (2*b))^2 + b * (-T / (2*b)))^2 +
      0 * T * (-T / (2*b))^2 + (b*T+0*d/3) * (-T / (2*b)) + L^2 = L^2 - T^2/4 := by
    simp only [zero_mul, zero_div, zero_add, add_zero]
    field_simp
    ring
  linarith only [e, val]

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def direction (w : H) := ‖w‖⁻¹ • w

theorem direction_norm {w : H} (nz : w ≠ 0) : ‖direction w‖ = 1 := by
  rw [direction, norm_smul, Real.norm_of_nonneg (by positivity),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr nz)]

theorem direction_le (w : H) : ‖direction w‖ ≤ 1 := by
  by_cases nz : w = 0
  · simp [direction, nz]
  exact (direction_norm nz).le

theorem recover (w : H) : ‖w‖ • direction w = w := by
  by_cases nz : w = 0
  · simp [nz]
  exact smul_inv_smul₀ (norm_ne_zero_iff.mpr nz) w

theorem project_self (w : H) : ⟪w, direction w⟫_ℝ = ‖w‖ := by
  by_cases nz : w = 0
  · simp [nz]
  conv_lhs => lhs; rw [← recover w]
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq, direction_norm nz, one_pow, mul_one]

structure Jet (H : Type) where
  value : H
  velocity : H
  acceleration : H
  third : H
  fourth : H

namespace Jet

variable (J : Jet H)

def s := ‖J.value‖
def line := direction J.value
def v := ⟪J.velocity, J.line⟫_ℝ
def a := ⟪J.acceleration, J.line⟫_ℝ
def side := J.velocity - J.v • J.line
def T := J.acceleration - J.a • J.line
def b := ‖J.side‖

def f := ⟪J.value, J.value⟫_ℝ
def z := ⟪J.value, J.velocity⟫_ℝ
def A := ⟪J.velocity, J.velocity⟫_ℝ + ⟪J.value, J.acceleration⟫_ℝ
def B := ⟪J.velocity, J.acceleration⟫_ℝ + ⟪J.value, J.third⟫_ℝ / 3
def C := ⟪J.acceleration, J.acceleration⟫_ℝ + 4/3 * ⟪J.velocity, J.third⟫_ℝ +
  ⟪J.value, J.fourth⟫_ℝ / 3

def area := J.f * ⟪J.velocity, J.velocity⟫_ℝ - J.z^2
def areaRate := 2 * (J.f * ⟪J.velocity, J.acceleration⟫_ℝ - J.z * ⟪J.value, J.acceleration⟫_ℝ)

def fourthForm (e : H) :=
  ⟪J.acceleration, e⟫_ℝ^2 / 4 + ⟪J.velocity, e⟫_ℝ * ⟪J.third, e⟫_ℝ / 3 +
    ⟪J.value, e⟫_ℝ * ⟪J.fourth, e⟫_ℝ / 12

structure Bounds (L : ℝ) : Prop where
  nonzero : J.value ≠ 0
  pos : 0 < L
  repair : ∀ (e : H) (x : ℝ), 0 ≤ quartic ⟪J.value, e⟫_ℝ ⟪J.velocity, e⟫_ℝ
    ⟪J.acceleration, e⟫_ℝ ⟪J.third, e⟫_ℝ (L^2 * ‖e‖^2) x
  fourth : ∀ e : H, |J.fourthForm e| ≤ L^2 * ‖e‖^2

theorem f_eq : J.f = J.s^2 := real_inner_self_eq_norm_sq _
theorem value_eq : J.s • J.line = J.value := recover _
theorem vel_eq : J.side + J.v • J.line = J.velocity := sub_add_cancel _ _
theorem acc_eq : J.T + J.a • J.line = J.acceleration := sub_add_cancel _ _

theorem proj (e : H) : ⟪J.value, e⟫_ℝ = J.s * ⟪e, J.line⟫_ℝ := by
  conv_lhs => lhs; rw [← J.value_eq]
  rw [real_inner_smul_left, real_inner_comm]

theorem z_eq : J.z = J.s * J.v := J.proj _

variable {J} {L : ℝ}

namespace Bounds

theorem sp (h : J.Bounds L) : 0 < J.s := norm_pos_iff.mpr h.nonzero
theorem unit (h : J.Bounds L) : ‖J.line‖ = 1 := direction_norm h.nonzero
theorem inner_line (h : J.Bounds L) : ⟪J.line, J.line⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, h.unit, one_pow]

theorem perp (h : J.Bounds L) (w : H) : ⟪w - ⟪w, J.line⟫_ℝ • J.line, J.line⟫_ℝ = 0 := by
  rw [inner_sub_left, real_inner_smul_left, h.inner_line, mul_one, sub_self]

theorem side_orth (h : J.Bounds L) : ⟪J.side, J.line⟫_ℝ = 0 := h.perp _
theorem T_orth (h : J.Bounds L) : ⟪J.T, J.line⟫_ℝ = 0 := h.perp _

theorem side_dot (h : J.Bounds L) (w : H) :
    ⟪J.side, w⟫_ℝ = ⟪J.side, w - ⟪w, J.line⟫_ℝ • J.line⟫_ℝ := by
  rw [inner_sub_right, real_inner_smul_right, h.side_orth, mul_zero, sub_zero]

theorem velocity_sq (h : J.Bounds L) :
    ⟪J.velocity, J.velocity⟫_ℝ = J.v^2 + J.b^2 := by
  unfold b side
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, h.unit,
    one_pow, mul_one, Real.norm_eq_abs, sq_abs, real_inner_self_eq_norm_sq]
  unfold v
  ring

theorem dot_acc (h : J.Bounds L) :
    ⟪J.velocity, J.acceleration⟫_ℝ = J.v * J.a + ⟪J.side, J.T⟫_ℝ := by
  calc
    _ = ⟪J.side + J.v • J.line, J.acceleration⟫_ℝ := by rw [J.vel_eq]
    _ = _ := by
      rw [inner_add_left, real_inner_smul_left, real_inner_comm J.acceleration J.line,
        h.side_dot J.acceleration, add_comm]
      rfl

theorem A_eq (h : J.Bounds L) : J.A = J.v^2 + J.b^2 + J.s * J.a := by
  rw [A, h.velocity_sq, J.proj]
  rfl

theorem area_eq (h : J.Bounds L) : J.area = J.s^2 * J.b^2 := by
  rw [area, h.velocity_sq, J.f_eq, J.z_eq]
  ring

theorem areaRate_eq (h : J.Bounds L) : J.areaRate = 2 * J.s^2 * ⟪J.side, J.T⟫_ℝ := by
  rw [areaRate, h.dot_acc, J.f_eq, J.z_eq, J.proj, a]
  ring

end Bounds
end Jet

end Submersion.Factorization.Positive
