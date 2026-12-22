module

public import Submersion.Factorization.Positive.Momentum
public import Submersion.Factorization.Positive.Selection
public import Mathlib.Tactic.Module

/-!
# Estimates for the two rotated accelerations

With angular speed ω the cosine and sine multiply the same two vectors
w'' − ω² w and 2 ω w' + ω' w. The radial component of the latter is
the derivative of the selected momentum divided by the length.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Factorization.Positive

open scoped InnerProductSpace

namespace Jet

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (J : Jet H) (L θ : ℝ)

def momentum := adjust (J.Q L) J.area
def momentumRate := adjustRate (J.Q L) J.area (J.Qdot L θ) J.areaRate
def omega := J.momentum L / J.f
def omegaRate := (J.momentumRate L θ * J.f - J.momentum L * (2*J.z)) / J.f^2
def direct := J.acceleration - (J.omega L)^2 • J.value
def mixed := (2*J.omega L) • J.velocity + J.omegaRate L θ • J.value

variable {J L θ}

namespace Bounds

theorem fp (h : J.Bounds L) : 0 < J.f := J.f_eq.symm ▸ sq_pos_of_pos h.sp

theorem area_sq (h : J.Bounds L) : J.area = (J.s*J.b)^2 := by rw [mul_pow, h.area_eq]

theorem area_rate (h : J.Bounds L) : |J.areaRate| ≤ 4*(L*J.s)*(J.s*J.b) := by
  rw [h.areaRate_eq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2*J.s^2)]
  have b : |⟪J.side, J.T⟫_ℝ| ≤ J.b*(2*L) :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left h.T_bound J.bp)
  exact (mul_le_mul_of_nonneg_left b (by positivity)).trans_eq (by ring)

theorem selected (h : J.Bounds L) :
    |J.s^3*J.a - J.momentum L^2| ≤ 200*(L*J.s^3) ∧
    J.s*J.b*|J.momentum L| ≤ 200*(L*J.s^3) := by
  have p := h.pos
  have s := h.sp
  unfold momentum
  rw [h.area_sq]
  apply selection h.Q_pos (mul_nonneg s.le J.bp) (by positivity)
  · linarith only [mul_le_mul_of_nonneg_left h.radial (pow_pos s 3).le]
  · have b := h.radial_error
    rw [h.area_sq, mul_assoc (106:ℝ)] at b
    exact b
  · linarith only [mul_le_mul_of_nonneg_left h.coupling (pow_pos s 5).le]

theorem phase_cost (h : J.Bounds L) :
    |J.a - J.omega L^2*J.s| ≤ 200*L ∧ |J.omega L| * J.b ≤ 200*L := by
  have s := h.sp
  obtain ⟨a,b⟩ := h.selected
  constructor
  · apply (mul_le_mul_iff_of_pos_left (pow_pos s 3)).mp
    rw [← abs_of_pos (pow_pos s 3), ← abs_mul]
    have eq : J.s^3 * (J.a - J.omega L^2 * J.s) = J.s^3*J.a - J.momentum L^2 := by
      rw [omega, J.f_eq]
      field_simp
    rw [eq, abs_of_pos (pow_pos s 3)]
    linarith only [a]
  · rw [omega, abs_div, abs_of_pos h.fp, J.f_eq]
    apply (mul_le_mul_iff_of_pos_left (pow_pos s 3)).mp
    have eq : J.s^3 * (|J.momentum L| / J.s^2 * J.b) = J.s*J.b*|J.momentum L| := by
      field_simp
    rw [eq]
    linarith only [b]

theorem direct_le (h : J.Bounds L) : ‖J.direct L‖ ≤ 202*L := by
  have eq : J.direct L = J.T + (J.a - J.omega L^2 * J.s) • J.line := by
    rw [direct, ← J.acc_eq, ← J.value_eq]
    module
  rw [eq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, h.unit, mul_one, Real.norm_eq_abs]
  linarith only [h.T_bound, h.phase_cost.1]

end Bounds

namespace Budget

theorem momentum_rate (h : J.Budget L θ) : |J.momentumRate L θ| ≤ 5004*(L*J.s) := by
  have b := h.toBounds
  rw [momentumRate, b.area_sq]
  exact adjust_rate b.Q_pos (mul_pos h.pos b.sp).le
    (by linarith only [h.Qdot_le]) b.area_rate

theorem mixed_eq (h : J.Budget L θ) :
    J.mixed L θ = (2*J.omega L) • J.side + (J.momentumRate L θ / J.s) • J.line := by
  have s := h.sp
  have eq : 2*J.omega L * J.v + J.omegaRate L θ * J.s = J.momentumRate L θ / J.s := by
    rw [omega, omegaRate, J.z_eq, J.f_eq]
    field_simp
    ring
  rw [mixed, ← J.vel_eq, ← J.value_eq, ← eq]
  module

theorem mixed_le (h : J.Budget L θ) : ‖J.mixed L θ‖ ≤ 5404*L := by
  have b := h.toBounds
  have rate : |J.momentumRate L θ| / J.s ≤ 5004*L := by
    rw [div_le_iff₀ b.sp]
    linarith only [h.momentum_rate]
  rw [h.mixed_eq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, b.unit, mul_one, show ‖J.side‖ = J.b from rfl,
    Real.norm_eq_abs, Real.norm_eq_abs,
    abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2), abs_div, abs_of_pos b.sp]
  linarith only [rate, b.phase_cost.2]

end Budget
end Jet

end Submersion.Factorization.Positive
