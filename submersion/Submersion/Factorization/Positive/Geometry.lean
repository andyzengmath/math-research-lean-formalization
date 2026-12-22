module

public import Submersion.Factorization.Positive.Point

/-!
# Dimension-free radial and transverse estimates

Only two directions at a time enter the estimates. Projections onto
the value and transverse velocity recover the scalar cubic. A third
projection controls the part of the acceleration normal to the line.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Factorization.Positive

open scoped InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

namespace Jet

def plane (J : Jet H) := direction J.side

theorem plane_le (J : Jet H) : ‖J.plane‖ ≤ 1 := direction_le _
theorem bp (J : Jet H) : 0 ≤ J.b := norm_nonneg _
theorem plane_eq (J : Jet H) : J.b • J.plane = J.side := recover _

namespace Bounds

variable {J : Jet H} {L : ℝ}

theorem simple_fourth (h : J.Bounds L) {e : H} (he : ‖e‖ ≤ 1) :
    |J.fourthForm e| ≤ L^2 :=
  (h.fourth e).trans (mul_le_of_le_one_right (sq_nonneg _)
    (pow_le_one₀ (norm_nonneg _) he))

theorem simple_repair (h : J.Bounds L) {e : H} (he : ‖e‖ ≤ 1) (x : ℝ) :
    0 ≤ quartic ⟪J.value, e⟫_ℝ ⟪J.velocity, e⟫_ℝ
      ⟪J.acceleration, e⟫_ℝ ⟪J.third, e⟫_ℝ (L^2) x := by
  have le := mul_le_of_le_one_right (sq_nonneg L) (pow_le_one₀ (norm_nonneg _) he (n := 2))
  have b := h.repair e x
  unfold quartic at b ⊢
  exact b.trans (add_le_add_right le _)

theorem radial (h : J.Bounds L) : -2*L ≤ J.a := by
  apply radial_bound (v := J.v) (c := ⟪J.third, J.line⟫_ℝ) h.sp h.pos
  intro x
  have r := h.simple_repair h.unit.le x
  rw [J.proj, h.inner_line, mul_one] at r
  exact r

theorem transverse (h : J.Bounds L) {e : H} (he : ‖e‖ ≤ 1)
    (orth : ⟪e, J.line⟫_ℝ = 0) : ⟪J.acceleration, e⟫_ℝ^2 ≤ 4*L^2 := by
  apply transverse_bound (b := ⟪J.velocity, e⟫_ℝ) (d := ⟪J.third, e⟫_ℝ)
  · simpa only [fourthForm, J.proj e, orth, mul_zero, zero_mul, zero_div, add_zero]
      using h.simple_fourth he
  · intro x
    simpa only [J.proj e, orth, mul_zero] using h.simple_repair he x

theorem perp_direction (w : H) (hw : ⟪w, J.line⟫_ℝ = 0) :
    ⟪direction w, J.line⟫_ℝ = 0 := by rw [direction, real_inner_smul_left, hw, mul_zero]

theorem T_bound (h : J.Bounds L) : ‖J.T‖ ≤ 2*L := by
  have p := h.pos
  have orth := perp_direction J.T h.T_orth
  have e : ⟪J.acceleration, direction J.T⟫_ℝ = ‖J.T‖ := by
    conv_lhs => lhs; rw [← J.acc_eq]
    rw [inner_add_left, project_self, real_inner_smul_left,
      real_inner_comm (direction J.T) J.line, orth, mul_zero, add_zero]
  have b := h.transverse (direction_le J.T) orth
  rw [e] at b
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ 2*L)).mp
  linarith only [b]

theorem plane_orth (h : J.Bounds L) : ⟪J.plane, J.line⟫_ℝ = 0 :=
  perp_direction J.side h.side_orth

theorem plane_vel (h : J.Bounds L) : ⟪J.velocity, J.plane⟫_ℝ = J.b := by
  conv_lhs => lhs; rw [← J.vel_eq]
  rw [inner_add_left, real_inner_smul_left, real_inner_comm J.plane J.line, h.plane_orth,
    mul_zero, add_zero]
  exact project_self _

theorem plane_fourth (h : J.Bounds L) :
    |⟪J.acceleration, J.plane⟫_ℝ^2/4 + J.b*⟪J.third, J.plane⟫_ℝ/3| ≤ L^2 := by
  simpa only [fourthForm, J.proj J.plane, h.plane_orth, h.plane_vel, mul_zero, zero_mul,
    zero_div, add_zero] using h.simple_fourth J.plane_le

theorem line_plane (h : J.Bounds L) (y : ℝ) : ‖J.line + y • J.plane‖^2 ≤ 1+y^2 := by
  rw [norm_add_sq_real, h.unit, real_inner_smul_right, real_inner_comm J.plane J.line,
    h.plane_orth, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have le := mul_le_of_le_one_right (sq_nonneg y)
    (pow_le_one₀ (norm_nonneg _) J.plane_le (n := 2))
  linarith only [le]

theorem coupling (h : J.Bounds L) : J.a*J.b^2 ≤ 20*(L*J.b^2+L^2*J.s) := by
  rcases J.bp.eq_or_lt with z | p
  · rw [← z]
    have s := h.sp
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add]
    positivity
  apply cross_bound (v := J.v) (c := ⟪J.third, J.line⟫_ℝ) h.sp h.pos p
    (h.transverse J.plane_le h.plane_orth) (abs_le.mp h.plane_fourth).1
  intro x y
  have r := h.repair (J.line + y • J.plane) x
  simp only [inner_add_right, real_inner_smul_right, J.proj J.line, J.proj J.plane,
    h.inner_line, h.plane_orth, h.plane_vel, mul_one, mul_zero, add_zero] at r
  exact r.trans (add_le_add_right (mul_le_mul_of_nonneg_left (h.line_plane y)
    (sq_nonneg L)) _)

theorem trace_cubic (h : J.Bounds L) (t : ℝ) :
    0 ≤ J.f + 2*J.z*t + J.A*t^2 + J.B*t^3 + 2*L^2*t^4 := by
  by_cases z : t = 0
  · simp [z, J.f_eq, sq_nonneg]
  have r := h.simple_repair h.unit.le t⁻¹
  have e := h.simple_repair J.plane_le t⁻¹
  have b := mul_nonneg (add_nonneg r e) (show 0 ≤ t^4 by positivity)
  have dot : ⟪J.velocity, J.acceleration⟫_ℝ = J.v * J.a +
      J.b * ⟪J.acceleration, J.plane⟫_ℝ := by
    rw [h.dot_acc]
    congr 1
    change ⟪J.side, J.acceleration - ⟪J.acceleration, J.line⟫_ℝ • J.line⟫_ℝ = _
    rw [← h.side_dot, ← J.plane_eq, real_inner_smul_left, real_inner_comm]
  apply b.trans_eq
  simp only [quartic, J.proj J.line, J.proj J.plane, h.inner_line, h.plane_orth, h.plane_vel,
    mul_one, mul_zero, J.f_eq, J.z_eq, h.A_eq, B, dot, J.proj J.third]
  unfold v a
  field_simp
  ring

theorem fourth_bound (h : J.Bounds L) : |J.C| ≤ 16*L^2 := by
  have proj := h.simple_fourth h.unit.le
  rw [fourthForm, J.proj, h.inner_line, mul_one] at proj
  have tangent := h.plane_fourth
  have acc : ⟪J.acceleration, J.acceleration⟫_ℝ = J.a^2 + ‖J.T‖^2 := by
    rw [T, norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, h.unit,
      one_pow, mul_one, Real.norm_eq_abs, sq_abs, real_inner_self_eq_norm_sq]
    unfold a
    ring
  have vel : ⟪J.velocity, J.third⟫_ℝ =
      J.b * ⟪J.third, J.plane⟫_ℝ + J.v * ⟪J.third, J.line⟫_ℝ := by
    conv_lhs => lhs; rw [← J.vel_eq, ← J.plane_eq]
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_comm J.third,
      real_inner_comm J.third J.line]
  have t := pow_le_pow_left₀ (norm_nonneg _) h.T_bound 2
  have m := h.transverse J.plane_le h.plane_orth
  rw [C, acc, vel, J.proj]
  unfold a v
  rw [abs_le] at tangent proj ⊢
  constructor <;> linarith only [t, m, proj, tangent, sq_nonneg ‖J.T‖,
    sq_nonneg ⟪J.acceleration, J.plane⟫_ℝ, sq_nonneg L]

end Bounds
end Jet

end Submersion.Factorization.Positive
