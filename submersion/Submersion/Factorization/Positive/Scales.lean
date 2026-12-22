module

public import Submersion.Factorization.Positive.Geometry
public import Submersion.Factorization.Positive.Shape

/-!
# Extracting the normalized scalar data from the Hilbert jet

The positive scale D is half the second derivative of the squared norm,
increased by four times the length times the quartic error scale.
Three evaluations of the repaired cubic give the normalized bounds.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Factorization.Positive

namespace Jet

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  (J : Jet H) (L θ : ℝ)

def D := J.A + 4*L*J.s
def speed := √(J.D L)
def ratio := L*J.s / J.speed L ^ 2
def radial := J.v / J.speed L
def cubic := J.B / (L * J.speed L)
def fourthScale := J.C / L^2
def drift := θ*J.s / (L * J.speed L)
def Ddot := 3*J.B + 4*(θ*J.s + L*J.v)

structure Budget : Prop extends J.Bounds L where
  size : J.s ≤ L^2
  slope : θ^2 ≤ 4*L

variable {J L θ}

namespace Bounds

theorem floor (h : J.Bounds L) : J.v^2 + J.b^2 + 2*L*J.s ≤ J.D L := by
  rw [D, h.A_eq]
  linarith only [mul_le_mul_of_nonneg_left h.radial h.sp.le]

theorem D_pos (h : J.Bounds L) : 0 < J.D L := by
  have p := h.pos
  have s := h.sp
  exact lt_of_lt_of_le (by positivity) h.floor

theorem speed_pos (h : J.Bounds L) : 0 < J.speed L := Real.sqrt_pos.mpr h.D_pos

theorem sq (h : J.Bounds L) : J.speed L ^ 2 = J.D L := Real.sq_sqrt h.D_pos.le

theorem A_scale (h : J.Bounds L) : J.A = J.speed L^2 - 4*L*J.s := by
  rw [h.sq, D, add_sub_cancel_right]

theorem v_scale (h : J.Bounds L) : J.v = J.radial L * J.speed L :=
  (div_mul_cancel₀ _ h.speed_pos.ne').symm

theorem B_scale (h : J.Bounds L) : J.B = J.cubic L * (L * J.speed L) :=
  (div_mul_cancel₀ _ (mul_pos h.pos h.speed_pos).ne').symm

theorem ratio_pos (h : J.Bounds L) : 0 < J.ratio L :=
  div_pos (mul_pos h.pos h.sp) (sq_pos_of_pos h.speed_pos)

theorem ratio_le (h : J.Bounds L) : J.ratio L ≤ 1 := by
  rw [ratio, div_le_one (sq_pos_of_pos h.speed_pos), h.sq]
  linarith only [h.floor, mul_pos h.pos h.sp, sq_nonneg J.v, sq_nonneg J.b]

theorem radial_le (h : J.Bounds L) : |J.radial L| ≤ 1 := by
  rw [Jet.radial, abs_div, abs_of_pos h.speed_pos, div_le_one h.speed_pos]
  apply abs_le_of_sq_le_sq _ h.speed_pos.le
  rw [h.sq]
  linarith only [h.floor, mul_pos h.pos h.sp, sq_nonneg J.b]

theorem at_scale (h : J.Bounds L) (y : ℝ) :
    0 ≤ J.ratio L ^ 2 + 2*J.ratio L*J.radial L*y + (1-4*J.ratio L)*y^2 +
      J.cubic L*y^3 + 2*y^4 := by
  have p := h.pos
  have d := h.speed_pos
  have e := h.trace_cubic (y*J.speed L/L)
  rw [J.f_eq, J.z_eq, h.v_scale, h.A_scale, h.B_scale] at e
  refine (div_nonneg (mul_nonneg (sq_nonneg L) e) (show 0 ≤ J.speed L^4 by positivity)).trans_eq ?_
  unfold ratio
  field_simp

theorem at_slope (h : J.Bounds L) :
    0 ≤ 1 - J.radial L ^ 2 - 4 * J.ratio L * J.radial L ^ 2 -
      J.ratio L * J.cubic L * J.radial L ^ 3 + 2 * J.ratio L ^ 2 * J.radial L ^ 4 := by
  have p := h.ratio_pos
  have e := h.at_scale (-(J.ratio L)*J.radial L)
  apply (mul_le_mul_iff_of_pos_left (sq_pos_of_pos p)).mp
  rw [mul_zero]
  exact e.trans_eq (by ring)

theorem shape (h : J.Bounds L) : Shape (J.ratio L) (J.radial L) (J.cubic L) := by
  refine ⟨h.ratio_pos, h.ratio_le, h.radial_le,
    cubic_bound h.ratio_pos.le h.ratio_le h.radial_le ?_ ?_, h.at_slope⟩
  · linarith only [h.at_scale 1]
  · linarith only [h.at_scale (-1)]

theorem fourth_scale (h : J.Bounds L) : |J.fourthScale L| ≤ 16 := by
  rw [fourthScale, abs_div, abs_of_nonneg (sq_nonneg L), div_le_iff₀ (sq_pos_of_pos h.pos)]
  exact h.fourth_bound

end Bounds

namespace Budget

theorem drift_le (h : J.Budget L θ) : |J.drift L θ| ≤ 2 := by
  have b := h.toBounds
  have p := b.pos
  have s := b.sp
  have d := b.speed_pos
  rw [drift, abs_div, abs_of_pos (mul_pos p d), div_le_iff₀ (mul_pos p d)]
  apply abs_le_of_sq_le_sq _ (by positivity)
  have le : J.s ≤ L^2 := h.size
  have e : L * J.s ≤ J.speed L^2 := by
    rw [b.sq]
    linarith only [b.floor, mul_pos p s, sq_nonneg J.v, sq_nonneg J.b]
  linarith only [mul_le_mul_of_nonneg_right h.slope (sq_nonneg J.s),
    mul_le_mul_of_nonneg_left le (mul_pos p s).le, mul_le_mul_of_nonneg_left e (sq_nonneg L)]

theorem Ddot_scale (h : J.Budget L θ) :
    J.Ddot L θ = L * J.speed L * rate (J.radial L) (J.cubic L) (J.drift L θ) := by
  have p := h.pos
  have d := h.speed_pos
  unfold Ddot rate drift
  rw [h.toBounds.v_scale, h.toBounds.B_scale]
  field_simp
  ring

end Budget
end Jet

end Submersion.Factorization.Positive
