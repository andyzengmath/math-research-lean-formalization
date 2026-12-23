import Std

/-!
# Uniform estimates in the two parameters

In the notation of the paper put t = τ, q = |r|, w = |ω| and d = |η|.
The quantity being estimated is 9 F = 18 sec. No division by q or by a
coordinate distance occurs. All constants may be chosen before t and r.
-/

namespace Hopf

open Std Lean.Grind

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R]
  [OrderedRing R]

/-- A positive coercivity constant and a common upper bound for the error constants. -/
structure Constants (a m : R) : Prop where
  pos : 0 < a
  small : 2*a ≤ 1
  large : 16 ≤ m

/-- Sufficient inequalities on the parameters and on the final error constant. -/
structure Window (a m k t q : R) : Prop extends Constants a m where
  loss : a * (k - 2*m) = 4*m^2
  time : 0 < t
  unit : t ≤ 1
  smallTime : k*t < 1
  error : 2*m*t ≤ 1
  radius : 0 < q
  scale : q ≤ t^4
  absorb : 4*m*q ≤ a*t^4

open OrderedRing (mul_pos mul_nonneg mul_le_mul_of_nonneg_right mul_le_mul_of_nonneg_left
  sq_nonneg)

private theorem powers {t : R} (ht : 0 < t) (h : t ≤ 1) :
    0 < t^2 ∧ 0 < t^3 ∧ 0 < t^4 ∧ t^4 ≤ t^2 ∧ t^2 ≤ 1 ∧ t^3 ≤ 1 := by
  have p := mul_pos ht ht
  have pp := mul_pos p ht
  have ppp := mul_pos p p
  have h₁ := mul_le_mul_of_nonneg_right h (Std.le_of_lt ht)
  have h₂ := mul_le_mul_of_nonneg_right h (Std.le_of_lt p)
  have h₃ := mul_le_mul_of_nonneg_right h (Std.le_of_lt pp)
  grind

/-- Pick one wedge, one interval and one error constant for both signs. -/
theorem choose_window {a m δ : R} (h : Constants a m) (hδ : 0 < δ) :
    ∃ ε c k : R, 0 < ε ∧ ε ≤ δ ∧ 0 < c ∧ 0 < k ∧
      ∀ t q : R, 0 < t → t < ε → 0 < q → q ≤ c*t^4 → Window a m k t q := by
  obtain ⟨ha, ha', hm⟩ := h
  let k := 2*m + 4*m^2*a⁻¹
  let c := a*(4*m)⁻¹
  have haInv := Field.IsOrdered.inv_pos_iff.mpr ha
  have h4 : 0 < 4*m := by grind
  have hc := mul_pos ha (Field.IsOrdered.inv_pos_iff.mpr h4)
  have keq : a * (k - 2*m) = 4*m^2 := by
    have := Field.mul_inv_cancel (Preorder.ne_of_gt ha)
    unfold k
    grobner
  have ceq : 4*m*c = a := by
    have := Field.mul_inv_cancel (Preorder.ne_of_gt h4)
    unfold c
    grobner
  have hc' : c ≤ 1 := by
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left h4).mp
    grind
  have hk : 2*m ≤ k := by
    have := mul_nonneg (sq_nonneg (a := m)) (Std.le_of_lt haInv)
    unfold k
    grind
  have kp : 0 < k := by grind
  have limit : 0 < k⁻¹ := Field.IsOrdered.inv_pos_iff.mpr kp
  have existsSmall : ∃ ε : R, 0 < ε ∧ ε ≤ δ ∧ ε ≤ k⁻¹ := by
    by_cases hd : δ ≤ k⁻¹
    · exact ⟨δ, hδ, by grind, hd⟩
    · exact ⟨k⁻¹, limit, by grind, by grind⟩
  obtain ⟨ε, pos, hδ', bound⟩ := existsSmall
  refine ⟨ε, c, k, pos, hδ', hc, kp, ?_⟩
  intro t q ht ht' hq hq'
  have kt := OrderedRing.mul_lt_mul_of_pos_left (Std.lt_of_lt_of_le ht' bound) kp
  rw [Field.mul_inv_cancel (Preorder.ne_of_gt kp)] at kt
  have mt := mul_le_mul_of_nonneg_right hk (Std.le_of_lt ht)
  have t1 := mul_le_mul_of_nonneg_right (show 1 ≤ k by grind) (Std.le_of_lt ht)
  have ts : t ≤ 1 := by grind
  have t4 := Std.le_of_lt (powers ht ts).2.2.1
  have q4 := mul_le_mul_of_nonneg_right hc' t4
  have aq := mul_le_mul_of_nonneg_left hq' (Std.le_of_lt h4)
  have aq' : 4*m*(c*t^4) = a*t^4 := by rw [← Semiring.mul_assoc, ceq]
  exact ⟨⟨ha, ha', hm⟩, keq, ht, ts, kt, by grind, hq, by grind, by grind⟩

/-- Sum of the linear, quadratic and cubic Taylor error bounds of (6.4) and (6.6). -/
def cost (m t q w d : R) : R :=
  q*(m*(t^2*w + t^4*d + w^2 + d^2)) + q^2*(m*(t^4 + w + d)) + m*q^3

private theorem young {a m k : R} (ha : 0 < a) (hk : a*(k - 2*m) = 4*m^2)
    (x u : R) : 4*m*x*u ≤ a*x^2 + (k - 2*m)*u^2 := by
  have hs := sq_nonneg (a := a*x - 2*m*u)
  have prod : a*((k - 2*m)*u^2) = 4*m^2*u^2 := by rw [← Semiring.mul_assoc, hk]
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left ha).mp
  grind

/-- Completion of the two weighted squares in the proof of Theorem I. -/
theorem absorb_errors {a m k t q : R} (h : Window a m k t q)
    {w d : R} (hw : 0 ≤ w) (hd : 0 ≤ d) :
    4 * cost m t q w d ≤ 3*a*(w^2 + t^4*d^2) + 4*k*q^2*t^4 := by
  have ht := powers h.time h.unit
  have hq := Std.le_of_lt h.radius
  have hm : 0 ≤ m := by have := h.large; grind
  have mq := mul_nonneg hm hq
  have mq2 := mul_nonneg mq hq
  have hqw := mul_le_mul_of_nonneg_right
    (show q ≤ t^2 by have := h.scale; grind) (mul_nonneg mq hw)
  have hqd := mul_le_mul_of_nonneg_right h.scale (mul_nonneg mq hd)
  have htail := mul_le_mul_of_nonneg_right h.scale mq2
  have ta := mul_le_mul_of_nonneg_left (show t^4 ≤ 1 by grind) (Std.le_of_lt h.pos)
  have aw := mul_le_mul_of_nonneg_right
    (show 4*m*q ≤ a by have := h.absorb; grind) (sq_nonneg (a := w))
  have ad := mul_le_mul_of_nonneg_right h.absorb (sq_nonneg (a := d))
  have yw := young h.pos h.loss w (q*t^2)
  have yd := young h.pos h.loss (t^2*d) (q*t^2)
  unfold cost
  grind

/-- The bound away from the torus already dominates the whole leading term. -/
theorem off_tube {a m k t q : R} (h : Window a m k t q) :
    16*q^2*t^3 ≤ a*t^4 - m*q := by
  have ht := powers h.time h.unit
  have hq := Std.le_of_lt h.radius
  have q1 : q ≤ 1 := by have := h.scale; grind
  have h₂ := mul_le_mul_of_nonneg_right q1 hq
  have h₃ := mul_le_mul_of_nonneg_right ht.2.2.2.2.2 (sq_nonneg (a := q))
  have h₄ := mul_le_mul_of_nonneg_right h.large hq
  have := h.absorb
  grind

end Hopf
