import Hopf.Absorption
import Hopf.Cancellation
import Hopf.Profile

/-!
# From the two Taylor expansions to the uniform minimum

The proof starts *before* the Young estimates in (6.7). Its geometric inputs
are explicit in 'Expansion'. The minimum is bracketed using a pointwise lower
bound and an actual upper test value, without assuming it exists.
-/

namespace Hopf

open Std Lean.Grind
open OrderedRing (mul_pos mul_nonneg mul_le_mul_of_nonneg_right mul_le_mul_of_nonneg_left
  sq_nonneg)

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R]
  [OrderedRing R] {X : Type}

/-- A signed number and its magnitude, without requiring a particular absolute value API. -/
def Magnitude (r q : R) : Prop := 0 < q ∧ (r = q ∨ r = -q)

/-- An error bound in the same field as the functions. -/
def Within (x y e : R) : Prop := y - e ≤ x ∧ x ≤ y + e

/-- The profile plus the transverse coercivity term in (2.5). The remainder on
the reduced locus still carries the squared tilt from the proof of Theorem II. -/
def Reduced (a m t w d μ ν c base : R) : Prop :=
  d^2 = μ^2 + ν^2 ∧
  a*w^2 + 9*t^4*(μ^2*Profile.j c + ν^2*Profile.j (-c)) - m*t^5*d^2 ≤ base

/-- The local expansion data at a point in the tube. 'base', 'l' and 'i' denote
the coefficients of degrees 0, 1 and 2 of 18 sec after the plane change.
The first two terms on the right in (6.6) arise after subtracting the
uncancelled tilt derivative. 'd' is the length of the support displacement. -/
def Local (a m t base l i : R) : Prop :=
  ∃ (z : Phase R) (w d μ ν : R),
    0 ≤ w ∧ 0 ≤ d ∧ -1 ≤ z.c ∧ z.c ≤ 1 ∧ Reduced a m t w d μ ν z.c base ∧
    Within l (z.tiltTerm t μ ν) (m*(t^2*w + t^4*d + w^2 + d^2)) ∧
    Within i (z.scalarTerm t) (m*(t^4 + w + d))

/-- Remainder in the ordinary Taylor expansion in r, uniform as t tends to zero. -/
def Taylor (f : R → R) (m δ base l i : R) : Prop :=
  ∀ r q, Magnitude r q → q < δ → Within (f r) (base + r*l + r^2*i) (m*q^3)

/-- Geometric prerequisites. X indexes planes or the frames representing them.
The constants are independent of the plane and of both parameters. The coefficients in
the tube are chosen before r. A single test point suffices. -/
structure Expansion (sec : R → R → X → R) (φ : R → X → X) (a m δ : R) : Prop where
  cover : ∀ t, 0 < t → t < δ → ∀ x,
    let f := fun r ↦ 18 * sec t r (φ r x)
    let base := 18 * sec t 0 x
    (a*t^4 ≤ base ∧ ∀ r q, Magnitude r q → q < δ → base - m*q ≤ f r) ∨
    (∃ l i, Local a m t base l i ∧ Taylor f m δ base l i)
  center : ∃ x, ∀ t, 0 < t → t < δ →
    18 * sec t 0 x = 0 ∧
    ∃ (z : Phase R) (i : R), Within i (z.scalarTerm t) (m*t^4) ∧
      Taylor (fun r ↦ 18 * sec t r (φ r x)) m δ (18 * sec t 0 x) 0 i

/-- Formulation including a witness for the upper estimate. -/
def Bracket (f : X → R) (k t r : R) : Prop :=
  (∀ x, 0 < f x ∧ (8/9 - k*t)*r^2*t^3 ≤ f x) ∧
  ∃ y, f y ≤ (8/9 + k*t)*r^2*t^3

/-- The uniform conclusion of the comparison calculation, in the normalization of sec. -/
def Uniform (sec : R → R → X → R) : Prop :=
  ∃ ε c k : R, 0 < ε ∧ 0 < c ∧ 0 < k ∧
    ∀ t r, 0 < t → t < ε → r ≠ 0 → -(c*t^4) ≤ r → r ≤ c*t^4 →
      Bracket (sec t r) k t r

variable {a m k δ t q r w d μ ν base l i : R}

omit [LE R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem Magnitude.sq (h : Magnitude r q) : r^2 = q^2 := by
  rcases h.2 with e | e <;> rw [e] <;> grobner

theorem Window.below {δ : R} (h : Window a m k t q) (ht : t < δ) : q < δ := by
  have p := mul_le_mul_of_nonneg_right h.unit (Std.le_of_lt h.time)
  have p₂ := mul_le_mul_of_nonneg_right h.unit (sq_nonneg (a := t))
  have p₃ := mul_le_mul_of_nonneg_right h.unit
    (Std.le_of_lt (mul_pos (mul_pos h.time h.time) h.time))
  have := h.scale
  grind

/-- Closed interval estimate for both channels. -/
theorem profile_bound (z : Phase R) (lo : -1 ≤ z.c) (hi : z.c ≤ 1)
    (μ ν : R) :
    μ^2 + ν^2 ≤ 9*(μ^2*Profile.j z.c + ν^2*Profile.j (-z.c)) := by
  have p := Profile.j_lower z.c z.s z.circle lo hi
  have n := Profile.j_lower (-z.c) (-z.s) (by have := z.circle; grobner) (by grind) (by grind)
  have pμ := mul_le_mul_of_nonneg_left (show 1 ≤ 9*Profile.j z.c by grind) (sq_nonneg (a := μ))
  have nν := mul_le_mul_of_nonneg_left (show 1 ≤ 9*Profile.j (-z.c) by grind) (sq_nonneg (a := ν))
  grind

/-- Derive the estimate corresponding to (3.12), with the remainder absorbed. -/
theorem coercivity (h : Constants a m) (ht : 0 < t) (he : 2*m*t ≤ 1)
    (z : Phase R) (lo : -1 ≤ z.c) (hi : z.c ≤ 1)
    (red : Reduced a m t w d μ ν z.c base) :
    a*(w^2 + t^4*d^2) ≤ base := by
  obtain ⟨norm, lower⟩ := red
  have scale : 0 < t^4 := by
    have := mul_pos (mul_pos ht ht) (mul_pos ht ht)
    grind
  have scaled := mul_le_mul_of_nonneg_left (profile_bound z lo hi μ ν) (Std.le_of_lt scale)
  rw [← norm] at scaled
  have error := mul_le_mul_of_nonneg_right (show a + m*t ≤ 1 by have := h.small; grind)
    (mul_nonneg (Std.le_of_lt scale) (sq_nonneg (a := d)))
  grind

theorem Within.linear_lower {b : R} (hl : Within l 0 b) (hr : Magnitude r q) :
    -(q*b) ≤ r*l := by
  obtain ⟨low, high⟩ := hl
  have hl₁ := mul_le_mul_of_nonneg_left low (Std.le_of_lt hr.1)
  have hl₂ := mul_le_mul_of_nonneg_left high (Std.le_of_lt hr.1)
  rcases hr.2 with e | e <;> rw [e] <;> grind

/-- Lower bound on a single translated plane, using the quadratic cost of (6.7). -/
theorem local_comparison {f : R → R} (h : Window a m k t q) (hr : Magnitude r q)
    (hq : q < δ) (data : Local a m t base l i) (exp : Taylor f m δ base l i) :
    16*q^2*t^3 - k*q^2*t^4 ≤ f r := by
  obtain ⟨z, w, d, μ, ν, hw, hd, lo, hi, red, hl, hi₂⟩ := data
  rw [Phase.tiltTerm_zero] at hl
  rw [Phase.scalarTerm_eq] at hi₂
  have c := coercivity h.toConstants h.time h.error z lo hi red
  have l₁ := hl.linear_lower hr
  have l₂ := mul_le_mul_of_nonneg_left hi₂.1 (sq_nonneg (a := q))
  have lower := (exp r q hr hq).1
  rw [hr.sq] at lower
  have costBound := absorb_errors h hw hd
  unfold cost at costBound
  have t4 : 0 ≤ t^4 := by
    have := sq_nonneg (a := t^2)
    grind
  have nn := mul_nonneg (Std.le_of_lt h.pos) (show 0 ≤ w^2 + t^4*d^2 by
    have := sq_nonneg (a := w)
    have := mul_nonneg t4 (sq_nonneg (a := d))
    grind)
  grind

theorem center_comparison {f : R → R} (h : Window a m k t q) (hr : Magnitude r q)
    (hq : q < δ) (z : Phase R) (hi : Within i (z.scalarTerm t) (m*t^4))
    (exp : Taylor f m δ 0 0 i) :
    f r ≤ 16*q^2*t^3 + k*q^2*t^4 := by
  rw [Phase.scalarTerm_eq] at hi
  have upper := (exp r q hr hq).2
  rw [hr.sq] at upper
  have gain := mul_le_mul_of_nonneg_left hi.2 (sq_nonneg (a := q))
  have hm := h.large
  have tail := mul_le_mul_of_nonneg_left h.scale
    (mul_nonneg (show 0 ≤ m by grind) (sq_nonneg (a := q)))
  have loss : 2*m ≤ k := by
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left h.pos).mp
    have := h.loss
    have := sq_nonneg (a := m)
    grind
  have positive := sq_nonneg (a := q*t^2)
  have := mul_le_mul_of_nonneg_right loss positive
  grind

/-- The signed two-parameter estimate. All geometric input is displayed in 'Expansion'. -/
theorem uniform_from_expansion {sec : R → R → X → R} {φ : R → X → X}
    (h : Constants a m) (hδ : 0 < δ)
    (onto : ∀ r q, Magnitude r q → q < δ → ∀ y, ∃ x, φ r x = y)
    (geom : Expansion sec φ a m δ) : Uniform sec := by
  obtain ⟨ε, c, K, hε, hεδ, hc, hk, small⟩ := choose_window h hδ
  refine ⟨ε, c, K/18, hε, hc, ?_, ?_⟩
  · rw [Field.div_eq_mul_inv]
    exact mul_pos hk (Field.IsOrdered.inv_pos_iff.mpr (by grind))
  intro t r ht hε' ne lo hi
  have htδ := Std.lt_of_lt_of_le hε' hεδ
  have mag : ∃ q, Magnitude r q ∧ q ≤ c*t^4 := by
    by_cases hp : 0 < r
    · exact ⟨r, ⟨hp, .inl rfl⟩, hi⟩
    · exact ⟨-r, ⟨by grind, .inr (by grobner)⟩, by grind⟩
  obtain ⟨q, hr, hq⟩ := mag
  have win := small t q ht hε' hr.1 hq
  have hqδ := win.below htδ
  have kerr := mul_pos hk (OrderedRing.sq_pos (Preorder.ne_of_gt
    (mul_pos hr.1 (OrderedRing.sq_pos (Preorder.ne_of_gt ht)))))
  constructor
  · intro y
    obtain ⟨x, rfl⟩ := onto r q hr hqδ y
    have lower : 16*q^2*t^3 - K*q^2*t^4 ≤ 18*sec t r (φ r x) := by
      rcases geom.cover t ht htδ x with outside | ⟨l, i, info, tay⟩
      · have ext := off_tube win
        have := outside.1
        have := outside.2 r q hr hqδ
        grind
      · exact local_comparison (f := fun ρ ↦ 18 * sec t ρ (φ ρ x)) win hr hqδ info tay
    have lead := mul_pos (show 0 < 16 - K*t by have := win.smallTime; grind)
      (mul_pos (OrderedRing.sq_pos (Preorder.ne_of_gt hr.1)) (mul_pos (mul_pos ht ht) ht))
    rw [hr.sq]
    constructor <;> grind
  · obtain ⟨x, test⟩ := geom.center
    obtain ⟨zero, z, i, estimate, tay⟩ := test t ht htδ
    rw [zero] at tay
    have upper := center_comparison (f := fun ρ ↦ 18 * sec t ρ (φ ρ x)) win hr hqδ z estimate tay
    refine ⟨φ r x, ?_⟩
    rw [hr.sq]
    grind

/-- Any attained minimum obeys the very same bracket. -/
theorem Bracket.minimum {f : X → R} (h : Bracket f k t r) {x : X}
    (hx : ∀ y, f x ≤ f y) : 0 < f x ∧ Within (f x) (8/9*r^2*t^3) (k*r^2*t^4) := by
  obtain ⟨pos, low⟩ := h.1 x
  obtain ⟨y, high⟩ := h.2
  have := hx y
  refine ⟨pos, ?_, ?_⟩ <;> grind

end Hopf
