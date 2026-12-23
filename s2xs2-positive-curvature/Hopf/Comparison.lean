import Hopf.Planes
import Hopf.Uniform

/-!
# Application to the frames of the sphere product

The geometric input 'Expansion' is still required. This module supplies the
plane change and common quantifiers for its application to every frame.
-/

namespace Hopf

open Std Lean.Grind Ambient

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R]
  [OrderedRing R] {X : Type}

/-- Use the explicit map (6.3) on all independent tangent pairs. -/
theorem frame_comparison (sec : R → R → Frame R → R) {a m δ : R}
    (h : Constants a m) (pos : 0 < δ) (small : δ ≤ 1)
    (exp : Expansion sec phi a m δ) : Uniform sec := by
  apply uniform_from_expansion h pos _ exp
  intro r q hr hq
  obtain ⟨hq', hr'⟩ := hr
  exact phi_onto r (by grind) (by grind)

/-- A consequence of the uniform statement on the two explicit paths in Example 1.1.
The same threshold works on both paths and with either sign of the final parameter. -/
theorem Uniform.examples {sec : R → R → X → R} (h : Uniform sec) :
    ∃ ε k : R, 0 < ε ∧ 0 < k ∧ ∀ t, 0 < t → t < ε →
      ∀ r, r = t^5 ∨ r = -t^5 ∨ r = t^15 ∨ r = -t^15 →
        Bracket (sec t r) k t r := by
  obtain ⟨ε, c, k, he, hc, hk, hbr⟩ := h
  have cut (a b : R) (ha : 0 < a) (hb : 0 < b) : ∃ z : R, 0 < z ∧ z ≤ a ∧ z ≤ b := by
    by_cases h : a ≤ b
    · exact ⟨a, ha, by grind, h⟩
    · exact ⟨b, hb, by grind, by grind⟩
  obtain ⟨d, hd, hε, hdc⟩ := cut ε c he hc
  obtain ⟨e, he', hed, he₁⟩ := cut d 1 hd (by grind)
  refine ⟨e, k, he', hk, ?_⟩
  intro t ht ht' r hr
  have low (n : Nat) : 0 < t^n ∧ t^n ≤ 1 := by
    induction n with
    | zero =>
      rw [Semiring.pow_zero]
      exact ⟨OrderedRing.zero_lt_one, by grind⟩
    | succ n ih =>
      rw [Semiring.pow_succ]
      have := OrderedRing.mul_le_mul_of_nonneg_right ih.2 (Std.le_of_lt ht)
      exact ⟨OrderedRing.mul_pos ih.1 ht, by grind⟩
  have le₅ := OrderedRing.mul_le_mul_of_nonneg_right (show t ≤ c by grind)
    (Std.le_of_lt (low 4).1)
  have le₁₅ := OrderedRing.mul_le_mul_of_nonneg_left (low 10).2 (Std.le_of_lt (low 5).1)
  have p := (low 5).1
  have q := (low 15).1
  exact hbr t r ht (by grind) (by grind) (by grind) (by grind)

end Hopf
