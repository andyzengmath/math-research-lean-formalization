module

public import Submersion.Interval.Rational.Blocks
public import Mathlib.Tactic.FieldSimp

/-!
# Real quadratic factors adapted to a projection

On an eigenspace of the real part, the partner has eigenvalue 1−r.
Near the endpoints use a triangular pair. In the middle use a pair
of linear factors. The two thresholds keep all coefficients bounded.
-/

@[expose] public section

noncomputable section

namespace Submersion.Interval.Local.Rational

open Module
open scoped Classical

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure Coeff (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  base : E →ₗ[ℝ] E
  slope : E →ₗ[ℝ] E
  rest : E →ₗ[ℝ] E

namespace Coeff

def atReal (T : Coeff E) (b t : ℝ) :=
  (t^2+b^2) • T.rest + (T.base + t • T.slope)

def atRoot (T : Coeff E) (b : ℝ) := coupled T.base (b • T.slope)

structure Acts (T : Coeff E) (v c l k : E) : Prop where
  base : T.base v = c
  slope : T.slope v = l
  rest : T.rest v = k

theorem Acts.real {T : Coeff E} {v c l k : E} (a : T.Acts v c l k) (b t : ℝ) :
    T.atReal b t v = (t^2+b^2) • k + (c + t • l) := by
  simp only [atReal, LinearMap.add_apply, LinearMap.smul_apply, a.base, a.slope, a.rest]

theorem axis_root (T : Coeff E) (b : ℝ) (v : E) :
    T.atRoot b (axis E v) = pair (T.base v) (b • T.slope v) := by
  simp only [atRoot, axis_apply, coupled_apply, LinearMap.smul_apply, map_zero,
    sub_zero, add_zero]

end Coeff

def High (b r : ℝ) : Prop := 1-r < b^2*r

theorem bands {b r : ℝ} (p : 0 < b) (le : b ≤ 1) (lo : 0 ≤ r) (hi : r ≤ 1) :
    (High b r ∧ ¬High b (1-r) ∧ 0 < r) ∨
    (¬High b r ∧ High b (1-r) ∧ 0 < 1-r) ∨
    (¬High b r ∧ ¬High b (1-r) ∧ 0 < r ∧ 0 < 1-r) := by
  have s := pow_le_one₀ p.le le (n := 2)
  have l := mul_le_of_le_one_left lo s
  have h := mul_le_of_le_one_left (sub_nonneg.mpr hi) s
  unfold High
  by_cases a : 1-r < b^2*r
  · left
    exact ⟨a, by linarith, by linarith⟩
  by_cases c : 1-(1-r) < b^2*(1-r)
  · exact Or.inr (Or.inl ⟨a, c, by linarith⟩)
  right
  right
  refine ⟨a, c, ?_, ?_⟩
  · by_contra! e
    have z := le_antisymm e lo
    rw [z] at c
    nlinarith [sq_pos_of_pos p]
  · by_contra! e
    have z := le_antisymm e (sub_nonneg.mpr hi)
    rw [sub_eq_zero.mp z] at a
    nlinarith [sq_pos_of_pos p]

namespace Factors

def leftAt (B : E →ₗ[ℝ] E) (b r : ℝ) : Coeff E :=
  if High b r then ⟨LinearMap.id, (b*r)⁻¹ • B, 0⟩
  else if High b (1-r) then ⟨0, 0, LinearMap.id⟩
  else ⟨-(b/r) • B, LinearMap.id, 0⟩

def rightAt (B : E →ₗ[ℝ] E) (b r : ℝ) : Coeff E :=
  if High b r then ⟨0, -(b*r)⁻¹ • B, LinearMap.id⟩
  else if High b (1-r) then ⟨LinearMap.id, 0, 0⟩
  else ⟨(b/r) • B, LinearMap.id, 0⟩

variable [FiniteDimensional ℝ E] {P : Twin E →ₗ[ℝ] Twin E}
  (h : Invariant P) {b r : ℝ} {v : E}

def assemble (f : ℝ → Coeff E) : Coeff E :=
  ⟨Modes.assemble h.symmetric (fun r ↦ (f r).base),
    Modes.assemble h.symmetric (fun r ↦ (f r).slope),
    Modes.assemble h.symmetric (fun r ↦ (f r).rest)⟩

def left (b : ℝ) := assemble h (leftAt (cross P) b)
def right (b : ℝ) := assemble h (rightAt (cross P) b)

theorem acts (f : ℝ → Coeff E) (e : diagonal P v = r • v) :
    (assemble h f).Acts v ((f r).base v) ((f r).slope v) ((f r).rest v) :=
  ⟨Modes.act h.symmetric _ e, Modes.act h.symmetric _ e, Modes.act h.symmetric _ e⟩

theorem high (e : diagonal P v = r • v) (hr : High b r) :
    (left h b).Acts v v ((b*r)⁻¹ • cross P v) 0 ∧
    (right h b).Acts v 0 (-(b*r)⁻¹ • cross P v) v := by
  simpa only [left, right, leftAt, rightAt, ite_eq_left hr, LinearMap.zero_apply,
    LinearMap.id_apply, LinearMap.smul_apply] using
    And.intro (acts h (leftAt (cross P) b) e) (acts h (rightAt (cross P) b) e)

theorem low (e : diagonal P v = r • v) (hr : ¬High b r) (hs : High b (1-r)) :
    (left h b).Acts v 0 0 v ∧ (right h b).Acts v v 0 0 := by
  simpa only [left, right, leftAt, rightAt, ite_eq_right hr, ite_eq_left hs,
    LinearMap.zero_apply, LinearMap.id_apply] using
    And.intro (acts h (leftAt (cross P) b) e) (acts h (rightAt (cross P) b) e)

theorem middle (e : diagonal P v = r • v) (hr : ¬High b r) (hs : ¬High b (1-r)) :
    (left h b).Acts v (-(b/r) • cross P v) v 0 ∧
    (right h b).Acts v ((b/r) • cross P v) v 0 := by
  simpa only [left, right, leftAt, rightAt, ite_eq_right hr, ite_eq_right hs,
    LinearMap.zero_apply, LinearMap.id_apply, LinearMap.smul_apply] using
    And.intro (acts h (leftAt (cross P) b) e) (acts h (rightAt (cross P) b) e)

end Factors

end Submersion.Interval.Local.Rational
