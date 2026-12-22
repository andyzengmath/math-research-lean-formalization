module

public import Submersion.PowerIdeal.Witness
public import Mathlib.Tactic.Ring

/-!
# Multiplication by the sum of the three variables

Use ordinary monomial coefficients indexed by triples. Restriction to the
cube below N represents reduction modulo the three pure powers. Only the
raising and lowering maps read neighboring coefficients.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.PowerIdeal.Graded

structure Exponent where
  a : ℕ
  b : ℕ
  c : ℕ
deriving DecidableEq

def Exponent.degree (t : Exponent) := t.a + t.b + t.c

def Inside (N : ℕ) (t : Exponent) := t.a < N ∧ t.b < N ∧ t.c < N

abbrev Coeff := Exponent → ℝ

def back : ℕ → (ℕ → ℝ) → ℝ
  | 0, _ => 0
  | n+1, f => f n

def up (v : Coeff) (t : Exponent) :=
  back t.a (fun i ↦ v ⟨i, t.b, t.c⟩) +
  back t.b (fun j ↦ v ⟨t.a, j, t.c⟩) +
  back t.c (fun k ↦ v ⟨t.a, t.b, k⟩)

def times : ℕ → Coeff → Coeff
  | 0, v => v
  | k+1, v => up (times k v)

def factor (N a : ℕ) : ℝ := ((a:ℝ)+1) * (N-1-(a:ℝ))

def down (N : ℕ) (v : Coeff) (t : Exponent) :=
  factor N t.a * v ⟨t.a+1, t.b, t.c⟩ +
  factor N t.b * v ⟨t.a, t.b+1, t.c⟩ +
  factor N t.c * v ⟨t.a, t.b, t.c+1⟩

theorem up_zero : up 0 = 0 := by
  funext t
  obtain ⟨a,b,c⟩ := t
  cases a <;> cases b <;> cases c <;> simp [up, back]

theorem up_add (v w : Coeff) : up (v+w) = up v + up w := by
  funext t
  obtain ⟨a,b,c⟩ := t
  cases a <;> cases b <;> cases c <;> simp [up, back] <;> ring

theorem up_smul (v : Coeff) (r : ℝ) : up (r • v) = r • up v := by
  funext t
  obtain ⟨a,b,c⟩ := t
  cases a <;> cases b <;> cases c <;> simp [up, back, mul_add]

theorem times_add (k : ℕ) (v w : Coeff) : times k (v+w) = times k v + times k w := by
  induction k with
  | zero => rfl
  | succ k ih => rw [times, ih, up_add, times, times]

theorem times_smul (k : ℕ) (r : ℝ) (v : Coeff) : times k (r • v) = r • times k v := by
  induction k with
  | zero => rfl
  | succ k ih => rw [times, ih, up_smul, times]

theorem times_comp (k l : ℕ) (v : Coeff) : times (k+l) v = times l (times k v) := by
  induction l with
  | zero => rfl
  | succ l ih => rw [Nat.add_succ, times, ih]; rfl

def Agree (N d : ℕ) (v w : Coeff) : Prop :=
  ∀ t, Inside N t → t.degree = d → v t = w t

def Zero (N d : ℕ) (v : Coeff) := Agree N d v 0

variable {N d : ℕ} {v w : Coeff}

theorem Agree.upward (eq : Agree N d v w) : Agree N (d+1) (up v) (up w) := by
  rintro ⟨a,b,c⟩ h deg
  change a < N ∧ b < N ∧ c < N at h
  change a+b+c = d+1 at deg
  unfold up
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · cases a with
    | zero => rfl
    | succ a => exact eq ⟨a,b,c⟩ ⟨Nat.lt_of_succ_lt h.1, h.2⟩ (by change a+b+c = d; omega)
  · cases b with
    | zero => rfl
    | succ b =>
      exact eq ⟨a,b,c⟩ ⟨h.1, Nat.lt_of_succ_lt h.2.1, h.2.2⟩ (by change a+b+c = d; omega)
  · cases c with
    | zero => rfl
    | succ c =>
      exact eq ⟨a,b,c⟩ ⟨h.1, h.2.1, Nat.lt_of_succ_lt h.2.2⟩ (by change a+b+c = d; omega)

theorem Agree.lift (eq : Agree N d v w) (k : ℕ) : Agree N (d+k) (times k v) (times k w) := by
  induction k with
  | zero => exact eq
  | succ k ih => exact ih.upward

theorem Zero.upward (h : Zero N d v) : Zero N (d+1) (up v) := by
  simpa only [up_zero, Zero] using Agree.upward h

theorem Zero.lift (h : Zero N d v) (k : ℕ) : Zero N (d+k) (times k v) := by
  induction k with
  | zero => exact h
  | succ k ih => exact ih.upward

private theorem next_zero (j : ℕ) (hj : j < N) (a : ℝ) (h : j+1 < N → a = 0) :
    factor N j * a = 0 := by
  by_cases e : j+1 < N
  · rw [h e, mul_zero]
  · rw [show N = j+1 by omega, factor]
    push_cast
    ring

theorem Zero.downward (h : Zero N (d+1) v) : Zero N d (down N v) := by
  rintro ⟨a,b,c⟩ hmem deg
  change a < N ∧ b < N ∧ c < N at hmem
  change a+b+c = d at deg
  have ha := next_zero a hmem.1 (v ⟨a+1,b,c⟩) fun l ↦
    h _ ⟨l,hmem.2⟩ (by change a+1+b+c = d+1; omega)
  have hb := next_zero b hmem.2.1 (v ⟨a,b+1,c⟩) fun l ↦
    h _ ⟨hmem.1,l,hmem.2.2⟩ (by change a+(b+1)+c = d+1; omega)
  have hc := next_zero c hmem.2.2 (v ⟨a,b,c+1⟩) fun l ↦
    h _ ⟨hmem.1,hmem.2.1,l⟩ (by change a+b+(c+1) = d+1; omega)
  simp only [down, ha, hb, hc, add_zero, Pi.zero_apply]

end Submersion.PowerIdeal.Graded
