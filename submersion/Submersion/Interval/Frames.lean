module

public import Submersion.Relations
public import Submersion.Smooth
public import Mathlib.Tactic.Linarith

/-!
# Finite frames for relations on an interval

A frame is chosen for an entire relation, on the stated domain and with all
parameters retained. In particular its columns need only generate that one
parameter family.
-/

@[expose] public section

noncomputable section

open Set
open scoped ContDiff

namespace Submersion.Interval

/-- The rank induction uses six groups of one plus the previous width. -/
def width : ℕ → ℕ
  | 0 => 0
  | q+1 => 6 * (1 + width q)

theorem width_formula (q : ℕ) : width q = (6^(q+1) - 6) / 5 := by
  have e (k : ℕ) : 5 * width k + 6 = 6^(k+1) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [width, pow_succ, ← ih]
      ring
  rw [← e, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (by decide)]

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {I : Set ℝ} {Y : Set P} {p q n : ℕ}

/-- Matrix coefficients, a whole smooth parameter family, and the pointwise equation. -/
structure Relation (I : Set ℝ) (Y : Set P) (A : Fin p → Fin q → ℝ → ℝ)
    (B : Fin q → ℝ × P → ℝ) : Prop where
  base : ∀ i j, ContDiffOn ℝ ∞ (A i j) I
  family : ∀ j, ContDiffOn ℝ ∞ (B j) (I ×ˢ Y)
  zero : ∀ z ∈ I ×ˢ Y, ∀ i, ∑ j, A i j z.1 * B j z = 0

def Frame (I : Set ℝ) (Y : Set P) (A : Fin p → Fin q → ℝ → ℝ)
    (B : Fin q → ℝ × P → ℝ) (n : ℕ) : Prop :=
  ∃ (C : Fin q → Fin n → ℝ → ℝ) (H : Fin n → ℝ × P → ℝ),
    (∀ i j, ContDiffOn ℝ ∞ (C i j) I) ∧ (∀ j, ContDiffOn ℝ ∞ (H j) (I ×ˢ Y)) ∧
    (∀ x ∈ I, ∀ i j, ∑ k, A i k x * C k j x = 0) ∧
    ∀ z ∈ I ×ˢ Y, ∀ i, B i z = ∑ j, C i j z.1 * H j z

variable {A : Fin p → Fin q → ℝ → ℝ} {B : Fin q → ℝ × P → ℝ}

theorem Frame.restrict (h : Frame I Y A B n) {V : Set ℝ} (sub : V ⊆ I) : Frame V Y A B n := by
  obtain ⟨C, H, c, d, zero, eq⟩ := h
  have pr : V ×ˢ Y ⊆ I ×ˢ Y := prod_mono sub Subset.rfl
  exact ⟨C, H, fun i j ↦ (c i j).mono sub, fun j ↦ (d j).mono pr,
    fun x hx ↦ zero x (sub hx), fun z hz ↦ eq z (pr hz)⟩

theorem Frame.double (h : Frame I Y A B n) : Frame I Y A B (2*n) := by
  obtain ⟨C, H, c, d, zero, eq⟩ := h
  rw [two_mul]
  let c0 : Fin n → ℝ → ℝ := fun _ _ ↦ 0
  let h0 : Fin n → ℝ × P → ℝ := fun _ _ ↦ 0
  refine ⟨fun i ↦ Fin.append (C i) c0, Fin.append H h0, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [Fin.forall_fin_add]
    simp only [Fin.append_left, Fin.append_right]
    exact ⟨c i, fun _ ↦ contDiffOn_const⟩
  · rw [Fin.forall_fin_add]
    simp only [Fin.append_left, Fin.append_right]
    exact ⟨d, fun _ ↦ contDiffOn_const⟩
  · intro x hx i
    rw [Fin.forall_fin_add]
    simpa only [Fin.append_left, Fin.append_right, c0, mul_zero, Finset.sum_const_zero,
      implies_true, and_true] using zero x hx i
  · intro z hz i
    rw [Fin.sum_univ_add]
    simpa only [Fin.append_left, Fin.append_right, h0, mul_zero, Finset.sum_const_zero,
      add_zero] using eq z hz i

/-- The empty-width case, independent of any analytical hypothesis. -/
theorem empty_frame (I : Set ℝ) (Y : Set P) (A : Fin p → Fin 0 → ℝ → ℝ)
    (B : Fin 0 → ℝ × P → ℝ) : Frame I Y A B 0 :=
  ⟨fun i ↦ i.elim0, fun j ↦ j.elim0, fun i ↦ i.elim0, fun j ↦ j.elim0,
    fun _ _ _ j ↦ j.elim0, fun _ _ i ↦ i.elim0⟩

theorem no_parameters (A : Fin p → Fin q → ℝ → ℝ) (B : Fin q → ℝ × P → ℝ) (n : ℕ) :
    Frame I ∅ A B n := by
  refine ⟨fun _ _ _ ↦ 0, fun _ _ ↦ 0, fun _ _ ↦ contDiffOn_const, fun _ ↦ contDiffOn_const,
    by simp, by simp⟩

/-- The exact widths of Theorem 2, including the whole-parameter clause. -/
def RelationLifting (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P] : Prop :=
  ∀ (I : Set ℝ) (Y : Set P), I.Nonempty → IsOpen I → OrdConnected I → IsOpen Y →
    ∀ {p q : ℕ} (A : Fin p → Fin q → ℝ → ℝ) (B : Fin q → ℝ × P → ℝ), Relation I Y A B →
      Frame I Y A B (2 * width q) ∧
        ∀ x ∈ I, ∃ V ⊆ I, IsOpen V ∧ OrdConnected V ∧ x ∈ V ∧ Frame V Y A B (width q)

/-- A single frame of the smaller width on the whole interval suffices. -/
def GlobalFrames (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P] : Prop :=
  ∀ (I : Set ℝ) (Y : Set P), I.Nonempty → IsOpen I → OrdConnected I → IsOpen Y →
    ∀ {p q : ℕ} (A : Fin p → Fin q → ℝ → ℝ) (B : Fin q → ℝ × P → ℝ), Relation I Y A B →
      Frame I Y A B (width q)

theorem GlobalFrames.lifting (h : GlobalFrames P) : RelationLifting P := by
  intro I Y ne op connected yo p q A B rel
  have f := h I Y ne op connected yo A B rel
  exact ⟨f.double, fun _ hx ↦ ⟨I, Subset.rfl, op, connected, hx, f⟩⟩

end Submersion.Interval
