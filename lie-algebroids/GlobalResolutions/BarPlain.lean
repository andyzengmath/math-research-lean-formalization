module

public import GlobalResolutions.BarSeries
public import GlobalResolutions.BarSuspension

@[expose] public section

/-!
# Unsuspension of an inserted word

The plain kernel carries the scalar and matrix signs of the unsuspended
integral. Suspending the entire word contributes the exponent `inserted`.
After extracting the bare morphism sign the remaining exponent is χ.
-/

open GlobalResolutions.Kernel.Twist

noncomputable section

namespace GlobalResolutions.Kernel.Bar

variable {k p : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    (m : Fin k → ℤ) (f : Input k → Forms E A p)

/-- A unary word either has no morphism or has no structure letters. -/
theorem chi_unary (j : Counts k) (h : (blocks j).length = 1) : chi j m = 0 := by
  rw [length_blocks] at h
  unfold chi
  refine Finset.sum_eq_zero fun a _ => ?_
  have hk := a.pos
  have hz : ∑ i, j i = 0 := by omega
  have hj (i) : j i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Nat.zero_le (j i))).mp hz i (Finset.mem_univ i)
  simp [hj]

/-- Apply the unsuspended kernel to the letters of the full word before
including any sign for the positions of the inserted structure forms. -/
def plainWord : Counts k → E → A :=
  match p, f with
  | 0, g => fun j x =>
    if h : (blocks j).length = 1 then g (input j ⟨0, by omega⟩) 0 (x, 0) ![] else 0
  | _ + 1, g => fun j => fullWord g (input j) (slotDegree j m) 0

/-- A single choice of form degrees, with the same empty and vertex rules. -/
def plainExpanded : ExpansionIndex p k → E → A :=
  match p, f with
  | 0, g => fun z => plainWord m g z.1
  | _ + 1, g => fun z x =>
    if 0 < (blocks z.1).length then rawTerm g (input z.1) (slotDegree z.1 m) 0 z.2 x else 0

theorem word_eq_plain (j : Counts k) (x : E) :
    word m f j x = (-1 : ℝ) ^ chi j m • plainWord m f j x := by
  cases p with
  | zero =>
    by_cases h : (blocks j).length = 1
    · simp only [word_zero, vertexTerm, plainWord, dite_eq_left h, chi_unary m j h,
        zpow_zero, one_smul]
    · simp only [word_zero, vertexTerm, plainWord, dite_eq_right h, smul_zero]
  | succ d =>
    simp only [word_succ, blockTerm, plainWord, fullWord]
    split
    · simp only [rawTerm, zpow_zero, one_smul, Finset.smul_sum]
    · rw [smul_zero]

theorem expanded_eq_plain (z : ExpansionIndex p k) (x : E) :
    expanded m f z x = (-1 : ℝ) ^ chi z.1 m • plainExpanded m f z x := by
  cases p with
  | zero => exact word_eq_plain m f z.1 x
  | succ d =>
    simp only [expanded_succ, contribution, plainExpanded]
    split
    · simp only [rawTerm, zpow_zero, one_smul]
    · rw [smul_zero]

/-- Suspension on the entire word, including each inserted structure slot. -/
def suspendedWord (j : Counts k) (x : E) : A :=
  (-1 : ℝ) ^ inserted m j • plainWord m f j x

def suspendedExpanded (z : ExpansionIndex p k) (x : E) : A :=
  (-1 : ℝ) ^ inserted m z.1 • plainExpanded m f z x

theorem suspendedWord_eq (j : Counts k) (x : E) :
    suspendedWord m f j x = (-1 : ℝ) ^ bare m • word m f j x := by
  rw [suspendedWord, inserted_eq, word_eq_plain, smul_smul, zpow_add₀ (by simp : (-1 : ℝ) ≠ 0)]

theorem suspendedExpanded_eq (z : ExpansionIndex p k) (x : E) :
    suspendedExpanded m f z x = (-1 : ℝ) ^ bare m • expanded m f z x := by
  rw [suspendedExpanded, inserted_eq, expanded_eq_plain, smul_smul,
    zpow_add₀ (by simp : (-1 : ℝ) ≠ 0)]

end GlobalResolutions.Kernel.Bar
