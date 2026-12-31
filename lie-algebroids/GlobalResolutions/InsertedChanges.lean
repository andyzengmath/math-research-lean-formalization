module

public import GlobalResolutions.InsertedLetters

@[expose] public section

/-!
# Differentials and adjacent products in an inserted word

Replacement preserves the prefix and suffix and keeps the bar sign
computed on the original table of letters.
-/

open GlobalResolutions.Kernel.Twist

namespace GlobalResolutions.Kernel.Bar.Inserted

open FunctionWord
open Operation (unary binary)

variable {k d : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    (m : Fin k → ℤ) (f : Input k → Forms E A (d + 1)) (j : Counts k)
    (a : Fin (blocks j).length → Fin (d + 2))

theorem unary_original (i : Fin (blocks j).length) (h : (a i).val + 1 ≤ d + 1) (x : E) :
    unary.original m f ⟨⟨j, i⟩, a⟩ x =
      (-1 : ℝ) ^ (bare m + prefixDegree m j i.val + 1) •
        suspended ((List.ofFn (table m f j a)).take i.val ++
          raiseLetter (table m f j a i) h :: (List.ofFn (table m f j a)).drop (i.val + 1)) x := by
  let z : Position k unary.removed := ⟨j, i⟩
  let c : Fin (d + 2) := ⟨(a i).val + 1, Nat.lt_succ_of_le h⟩
  have hc : unary.formDegree (unary.operandDegrees ⟨z, a⟩) = c.val := by
    rw [Operation.unary_formDegree, degrees_eq]
    rfl
  rw [changed_word suspended expanded_suspended unary m f z a c hc,
    Operation.degree, Operation.piece, operand_eq, degrees_eq, inputDegree, ← slotDegree_input]
  rfl

theorem binary_original (i : Fin ((blocks j).length - 1))
    (h : (a (first i)).val + (a (second i)).val ≤ d + 1) (x : E) :
    binary.original m f ⟨⟨j, i⟩, a⟩ x =
      (-1 : ℝ) ^ (bare m + prefixDegree m j i.val + (table m f j a (first i)).1) •
        suspended ((List.ofFn (table m f j a)).take i.val ++
          joinLetter (table m f j a (first i)) (table m f j a (second i)) h ::
          (List.ofFn (table m f j a)).drop (i.val + 2)) x := by
  let z : Position k binary.removed := ⟨j, i⟩
  let c : Fin (d + 2) := ⟨(a (first i)).val + (a (second i)).val, Nat.lt_succ_of_le h⟩
  have hc : binary.formDegree (binary.operandDegrees ⟨z, a⟩) = c.val := by
    rw [Operation.binary_formDegree, degrees_eq, degrees_eq]
    rfl
  rw [changed_word suspended expanded_suspended binary m f z a c hc,
    Operation.positionSign, Operation.localSign, Operation.degree, Operation.piece,
    operand_eq, operand_eq, degrees_eq, degrees_eq]
  simp only [inputDegree, ← slotDegree_input]
  rfl

end GlobalResolutions.Kernel.Bar.Inserted
