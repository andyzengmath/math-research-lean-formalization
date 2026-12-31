module

public import GlobalResolutions.MarkedTop
public import GlobalResolutions.BarHomogeneous

@[expose] public section

/-!
# The marked boundary term in the original differential sum

A degree-zero operand can be differentiated only to degree one.
The resulting homogeneous Taylor integral keeps its original insertion,
matrix and bar-operation signs.
-/

open MeasureTheory
open GlobalResolutions.Kernel.OrderedSlice

noncomputable section

namespace GlobalResolutions.Kernel

variable {n d k : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

namespace Twist

open TimeShuffle

variable {I : Type*}

/-- Upper trace minus lower trace, with the original signs of this
homogeneous summand. The marked position certifies positive word length. -/
def timeBoundary (f : Components I E A d) (l : Fin n → I) (m : Fin n → ℤ)
    (χ : ℤ) (a : Fin n → Fin (d + 2)) (i : Fin n) (g : Bar.Form E A (d + 1) 0) (x : E) : A :=
  match n, l, m, a, i with
  | r + 1, l, m, a, i =>
    let T := Raw.signedTrace (q := fun j => (a j).val) (fun j => f (l j) (a j))
      i g (∑ j, (a j).val) x
    (-1 : ℝ) ^ χ •
      (-1 : ℝ) ^ (∑ j, ∑ k ∈ Finset.Ioi j, (m j - (a j).val) * (a k).val) •
        ((∫ w, T (upper i) w ∂measure r d) - ∫ w, T (lower i) w ∂measure r d)

theorem rawTerm_eq_timeBoundary [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace A]
    {P : Set E} {x : E} (f : Components I E A d) (l : Fin n → I) (m : Fin n → ℤ) (χ : ℤ)
    (a : Fin n → Fin (d + 2)) (i : Fin n) {g : Bar.Forms E A (d + 1)}
    (hf : ∀ j, Bar.SmoothForms P (f j)) (hg : Bar.SmoothForm P (g 0)) (hx : x ∈ P)
    (hi : a i = 1) (he : f (l i) = Bar.differentialPiece g 0) :
    rawTerm f l m χ a x = timeBoundary f l m χ a i (g 0) x := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    exact rawTerm_differentialPiece f l m χ a i hg (fun _ => hf _ _) hx
      (by rw [hi, Fin.val_one]) he

end Twist

namespace Bar.Operation

open Twist

variable (m : Fin k → ℤ) (f : Input k → Forms E A (d + 1))

/-- Apply the two time traces to the changed word and all its assigned degrees. -/
def unaryBoundary (u : Original (d + 1) k unary.removed) (x : E) : A :=
  let c := u.1.change
  let m' := unary.newDegrees m c
  let a := (u.1.assignments (Fin (d + 2)) (u.2, 1)).1
  (-1 : ℝ) ^ unary.sign m c •
    timeBoundary (unary.pieceInputs m f c (unary.operandDegrees u)) (input u.1.result)
      (slotDegree u.1.result m') (chi u.1.result m') a u.1.newSlot (f (c.operand 0) 0) x

theorem original_unary_boundary [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace A]
    {P : Set E} {x : E} (hf : ∀ j, SmoothForms P (f j)) (hx : x ∈ P)
    (u : Original (d + 1) k unary.removed) (h : unary.operandDegrees u 0 = 0) :
    unary.original m f u x = unaryBoundary m f u x := by
  let c := u.1.change
  let g := unary.pieceInputs m f c (unary.operandDegrees u)
  have he : g (input u.1.result u.1.newSlot) = differentialPiece (f (c.operand 0)) 0 := by
    unfold g c
    rw [u.1.input_newSlot, pieceInputs, Change.replace, Pattern.replace_at]
    change differentialPiece (f (u.1.change.operand 0)) (unary.operandDegrees u 0) = _
    rw [h]
  have hdeg : unary.formDegree (unary.operandDegrees u) = (1 : Fin (d + 2)).val := by
    rw [unary_formDegree, h, Fin.val_one]
    rfl
  rw [unary.original_at m f u 1 hdeg]
  unfold originalPart component
  dsimp only
  simp only [expanded_succ, contribution, u.1.newSlot.pos, ↓reduceIte]
  exact congrArg ((-1 : ℝ) ^ unary.sign m c • ·)
    (rawTerm_eq_timeBoundary g _ _ _ _ u.1.newSlot
      (unary.smooth_pieceInputs m f hf c _) (hf (c.operand 0) 0) hx
      (u.1.assignments_at u.2 1) he)

end Bar.Operation

end GlobalResolutions.Kernel
