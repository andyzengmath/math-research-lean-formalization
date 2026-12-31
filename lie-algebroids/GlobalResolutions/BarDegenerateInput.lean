module

public import GlobalResolutions.BarSimplexReplace
public import GlobalResolutions.BarIsolate

@[expose] public section

/-!
# Degenerate source words in the original degrees

Every changed slot agrees on the closed simplex with a pullback.
Vanishing holds before summing over the degree of that slot,
the position of the change, or the insertion lengths.
-/

open GlobalResolutions.Kernel.Twist

namespace GlobalResolutions.Kernel.Bar.SimplexMap

variable {p q k : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E} {x : E}
    (σ : SimplexMap p q) (hσ : ¬ StrictMono σ)
    (m : Fin k → ℤ) (f : Input k → Forms E A p)
    (hf : ∀ i, SmoothForms P (f i)) (hx : x ∈ P)

include hσ hf hx

theorem component_pull_zero (o : Operation) (u : Refined q k o.removed) (s : o.Parts q) :
    o.component m (fun i => σ.pull (f i)) u s x = 0 := by
  rw [Operation.component, Operation.pieceInputs]
  suffices h : expanded (o.newDegrees m u.1.change)
      (u.1.change.replace (fun i => σ.pull (f i))
        (o.piece m (fun i => σ.pull (f i)) u.1.change s)) ⟨u.1.result, u.2⟩ x = 0 by
    rw [h, smul_zero]
  cases o with
  | unary =>
    let c := u.1.change
    let g := isolate (f (c.operand 0)) (s 0).val
    refine σ.expanded_replace_zero f hσ c _ (g := differential g) ?_ _
    intro a t ht
    rw [Operation.piece, differentialPiece_eq_isolate, σ.pull_differential
      ((hf (c.operand 0)).isolate (s 0).val) hx a ht, pull_isolate]
  | binary =>
    let c := u.1.change
    let g := product (inputDegree m (c.operand 0))
      (isolate (f (c.operand 0)) (s 0).val) (isolate (f (c.operand 1)) (s 1).val)
    refine σ.expanded_replace_zero f hσ c _ (g := g) ?_ _
    intro a t _
    rw [Operation.piece, productPiece_eq_isolate, show σ.pull g = _ from σ.pull_product _ _ _,
      pull_isolate, pull_isolate]

theorem original_pull_zero (o : Operation) (u : Original q k o.removed) :
    o.original m (fun i => σ.pull (f i)) u x = 0 :=
  Finset.sum_eq_zero fun _ _ => σ.component_pull_zero hσ m f hf hx o _ _

theorem originalGroup_pull_zero (o : Operation) (z : ExpansionIndex q k) :
    o.originalGroup m (fun i => σ.pull (f i)) z x = 0 :=
  Finset.sum_eq_zero fun _ _ => σ.original_pull_zero hσ m f hf hx o _

theorem inputWord_pull_zero (z : ExpansionIndex q k) :
    inputWord m (fun i => σ.pull (f i)) z x = 0 := by
  rw [inputWord, σ.originalGroup_pull_zero hσ m f hf hx, σ.originalGroup_pull_zero hσ m f hf hx,
    add_zero, neg_zero]

theorem hasSum_inputWord_pull_zero :
    HasSum (fun z => inputWord m (fun i => σ.pull (f i)) z x) 0 := by
  simp_rw [σ.inputWord_pull_zero hσ m f hf hx]
  exact hasSum_zero

end GlobalResolutions.Kernel.Bar.SimplexMap
