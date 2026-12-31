module

public import GlobalResolutions.ImageFrame

@[expose] public section

/-!
# Transitions between moving image frames

Pass from primed to original coordinates by applying the primed columns
and then the original rows. The inverse identities hold on the respective
coordinate summands.
-/

open scoped Matrix.Norms.Operator

noncomputable section

namespace GlobalResolutions.Kernel.Bar.FrameChange

variable {p k : ℕ} {n E : Type*} [Fintype n] [DecidableEq n]

/-- The transition as a product of relative forms. -/
def transition (D C' : Fin (k + 1) → Forms E (Matrix n n ℝ) p) :
    Fin (k + 1) → Forms E (Matrix n n ℝ) p :=
  fun j => product 0 (D j) (C' j)

namespace ImageFrame

variable {l : ℕ} {obj : n → Fin (l + 1)} {grade : n → ℤ} {x : E}
    {path coord coord' : Fin (k + 1) → Fin (l + 1)}
    {P C D C' D' : Fin (k + 1) → Forms E (Matrix n n ℝ) p}
    (h : ImageFrame obj grade path coord P C D x)

include h

theorem transition_apply (_h' : ImageFrame obj grade path coord' P C' D' x)
    (j : Fin (k + 1)) (t : Times p) (ht : t ∈ ordered p) :
    transition D C' j 0 (x, t) ![] = D j 0 (x, t) ![] * C' j 0 (x, t) ![] :=
  (h.rows.zero j).product_left (C' j) 0 ht ![]

variable (h' : ImageFrame obj grade path coord' P C' D' x)

include h'

theorem transition_function : BlockFunction obj grade coord coord' (transition D C') x :=
  h.rows.product h'.columns

theorem columns_transition (j : Fin (k + 1)) (t : Times p) (ht : t ∈ ordered p) :
    C j 0 (x, t) ![] * transition D C' j 0 (x, t) ![] = C' j 0 (x, t) ![] := by
  rw [h.transition_apply h' j t ht, ← mul_assoc, h.image j t ht, h'.image_columns j t ht]

theorem rows_transition (j : Fin (k + 1)) (t : Times p) (ht : t ∈ ordered p) :
    transition D' C j 0 (x, t) ![] * D j 0 (x, t) ![] = D' j 0 (x, t) ![] := by
  rw [h'.transition_apply h j t ht, mul_assoc, h.image j t ht, h'.rows_image j t ht]

theorem transition_cocycle {coord'' : Fin (k + 1) → Fin (l + 1)}
    {C'' D'' : Fin (k + 1) → Forms E (Matrix n n ℝ) p}
    (h'' : ImageFrame obj grade path coord'' P C'' D'' x)
    (j : Fin (k + 1)) (t : Times p) (ht : t ∈ ordered p) :
    transition D C' j 0 (x, t) ![] * transition D' C'' j 0 (x, t) ![] =
      transition D C'' j 0 (x, t) ![] := by
  rw [h.transition_apply h' j t ht, mul_assoc, h'.columns_transition h'' j t ht,
    h.transition_apply h'' j t ht]

theorem transition_inverse (j : Fin (k + 1)) (t : Times p) (ht : t ∈ ordered p) :
    transition D C' j 0 (x, t) ![] * transition D' C j 0 (x, t) ![] =
      projector obj (coord j) := by
  rw [h.transition_cocycle h' h j t ht, h.transition_apply h j t ht, h.retract j t ht]

end ImageFrame

end GlobalResolutions.Kernel.Bar.FrameChange
