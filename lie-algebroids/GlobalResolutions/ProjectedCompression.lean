module

public import GlobalResolutions.ProjectedWord
public import GlobalResolutions.ImageCurvature

@[expose] public section

/-!
# The original operator in a moving frame
-/

open GlobalResolutions.Kernel.Twist
open scoped Matrix.Norms.Operator

namespace GlobalResolutions.Kernel.Bar.Projected

open FrameChange

variable {p k l : ℕ} {E n : Type*} [Fintype n] [DecidableEq n]
    {obj : n → Fin (l + 1)} {grade : n → ℤ} {path : Fin (k + 1) → Fin (l + 1)}
    {m : Fin k → ℤ} {x : E}
    {P : Fin (k + 1) → Forms E (Matrix n n ℝ) p}
    {D : Fin (k + 1) → Forms E (Matrix n n ℝ) p → Forms E (Matrix n n ℝ) p}
    {φ : Fin k → Forms E (Matrix n n ℝ) p}
    {coord : Fin (k + 1) → Fin (l + 1)}
    {C B : Fin (k + 1) → Forms E (Matrix n n ℝ) p}
    (F : ImageFrame obj grade path coord P C B x)

include F

theorem fixed_columns (j : Fin (k + 1)) : Fixed x (P j) (C j) := by
  intro d t ht v
  by_cases hd : d = 0
  · subst d
    rw [Subsingleton.elim (α := Fin 0 → Times p) v ![], F.image_columns j t ht]
  · rw [F.columns.zero j d hd t ht]
    exact mul_zero _

namespace WordAt

variable (h : WordAt obj grade path m P D φ x)

include h

/-- Apply the original operator directly to the moving frame columns. -/
theorem compressed_object (j : Fin (k + 1)) :
    EqOnSlice x (transform m (word P D φ) C B (.inl j)) (product 0 (B j) (D j (C j))) := by
  have he := (h.operators j).restrict (h.projection j) (h.graded j)
    (F.columns.smooth j) (fixed_columns F j)
  intro d t ht
  apply ContinuousAlternatingMap.ext
  intro v
  rw [transform_object F.columns.zero F.rows.zero _ _ _ _ _ ht,
    (F.rows.zero j).product_left _ d ht, ← he d t ht, covariant, Pi.add_apply, Pi.add_apply,
    add_apply, (F.columns.zero j).product_right _ _ d ht, mul_add, ← mul_assoc, add_comm]
  rfl

theorem compressed_flat : FlatAt (transform m (word P D φ) C B) x :=
  F.flat h.framed h.smooth (fun j => (h.projection j).zero) h.preserves h.flat

end WordAt

end GlobalResolutions.Kernel.Bar.Projected
