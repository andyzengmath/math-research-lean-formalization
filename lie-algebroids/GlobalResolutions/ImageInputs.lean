module

public import GlobalResolutions.ImageFrame

@[expose] public section

/-!
# Compressed forms in a graded frame

The two formulas for a change of coordinates also make sense for
rectangular frames inside a matrix algebra. Smoothness and grading
follow before imposing any differential equations.
-/

open GlobalResolutions.Kernel.Twist
open scoped Matrix.Norms.Operator

namespace GlobalResolutions.Kernel.Bar.FrameChange.ImageFrame

variable {p k l : ℕ} {n E : Type*} [Fintype n] [DecidableEq n]
    {obj : n → Fin (l + 1)} {grade : n → ℤ} {x : E}
    {path coord : Fin (k + 1) → Fin (l + 1)} {m : Fin k → ℤ}
    {f : Input k → Forms E (Matrix n n ℝ) p}
    {P C D : Fin (k + 1) → Forms E (Matrix n n ℝ) p}
    (F : ImageFrame obj grade path coord P C D x)

include F

/-- The zero-form representing the projection inherits smoothness from the frame. -/
theorem projection_smooth (hp : ∀ j, ZeroFormAt (P j) x) (j : Fin (k + 1)) :
    SmoothSliceAt (P j) x := by
  apply ((F.columns.smooth j).product (F.rows.smooth j) 0).congr
  intro d t ht
  apply ContinuousAlternatingMap.ext
  intro v
  rw [(F.columns.zero j).product_left _ d ht]
  by_cases hd : d = 0
  · subst d
    rw [Subsingleton.elim (α := Fin 0 → Times p) v ![]]
    exact F.image j t ht
  · rw [F.rows.zero j d hd t ht, hp j d hd t ht]
    exact mul_zero _

/-- Each compressed input has smooth local extensions in the simplex variables. -/
theorem smooth (hs : ∀ i, SmoothSliceAt (f i) x) :
    ∀ i, SmoothSliceAt (transform m f C D i) x :=
  gauge_smooth hs F.columns.smooth F.columns.zero F.rows.smooth F.rows.zero
    (transform_object F.columns.zero F.rows.zero m f)
    (transform_arrow F.columns.zero F.rows.zero m f)

/-- Compression changes the objects to their coordinate summands and preserves degrees. -/
theorem framed (h : FramedAt obj grade path m f x) :
    FramedAt obj grade coord m (transform m f C D) x :=
  gauge_framed h F.columns.smooth F.columns.zero F.columns.support F.rows.zero F.rows.support
    (transform_object F.columns.zero F.rows.zero m f)
    (transform_arrow F.columns.zero F.rows.zero m f)

end GlobalResolutions.Kernel.Bar.FrameChange.ImageFrame
