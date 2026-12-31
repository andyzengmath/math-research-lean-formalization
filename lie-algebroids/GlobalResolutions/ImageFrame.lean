module

public import GlobalResolutions.GaugeInputs

@[expose] public section

/-!
# Moving frames of matrix images

The columns identify a coordinate summand with an image inside the
ambient summand. The rows recover the coordinates on that image.
-/

open scoped Matrix.Norms.Operator

namespace GlobalResolutions.Kernel.Bar.FrameChange

variable {p k l : ℕ} {n E : Type*} [Fintype n] [DecidableEq n]

/-- Smooth degree-zero functions from the primed summands to the original ones. -/
structure BlockFunction (obj : n → Fin (l + 1)) (grade : n → ℤ)
    (path path' : Fin (k + 1) → Fin (l + 1))
    (g : Fin (k + 1) → Forms E (Matrix n n ℝ) p) (x : E) : Prop where
  smooth : ∀ j, SmoothSliceAt (g j) x
  zero : ∀ j, ZeroFormAt (g j) x
  support : ∀ j t, t ∈ ordered p → ∀ r c, g j 0 (x, t) ![] r c ≠ 0 →
    obj r = path j ∧ obj c = path' j ∧ grade r - grade c = 0

/-- The two frame products specify the moving image and the fixed coordinate block. -/
structure ImageFrame (obj : n → Fin (l + 1)) (grade : n → ℤ)
    (path coord : Fin (k + 1) → Fin (l + 1))
    (P C D : Fin (k + 1) → Forms E (Matrix n n ℝ) p) (x : E) : Prop where
  columns : BlockFunction obj grade path coord C x
  rows : BlockFunction obj grade coord path D x
  image : ∀ j t, t ∈ ordered p → C j 0 (x, t) ![] * D j 0 (x, t) ![] = P j 0 (x, t) ![]
  retract : ∀ j t, t ∈ ordered p →
    D j 0 (x, t) ![] * C j 0 (x, t) ![] = projector obj (coord j)

variable {obj : n → Fin (l + 1)} {grade : n → ℤ} {x : E}
    {path coord : Fin (k + 1) → Fin (l + 1)}

namespace BlockFunction

variable {g : Fin (k + 1) → Forms E (Matrix n n ℝ) p}
    (h : BlockFunction obj grade path coord g x)

include h

theorem slot (j : Fin (k + 1)) : FramedSlot obj grade (path j) (coord j) 0 (g j) x :=
  function_slot (h.zero j) (h.support j)

theorem mem_block (j : Fin (k + 1)) (t : Times p) (ht : t ∈ ordered p) :
    g j 0 (x, t) ![] ∈ matrixBlock obj (path j) (coord j) :=
  (h.slot j 0 t ht ![]).1

theorem product {coord' : Fin (k + 1) → Fin (l + 1)}
    {g' : Fin (k + 1) → Forms E (Matrix n n ℝ) p}
    (h' : BlockFunction obj grade coord coord' g' x) :
    BlockFunction obj grade path coord' (fun j => Bar.product 0 (g j) (g' j)) x := by
  refine ⟨fun j => (h.smooth j).product (h'.smooth j) 0, ?_, ?_⟩
  · intro j d hd t ht
    apply ContinuousAlternatingMap.ext
    intro v
    rw [(h.zero j).product_left _ d ht, h'.zero j d hd t ht]
    simp
  · intro j t ht r c hrc
    exact ((h.slot j).product (h'.slot j)).support 0 t ht ![] r c hrc

end BlockFunction

namespace ImageFrame

variable {P C D : Fin (k + 1) → Forms E (Matrix n n ℝ) p}
    (h : ImageFrame obj grade path coord P C D x)

include h

theorem columns_rows_columns (j : Fin (k + 1)) (t : Times p) (ht : t ∈ ordered p) :
    C j 0 (x, t) ![] * D j 0 (x, t) ![] * C j 0 (x, t) ![] = C j 0 (x, t) ![] := by
  rw [mul_assoc, h.retract j t ht, mul_projector_of_mem_matrixBlock (h.columns.mem_block j t ht)]

theorem image_columns (j : Fin (k + 1)) (t : Times p) (ht : t ∈ ordered p) :
    P j 0 (x, t) ![] * C j 0 (x, t) ![] = C j 0 (x, t) ![] := by
  rw [← h.image j t ht, h.columns_rows_columns j t ht]

theorem rows_image (j : Fin (k + 1)) (t : Times p) (ht : t ∈ ordered p) :
    D j 0 (x, t) ![] * P j 0 (x, t) ![] = D j 0 (x, t) ![] := by
  rw [← h.image j t ht, ← mul_assoc, h.retract j t ht,
    projector_mul_of_mem_matrixBlock (h.rows.mem_block j t ht)]

theorem image_idem (j : Fin (k + 1)) (t : Times p) (ht : t ∈ ordered p) :
    P j 0 (x, t) ![] * P j 0 (x, t) ![] = P j 0 (x, t) ![] := by
  rw [← h.image j t ht, ← mul_assoc, h.columns_rows_columns j t ht]

end ImageFrame

end GlobalResolutions.Kernel.Bar.FrameChange
