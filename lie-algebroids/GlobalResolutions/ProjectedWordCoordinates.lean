module

public import GlobalResolutions.ProjectedMorphismWord

@[expose] public section

/-!
# Frame coordinates give a smooth flat word on the closed simplex
-/

open GlobalResolutions.Kernel.Twist
open scoped Matrix.Norms.Operator

namespace GlobalResolutions.Kernel.Bar.Projected.MorphismWordAt

open FrameChange

variable {p k l : ℕ} {E n : Type*} [Fintype n] [DecidableEq n]
    {obj : n → Fin (l + 1)} {grade : n → ℤ} {path coord : Fin (k + 1) → Fin (l + 1)}
    {m : Fin k → ℤ} {x : E}
    {P C B : Fin (k + 1) → Forms E (Matrix n n ℝ) p}
    {D : Fin (k + 1) → Forms E (Matrix n n ℝ) p → Forms E (Matrix n n ℝ) p}
    {Φ : Fin k → Forms E (Matrix n n ℝ) p → Forms E (Matrix n n ℝ) p}
    (h : MorphismWordAt obj grade path m P D Φ x) (F : ImageFrame obj grade path coord P C B x)

include h in
/-- Build the ambient word from maps, including maps with nonzero differential. -/
theorem wordAt : WordAt obj grade path m P D (representatives P Φ) x := by
  refine ⟨h.projection, h.graded, h.operators, ?_, ?_⟩
  · intro i
    have hp := h.projection i.castSucc
    exact ((h.maps i).maps hp.smooth hp.fixed).1
  · exact fun i => (h.maps i).slot (h.projection i.castSucc) (h.graded i.castSucc)

include h F

/-- Compressing the ambient word agrees with working directly on frame columns. -/
theorem compressed (i : Input k) :
    EqOnSlice x (transform m (word P D (representatives P Φ)) C B i)
      (coordinates D Φ C B i) := by
  cases i with
  | inl j => exact h.wordAt.compressed_object F j
  | inr i =>
    exact ((h.maps i).coordinate_matrix F (h.projection i.castSucc) (h.graded i.castSucc)).symm

theorem framed : FramedAt obj grade coord m (coordinates D Φ C B) x := by
  intro i d t ht v r c he
  rw [← h.compressed F i d t ht] at he
  exact F.framed h.wordAt.framed i d t ht v r c he

theorem smooth (i : Input k) : SmoothSliceAt (coordinates D Φ C B i) x :=
  (F.smooth (m := m) h.wordAt.smooth i).congr (h.compressed F i)

theorem flat : FlatAt (coordinates D Φ C B) x := by
  intro j d t ht
  have he := h.compressed F (.inl j)
  have hc := he.differential.add (he.product he 1)
  exact (hc d t ht).symm.trans (h.wordAt.compressed_flat F j d t ht)

end GlobalResolutions.Kernel.Bar.Projected.MorphismWordAt
