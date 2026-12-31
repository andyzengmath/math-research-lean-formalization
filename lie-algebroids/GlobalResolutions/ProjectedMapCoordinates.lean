module

public import GlobalResolutions.ProjectedCoordinateAction
public import GlobalResolutions.ProjectedMapComposition

@[expose] public section

/-!
# Right-linear maps in moving frames
-/

open scoped Matrix.Norms.Operator

namespace GlobalResolutions.Kernel.Bar.Projected

open FrameChange

variable {p k l : ℕ} {E n : Type*} [Fintype n] [DecidableEq n]
    {obj : n → Fin (l + 1)} {grade : n → ℤ} {path coord : Fin (k + 1) → Fin (l + 1)}
    {x : E} {P C B : Fin (k + 1) → Forms E (Matrix n n ℝ) p}
    {U : Forms E (Matrix n n ℝ) p}
    {Φ Ψ D G : Forms E (Matrix n n ℝ) p → Forms E (Matrix n n ℝ) p}
    {m r : ℤ} {a b c : Fin (k + 1)}
    (F : ImageFrame obj grade path coord P C B x)

include F

/-- The identity in the frame is the unit of its coordinate block. -/
theorem coordinate_id (a : Fin (k + 1)) :
    EqOnSlice x (product 0 (B a) (id (C a))) (constantForm E p (projector obj (coord a))) := by
  intro d t ht
  apply ContinuousAlternatingMap.ext
  intro v
  rw [id_eq, (F.rows.zero a).product_left _ d ht]
  by_cases hd : d = 0
  · subst d
    rw [Subsingleton.elim (α := Fin 0 → Times p) v ![], F.retract a t ht]
    rfl
  · rw [(F.columns.zero a) d hd t ht, constantForm_of_ne _ hd]
    exact mul_zero _

namespace Morphism

variable (h : Morphism obj grade (path a) (path b) m x (P a) (P b) Φ)

include h

/-- Act in coordinates on a projected input of arbitrary mixed degrees. -/
theorem coordinate (hu : SmoothSliceAt U x) (hf : Fixed x (P b) U) :
    EqOnSlice x (product 0 (B a) (Φ U))
      (product m (product 0 (B a) (Φ (C b))) (product 0 (B b) U)) := by
  have hl := h.linear (F.columns.smooth b) (fixed_columns F b) (F.columns.slot b)
    ((F.rows.smooth b).product hu 0)
  rw [add_zero] at hl
  have he := (h.congr hu hf (reconstruct F b hf).symm).trans hl
  simpa only [product_assoc, zero_add] using
    EqOnSlice.product (U := B a) (U' := B a) (fun _ _ _ => rfl) he 0

/-- The two maps compose in the original order even when labels repeat. -/
theorem coordinate_comp (g : Morphism obj grade (path b) (path c) r x (P b) (P c) Ψ) :
    EqOnSlice x (product 0 (B a) ((Φ ∘ Ψ) (C c)))
      (product m (product 0 (B a) (Φ (C b))) (product 0 (B b) (Ψ (C c)))) := by
  rw [Function.comp_apply]
  obtain ⟨hu, hf⟩ := g.maps (F.columns.smooth c) (fixed_columns F c)
  exact coordinate F (a := a) (b := b) h hu hf

/-- Compare the compressed representative with evaluation on the frame columns. -/
theorem coordinate_matrix (hq : Projection x (P b))
    (sq : FramedSlot obj grade (path b) (path b) 0 (P b) x) :
    EqOnSlice x (product 0 (B a) (Φ (C b)))
      (product m (product 0 (B a) (Φ (P b))) (C b)) := by
  have he := h.action_eq hq sq (F.columns.smooth b) (fixed_columns F b)
  simpa only [product_assoc, zero_add] using
    EqOnSlice.product (U := B a) (U' := B a) (fun _ _ _ => rfl) he 0

end Morphism

end GlobalResolutions.Kernel.Bar.Projected
