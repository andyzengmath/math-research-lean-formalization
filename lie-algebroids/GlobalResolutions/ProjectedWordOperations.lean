module

public import GlobalResolutions.ProjectedWordCoordinates

@[expose] public section

/-!
# Hom differentials and adjacent compositions in the coordinate word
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

include h F

theorem hom (i : Fin k) :
    let f := coordinates D Φ C B
    EqOnSlice x
      (product 0 (B i.succ) (commutator (m i) (D i.succ) (Φ i) (D i.castSucc) (C i.castSucc)))
      (homDifferential (m i) (f (.inl i.succ)) (f (.inr i)) (f (.inl i.castSucc))) :=
  (h.maps i).coordinate_hom F (h.operators i.succ) (h.operators i.castSucc)

theorem composition (i j : Fin k) (he : i.castSucc = j.succ) :
    let f := coordinates D Φ C B
    EqOnSlice x (product 0 (B i.succ) ((Φ i ∘ Φ j) (C j.castSucc)))
      (product (m i) (f (.inr i)) (f (.inr j))) := by
  have hi := h.maps i
  rw [he] at hi
  simp only [coordinates, Sum.elim_inr, he]
  exact hi.coordinate_comp F (h.maps j)

/-- The Hom matrix transforms by the arrow formula, including when
differentiating the frame contributes a nonzero correction. -/
theorem transform_hom (i : Fin k) :
    let f := word P D (representatives P Φ)
    let g := transform m f C B
    EqOnSlice x (product (m i + 1)
      (product 0 (B i.succ)
        (homDifferential (m i) (f (.inl i.succ)) (f (.inr i)) (f (.inl i.castSucc))))
      (C i.castSucc))
      (homDifferential (m i) (g (.inl i.succ)) (g (.inr i)) (g (.inl i.castSucc))) := by
  have hc := (h.compressed F (.inl i.succ)).hom
    (h.compressed F (.inr i)) (h.compressed F (.inl i.castSucc)) (m i)
  have he := (h.maps i).commutator_on_fixed (h.operators i.succ) (h.operators i.castSucc)
    (h.projection i.castSucc) (h.graded i.castSucc) (h.projection i.succ) (h.graded i.succ)
    (F.columns.smooth i.castSucc) (fixed_columns F i.castSucc)
  refine EqOnSlice.trans ?_ ((h.hom F i).trans hc.symm)
  have hr : EqOnSlice x (B i.succ) (B i.succ) := fun _ _ _ => rfl
  simpa only [word, Sum.elim_inl, Sum.elim_inr, representatives, product_assoc, zero_add]
    using (hr.product he 0).symm

/-- The intermediate projection acts as the identity on the second map. -/
theorem transform_composition (i j : Fin k) (he : i.castSucc = j.succ) :
    let f := word P D (representatives P Φ)
    let g := transform m f C B
    EqOnSlice x
      (product (m i + m j) (product 0 (B i.succ) (product (m i) (f (.inr i)) (f (.inr j))))
        (C j.castSucc))
      (product (m i) (g (.inr i)) (g (.inr j))) := by
  have hc := (h.compressed F (.inr i)).product (h.compressed F (.inr j)) (m i)
  refine EqOnSlice.trans ?_ ((h.composition F i j he).trans hc.symm)
  have hi := h.maps i
  rw [he] at hi
  have hg := h.maps j
  have hu := hi.comp_matrix hg (h.projection j.succ) (h.graded j.succ)
    (h.projection j.castSucc)
  have hf := (hi.comp hg).coordinate_matrix F (h.projection j.castSucc) (h.graded j.castSucc)
  simp only [word, representatives, Sum.elim_inr, he]
  exact (hf.trans ((EqOnSlice.product (fun _ _ _ => rfl) hu 0).product
    (fun _ _ _ => rfl) (m i + m j))).symm

end GlobalResolutions.Kernel.Bar.Projected.MorphismWordAt
