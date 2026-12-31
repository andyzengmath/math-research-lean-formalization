module

public import GlobalResolutions.ProjectedMapAction
public import GlobalResolutions.ProjectedAssociativity

@[expose] public section

/-!
# Left multiplication on projected columns
-/

open scoped Matrix.Norms.Operator

namespace GlobalResolutions.Kernel.Bar.Projected

variable {p l : ℕ} {E n : Type*} [Fintype n] [DecidableEq n]
    {obj : n → Fin (l + 1)} {grade : n → ℤ} {a b : Fin (l + 1)} {m : ℤ} {x : E}
    {P Q Y : Forms E (Matrix n n ℝ) p}

/-- Any smooth graded matrix with image in P acts on projected columns.
The source projection enters only in recovering the matrix from the action. -/
theorem left_morphism (hy : SmoothSliceAt Y x) (hf : Fixed x P Y)
    (hs : FramedSlot obj grade a b m Y x) :
    Morphism obj grade a b m x P Q (product m Y) where
  congr := fun {_ _} _ _ he => EqOnSlice.product (fun _ _ _ => rfl) he m
  maps := fun {U} hu _ => ⟨hy.product hu m, hf.product U m⟩
  degree := fun {_ _ _} _ _ h => hs.product h
  linear := by
    intro U V c r _ _ _ _ d t _
    rw [product_assoc]

/-- Characterize the values on Q of all degree-m right-linear maps. -/
theorem morphism_iff (hq : Projection x Q) (sq : FramedSlot obj grade b b 0 Q x) :
    (SmoothSliceAt Y x ∧ Fixed x P Y ∧ FramedSlot obj grade a b m Y x ∧
      EqOnSlice x (product m Y Q) Y) ↔
    ∃ Φ, Morphism obj grade a b m x P Q Φ ∧ EqOnSlice x (Φ Q) Y := by
  constructor
  · rintro ⟨hy, hf, hs, he⟩
    exact ⟨_, left_morphism hy hf hs, he⟩
  · rintro ⟨Φ, h, he⟩
    obtain ⟨hy, hf⟩ := h.maps hq.smooth hq.fixed
    have hr := (he.symm.product (fun _ _ _ => rfl) m).trans ((h.supported hq sq).2.trans he)
    refine ⟨hy.congr he, ?_, ?_, hr⟩
    · intro d t ht v
      rw [← he d t ht]
      exact hf d t ht v
    · intro d t ht v
      rw [← he d t ht]
      exact h.slot hq sq d t ht v

end GlobalResolutions.Kernel.Bar.Projected
