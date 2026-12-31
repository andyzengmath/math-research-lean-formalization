module

public import GlobalResolutions.ProjectedActionSquare

@[expose] public section

/-!
# Realization of graded differentials on projected columns
-/

open scoped Matrix.Norms.Operator

namespace GlobalResolutions.Kernel.Bar.Projected

variable {p l : ℕ} {E n : Type*} [Fintype n] [DecidableEq n]
    {obj : n → Fin (l + 1)} {grade : n → ℤ} {a : Fin (l + 1)} {x : E}
    {P K : Forms E (Matrix n n ℝ) p}

/-- The matrix action realizes every graded solution of the generator equations. -/
theorem Generators.operator (g : Generators x P K) (hp : Projection x P)
    (sp : FramedSlot obj grade a a 0 P x) (sk : FramedSlot obj grade a a 1 K x) :
    Operator obj grade a x P (action P K) where
  congr := fun {_ _} _ _ he => action_congr P K he
  maps := fun {_} hu _ => action_maps hp g.smooth g.fixed hu
  degree := fun {_ _ _} hu _ hs => action_slot sp sk hu hs
  leibniz := fun {_ _ _ m} hu hf _ hv => projected_leibniz hp K hu hf hv m
  square := fun {_} hu hf => g.action_square hp hu hf

/-- Characterize the possible generator values in every simplex dimension. -/
theorem operator_iff (hp : Projection x P) (sp : FramedSlot obj grade a a 0 P x) :
    (Generators x P K ∧ FramedSlot obj grade a a 1 K x) ↔
      ∃ D, Operator obj grade a x P D ∧ EqOnSlice x (D P) K := by
  constructor
  · rintro ⟨g, sk⟩
    exact ⟨_, g.operator hp sp sk, g.retract⟩
  · rintro ⟨D, h, he⟩
    have ha := smooth_ambient hp (h.maps hp.smooth hp.fixed).1
    have hc := (h.restrict hp sp hp.smooth hp.fixed).trans he
    apply And.intro
    · apply (generators_iff hp ha hc).mpr
      refine ⟨?_, (h.generators hp sp).flat hp⟩
      intro d t ht v
      rw [← he d t ht]
      exact (h.maps hp.smooth hp.fixed).2 d t ht v
    · intro d t ht v
      rw [← he d t ht]
      exact h.degree hp.smooth hp.fixed sp d t ht v

end GlobalResolutions.Kernel.Bar.Projected
