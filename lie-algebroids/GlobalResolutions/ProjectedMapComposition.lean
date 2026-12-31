module

public import GlobalResolutions.ProjectedMapAction

@[expose] public section

/-!
# Composition of projected maps
-/

open scoped Matrix.Norms.Operator

namespace GlobalResolutions.Kernel.Bar.Projected

variable {p l : ℕ} {E n : Type*} [Fintype n] [DecidableEq n]
    {obj : n → Fin (l + 1)} {grade : n → ℤ} {a b c : Fin (l + 1)} {m r : ℤ} {x : E}
    {P Q S U V W : Forms E (Matrix n n ℝ) p}
    {Φ Ψ D F : Forms E (Matrix n n ℝ) p → Forms E (Matrix n n ℝ) p}

/-- The identity on a projected module has projection matrix P. -/
theorem identity (obj : n → Fin (l + 1)) (grade : n → ℤ) (a : Fin (l + 1)) (x : E)
    (P : Forms E (Matrix n n ℝ) p) : Morphism obj grade a a 0 x P P id where
  congr := fun {_ _} _ _ he => he
  maps := fun {_} hu hf => ⟨hu, hf⟩
  degree := by
    intro U c r _ _ hs
    rw [zero_add]
    exact hs
  linear := by
    intro U V c r _ _ _ _
    rw [zero_add]
    exact fun _ _ _ => rfl

namespace Morphism

variable (h : Morphism obj grade a b m x P Q Φ)
    (g : Morphism obj grade b c r x Q S Ψ)

include h g

theorem comp : Morphism obj grade a c (m + r) x P S (Φ ∘ Ψ) where
  congr := by
    intro U V hu hf he
    obtain ⟨hs, hg⟩ := g.maps hu hf
    exact h.congr hs hg (g.congr hu hf he)
  maps := by
    intro U hu hf
    obtain ⟨hs, hg⟩ := g.maps hu hf
    exact h.maps hs hg
  degree := by
    intro U j n hu hf hU
    obtain ⟨hs, hg⟩ := g.maps hu hf
    rw [add_assoc]
    exact h.degree hs hg (g.degree hu hf hU)
  linear := by
    intro U V j n hu hf hU hv
    obtain ⟨hs, hg⟩ := g.maps hu hf
    obtain ⟨ht, hk⟩ := g.maps (hu.product hv n) (hf.product V n)
    rw [add_assoc]
    exact (h.congr ht hk (g.linear hu hf hU hv)).trans
      (h.linear hs hg (g.degree hu hf hU) hv)

/-- The image condition on Ψ gives the ordered product of the two matrices. -/
theorem comp_matrix (hq : Projection x Q) (sq : FramedSlot obj grade b b 0 Q x)
    (hs : Projection x S) :
    EqOnSlice x ((Φ ∘ Ψ) S) (product m (Φ Q) (Ψ S)) := by
  obtain ⟨hu, hf⟩ := g.maps hs.smooth hs.fixed
  exact h.action_eq hq sq hu hf

end Morphism

end GlobalResolutions.Kernel.Bar.Projected
