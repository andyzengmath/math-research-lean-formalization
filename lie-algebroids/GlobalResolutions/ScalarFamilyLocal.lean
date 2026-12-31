module

public import GlobalResolutions.ProjectedImage

@[expose] public section

/-!
# Locality and gluing for families of relative forms

Agreement is tested on the closed simplex at each covered parameter.
The local ambient extensions can be chosen independently on each piece.
-/

open Set

namespace GlobalResolutions.Kernel.Bar

variable {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedRing A] [NormedAlgebra ℝ A] {p : ℕ}

theorem SmoothForms.of_local {P : Set E} {F : Forms E A p}
    (hl : ∀ x ∈ P, ∃ (U : Set E) (V : Forms E A p), IsOpen U ∧ x ∈ U ∧
      SmoothForms (P ∩ U) V ∧ ∀ y ∈ P ∩ U, Projected.EqOnSlice y F V) :
    SmoothForms P F := by
  intro d z hz
  obtain ⟨U, V, ho, hx, hs, he⟩ := hl z.1 hz.1
  obtain ⟨W, g, hW, hzW, hg, eg⟩ := hs d z ⟨⟨hz.1, hx⟩, hz.2⟩
  refine ⟨W ∩ Prod.fst ⁻¹' U, g, hW.inter (ho.preimage continuous_fst), ⟨hzW, hx⟩,
    hg.mono inter_subset_left, ?_⟩
  intro w hw
  have hy : w.1 ∈ P ∩ U := ⟨hw.1.1, hw.2.2⟩
  exact (he w.1 hy d w.2 hw.1.2).trans (eg ⟨⟨hy, hw.1.2⟩, hw.2.1⟩)

theorem glue_smoothForms {ι : Type*} (P : Set E) (U : ι → Set E) (V : ι → Forms E A p)
    (ho : ∀ i, IsOpen (U i)) (hc : P ⊆ ⋃ i, U i)
    (hs : ∀ i, SmoothForms (P ∩ U i) (V i))
    (he : ∀ i j y, y ∈ P → y ∈ U i → y ∈ U j → Projected.EqOnSlice y (V i) (V j)) :
    ∃ F, SmoothForms P F ∧ ∀ i y, y ∈ P ∩ U i → Projected.EqOnSlice y F (V i) := by
  classical
  let F : Forms E A p := fun d z =>
    if h : ∃ i, z.1 ∈ U i then V h.choose d z else 0
  have agree : ∀ i y, y ∈ P ∩ U i → Projected.EqOnSlice y F (V i) := by
    intro i y hy d t ht
    have h : ∃ j, y ∈ U j := ⟨i, hy.2⟩
    dsimp only [F]
    rw [dite_eq_left h]
    exact he _ i y hy.1 h.choose_spec hy.2 d t ht
  refine ⟨F, SmoothForms.of_local ?_, agree⟩
  intro x hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hc hx)
  exact ⟨U i, V i, ho i, hi, hs i, agree i⟩

end GlobalResolutions.Kernel.Bar
