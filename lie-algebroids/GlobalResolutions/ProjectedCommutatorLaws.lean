module

public import GlobalResolutions.ProjectedMapLinearity

@[expose] public section

/-!
# The differential on projected morphisms

The two mixed terms in the square cancel in every degree. In a composite
the differential on the intermediate image contributes with opposite signs.
-/

open scoped Matrix.Norms.Operator

namespace GlobalResolutions.Kernel.Bar.Projected

variable {p l : ℕ} {E n : Type*}

theorem commutator_id {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
    (D : Forms E R p → Forms E R p) (U : Forms E R p) :
    commutator 0 D id D U = 0 := by
  rw [commutator, id_eq, id_eq, zpow_zero, one_smul, sub_self]

variable [Fintype n] [DecidableEq n]
    {obj : n → Fin (l + 1)} {grade : n → ℤ} {a b c : Fin (l + 1)} {m r : ℤ} {x : E}
    {P Q S U : Forms E (Matrix n n ℝ) p}
    {Φ Ψ D F G : Forms E (Matrix n n ℝ) p → Forms E (Matrix n n ℝ) p}

namespace Morphism

variable (h : Morphism obj grade a b m x P Q Φ)

include h

private theorem map_zero : EqOnSlice x (Φ 0) 0 := by
  have hs : SmoothSliceAt (0 : Forms E (Matrix n n ℝ) p) x :=
    fun _ t _ => ⟨Set.univ, 0, isOpen_univ, Set.mem_univ t, contDiffOn_const, fun _ _ => rfl⟩
  have hf : Fixed x Q 0 := fun _ _ _ _ => mul_zero _
  have hz : FramedSlot obj grade b b 0 (0 : Forms E (Matrix n n ℝ) p) x :=
    fun _ _ _ _ => Submodule.zero_mem _
  have h0 (i : ℤ) (V : Forms E (Matrix n n ℝ) p) : product i V 0 = 0 := by
    have e := product_smul_right i V V 0
    rw [zero_smul ℝ V, zero_smul ℝ (product i V V)] at e
    exact e
  simpa only [h0] using h.linear hs hf hz hs

/-- The square vanishes on every smooth projected input, including mixed degrees. -/
theorem commutator_square (hd : Operator obj grade a x P D) (hf : Operator obj grade b x Q F)
    (hp : Projection x P) (sp : FramedSlot obj grade a a 0 P x)
    (hu : SmoothSliceAt U x) (hU : Fixed x Q U) :
    EqOnSlice x (commutator (m + 1) D (commutator m D Φ F) F U) 0 := by
  obtain ⟨hφ, hP⟩ := h.maps hu hU
  obtain ⟨hDφ, hD⟩ := hd.maps hφ hP
  obtain ⟨hFu, hF⟩ := hf.maps hu hU
  obtain ⟨hφF, hV⟩ := h.maps hFu hF
  obtain ⟨hFFu, hFF⟩ := hf.maps hFu hF
  have hz := (h.congr hFFu hFF (hf.square hu hU)).trans h.map_zero
  have he := hd.map_sub_smul hp sp hDφ hD hφF hV ((-1 : ℝ) ^ m)
  intro d t ht
  simp only [commutator, he d t ht, Pi.sub_apply, Pi.smul_apply, hd.square hφ hP d t ht,
    hz d t ht, Pi.zero_apply, smul_zero, sub_zero, zero_sub, zpow_add₀ (show (-1 : ℝ) ≠ 0 by simp),
    zpow_one, mul_neg_one]
  exact sub_eq_zero.mpr (neg_smul ((-1 : ℝ) ^ m) (D (Φ (F U)) d (x, t))).symm

/-- The graded derivation law only uses linearity on the intermediate image. -/
theorem commutator_comp (g : Morphism obj grade b c r x Q S Ψ)
    (hf : Operator obj grade b x Q F) (hg : Operator obj grade c x S G)
    (hq : Projection x Q) (sq : FramedSlot obj grade b b 0 Q x)
    (D : Forms E (Matrix n n ℝ) p → Forms E (Matrix n n ℝ) p)
    (hu : SmoothSliceAt U x) (hU : Fixed x S U) :
    EqOnSlice x (commutator (m + r) D (Φ ∘ Ψ) G U)
      (commutator m D Φ F (Ψ U) + (-1 : ℝ) ^ m • Φ (commutator r F Ψ G U)) := by
  obtain ⟨hψ, hQ⟩ := g.maps hu hU
  obtain ⟨hFψ, hF⟩ := hf.maps hψ hQ
  obtain ⟨hGu, hG⟩ := hg.maps hu hU
  obtain ⟨hψG, hV⟩ := g.maps hGu hG
  have he := h.map_sub_smul hq sq hFψ hF hψG hV ((-1 : ℝ) ^ r)
  intro d t ht
  simp only [commutator, Function.comp_apply, he d t ht, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_sub, smul_smul, zpow_add₀ (show (-1 : ℝ) ≠ 0 by simp)]
  exact (sub_add_sub_cancel _ _ _).symm

end Morphism

end GlobalResolutions.Kernel.Bar.Projected
