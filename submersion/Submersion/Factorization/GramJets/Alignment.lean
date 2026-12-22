module

public import Submersion.Interval.Rational.ComplexStructure
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-!
# Aligning an isotropic residue with a fixed complex structure

One real reflection treats a new row and fixes every previously
aligned row. The procedure works for zero and dependent residues.
-/

@[expose] public section

noncomputable section

namespace Submersion.Factorization.GramJets

open Submersion.Interval.Local.Rational

open scoped InnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ι : Type} {A B : ι → Twin E}

theorem twice (u : Twin E) : turn E (turn E u) = -u := by
  change turn E (turn E (pair u.fst u.snd)) = -u
  rw [turn_apply, turn_apply]
  rfl

theorem turn_pair (u v : Twin E) : ⟪turn E u, turn E v⟫_ℝ = ⟪u, v⟫_ℝ := by
  rw [turn_inner, twice, inner_neg_right, neg_neg]

theorem turn_orthogonal (v : Twin E) : ⟪v, turn E v⟫_ℝ = 0 := by
  linarith [turn_inner v v, real_inner_comm v (turn E v)]

structure Isotropic (A B : ι → Twin E) : Prop where
  same : ∀ i j, ⟪A i, A j⟫_ℝ = ⟪B i, B j⟫_ℝ
  skew : ∀ i j, ⟪A i, B j⟫_ℝ + ⟪B i, A j⟫_ℝ = 0

theorem Isotropic.rotate (h : Isotropic A B) (L : Twin E ≃ₗᵢ[ℝ] Twin E) :
    Isotropic (L ∘ A) (L ∘ B) := by
  constructor
  · intro i j
    simpa only [Function.comp_apply, LinearIsometryEquiv.inner_map_map] using h.same i j
  intro i j
  simpa only [Function.comp_apply, LinearIsometryEquiv.inner_map_map] using h.skew i j

theorem Isotropic.reflect (h : Isotropic A B) (i : ι) :
    ∃ R : Twin E ≃ₗᵢ[ℝ] Twin E, R (A i) = turn E (R (B i)) ∧
      ∀ j, A j = turn E (B j) → R (A j) = turn E (R (B j)) := by
  let w := A i - turn E (B i)
  let R := (ℝ ∙ w)ᗮ.reflection
  have fix (v : Twin E) (hv : ⟪v, w⟫_ℝ = 0) : R v = v :=
    Submodule.reflection_mem_subspace_eq_self
      (Submodule.mem_orthogonal_singleton_iff_inner_left.mpr hv)
  have norm : ‖A i‖ = ‖turn E (B i)‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, turn_pair, h.same]
  have ortho : ⟪B i, w⟫_ℝ = 0 := by
    rw [show w = A i - turn E (B i) from rfl, inner_sub_right, turn_orthogonal]
    linarith [h.skew i i, real_inner_comm (A i) (B i)]
  refine ⟨R, by rw [fix _ ortho]; exact Submodule.reflection_sub norm, ?_⟩
  intro j e
  have l : ⟪A j, w⟫_ℝ = 0 := by
    rw [show w = A i - turn E (B i) from rfl, inner_sub_right, h.same, e, turn_pair, sub_self]
  have r : ⟪B j, w⟫_ℝ = 0 := by
    rw [show w = A i - turn E (B i) from rfl, inner_sub_right]
    have g := h.skew j i
    rw [e, turn_inner] at g
    linarith
  rw [fix _ l, fix _ r, e]

theorem Isotropic.align (h : Isotropic A B) (s : Finset ι) :
    ∃ L : Twin E ≃ₗᵢ[ℝ] Twin E, ∀ i ∈ s, L (A i) = turn E (L (B i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨LinearIsometryEquiv.refl _ _, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨L, l⟩ := ih
    obtain ⟨R, first, preserve⟩ := (h.rotate L).reflect i
    refine ⟨L.trans R, fun j hj ↦ ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact first
    exact preserve _ (l j hj)

end Submersion.Factorization.GramJets
