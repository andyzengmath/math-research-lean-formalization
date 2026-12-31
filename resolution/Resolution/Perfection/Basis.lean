module

public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.LocalRing.Module

/-!
# The projective dimension of the image of a matrix

If the image of a matrix has projective dimension at most `d + 1`, then the relations between its
columns form a module of projective dimension at most `d`. If the image of a matrix over a local
ring is projective, then some of its columns are a basis of the image.
-/

@[expose] public section

noncomputable section

open scoped Matrix

namespace Resolution

variable {R : Type} [CommRing R] {l m n : ℕ}

/-- If the columns of `B` generate the relations between the columns of `A` and the image of `A` has
projective dimension at most `d + 1`, then the image of `B` has projective dimension at most `d`. -/
theorem hasProjectiveDimensionLE_range_of_exact {A : Matrix (Fin m) (Fin n) R}
    {B : Matrix (Fin n) (Fin l) R} (ex : Function.Exact B.mulVec A.mulVec) {d : ℕ}
    (h : CategoryTheory.HasProjectiveDimensionLE
      (ModuleCat.of R (LinearMap.range A.mulVecLin)) (d + 1)) :
    CategoryTheory.HasProjectiveDimensionLE (ModuleCat.of R (LinearMap.range B.mulVecLin)) d := by
  have ker : LinearMap.ker A.mulVecLin.rangeRestrict = LinearMap.range B.mulVecLin := by
    rw [LinearMap.ker_rangeRestrict]
    exact LinearMap.exact_iff.mp ex
  rw [← ker]
  have free : CategoryTheory.Projective (ModuleCat.of R (Fin n → R)) :=
    ModuleCat.projective_of_categoryTheory_projective _
  exact (LinearMap.shortExact_shortComplexKer
    A.mulVecLin.surjective_rangeRestrict).hasProjectiveDimensionLT_X₁ (d + 1) inferInstance h

/-- If the image of a matrix over a local ring is projective, then a part of its columns is a basis
of the image. -/
theorem exists_submatrix_injective [IsLocalRing R] (B : Matrix (Fin m) (Fin n) R)
    (h : CategoryTheory.HasProjectiveDimensionLE
      (ModuleCat.of R (LinearMap.range B.mulVecLin)) 0) :
    ∃ (r : ℕ) (σ : Fin r → Fin n), Function.Injective (B.submatrix id σ).mulVec ∧
      LinearMap.range (B.submatrix id σ).mulVecLin = LinearMap.range B.mulVecLin := by
  have : Module.Projective R (LinearMap.range B.mulVecLin) :=
    (IsProjective.iff_projective _).mpr
      ((CategoryTheory.projective_iff_hasProjectiveDimensionLE_zero _).mpr h)
  have := Module.finitePresentation_of_projective R (LinearMap.range B.mulVecLin)
  -- The columns generate the image, so a part of them is a basis.
  let v (j : Fin n) : LinearMap.range B.mulVecLin := B.mulVecLin.rangeRestrict (Pi.single j 1)
  have span : Submodule.span R (Set.range v) = ⊤ := by
    have : Set.range v = B.mulVecLin.rangeRestrict '' Set.range (Pi.basisFun R (Fin n)) := by
      rw [← Set.range_comp]
      exact congrArg Set.range (funext fun j ↦ by simp [v])
    rw [this, Submodule.span_image, Module.Basis.span_eq, Submodule.map_top,
      LinearMap.range_rangeRestrict]
  obtain ⟨κ, a, β, hβ⟩ := Module.exists_basis_of_span_of_flat v span
  have := Module.Finite.finite_basis β
  obtain ⟨r, ⟨e⟩⟩ := Finite.exists_equiv_fin κ
  have value (u : Fin r → R) : B.submatrix id (a ∘ e.symm) *ᵥ u =
      ((β.reindex e).equivFun.symm u : Fin m → R) := by
    rw [Module.Basis.equivFun_symm_apply, Submodule.coe_sum]
    ext i
    simp [Matrix.mulVec, dotProduct, hβ, v, mul_comm]
  refine ⟨r, a ∘ e.symm, fun u u' h ↦ ?_, le_antisymm ?_ ?_⟩
  · exact (β.reindex e).equivFun.symm.injective (Subtype.ext (by rw [← value, ← value, h]))
  · rintro _ ⟨u, rfl⟩
    rw [Matrix.mulVecLin_apply, value]
    exact Subtype.prop _
  · intro z hz
    exact ⟨(β.reindex e).equivFun ⟨z, hz⟩, by
      rw [Matrix.mulVecLin_apply, value, LinearEquiv.symm_apply_apply]⟩

end Resolution
