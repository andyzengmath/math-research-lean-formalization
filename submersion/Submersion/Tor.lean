module

public import Submersion.Resolution
public import Mathlib.CategoryTheory.Monoidal.Tor
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Nonvanishing of the first derived tensor

Mathlib calls the functor derived in the *first* tensor variable `Tor'`. Thus the
resolution here is a resolution of the quotient, with the source ring held fixed.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

namespace Submersion

variable {R B : Type} [CommRing R] [CommRing B]

/-- Vanishing of the first derived tensor for the quotient implies injectivity of
the tensor of the ideal inclusion. -/
theorem tensor_injective_of_tor_zero (I : Ideal R) (M : Type)
    [AddCommGroup M] [Module R M]
    (h : IsZero (((Tor' (ModuleCat R) 1).obj (ModuleCat.of R (R ⧸ I))).obj
      (ModuleCat.of R M))) :
    Function.Injective (I.subtype.rTensor M) := by
  let P := projectiveResolution (ModuleCat.of R (R ⧸ I))
  let F := (tensoringRight (ModuleCat R)).obj (ModuleCat.of R M)
  let K := (F.mapHomologicalComplex (ComplexShape.down ℕ)).obj P.complex
  have hz : IsZero (K.homology 1) := h.of_iso (P.isoLeftDerivedObj F 1).symm
  have hex : K.ExactAt 1 := (K.exactAt_iff_isZero_homology 1).mpr hz
  have ex := (K.exactAt_iff' 2 1 0 (by simp) (by simp)).mp hex
  apply tensor_injective_of_exact_resolution I (P.complex.d 2 1).hom
    (P.complex.d 1 0).hom (P.π.f 0).hom
  · exact ModuleCat.hom_ext_iff.mp (P.complex.d_comp_d 2 1 0)
  · exact LinearMap.exact_iff.mpr P.exact₀.moduleCat_range_eq_ker.symm
  · exact (ModuleCat.epi_iff_surjective (P.π.f 0)).mp inferInstance
  · exact LinearMap.exact_iff.mpr ex.moduleCat_range_eq_ker.symm

/-- The actual derived tensor object for the specified ring map and test ideal. -/
abbrev quotientTor (φ : R →+* B) (I : Ideal R) : ModuleCat R :=
  letI := φ.toAlgebra
  ((Tor' (ModuleCat R) 1).obj (ModuleCat.of R (R ⧸ I))).obj (ModuleCat.of R B)

theorem Obstruction.tor {φ : R →+* B} {n : ℕ} (h : Obstruction φ n) :
    ∃ a : Fin n → R, Nontrivial (quotientTor φ (rowIdeal a)) := by
  let _ := φ.toAlgebra
  obtain ⟨a, b, nonzero, killed⟩ := h.tensor
  refine ⟨a, ?_⟩
  rw [← not_subsingleton_iff_nontrivial, ← ModuleCat.isZero_iff_subsingleton]
  intro zero
  apply nonzero
  apply tensor_injective_of_tor_zero (rowIdeal a) B zero
  apply (TensorProduct.lid R B).injective
  rw [map_zero, map_zero]
  exact killed

end Submersion
