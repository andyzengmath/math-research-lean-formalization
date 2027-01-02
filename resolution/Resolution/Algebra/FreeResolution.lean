module

public import Resolution.Algebra.ProjectiveResolution
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.TensorProduct.Pi

/-!
# Minimal finite free resolutions

Let `M` be the image of the first matrix of an exact sequence `F₀ ← F₁ ← F₂ ← ⋯` of finite free
modules. If the entries of all later matrices annihilate a module `N`, then `Torᵢ(N, M)` is the
power of `N` whose exponent is the rank of `Fᵢ₊₁`. If `F_{d+1}` is the last nonzero module, the
projective dimension of `M` is at most `d`, and it is `d` if the entries of the matrix from
`F_{d+1}` to `F_d` lie in a proper ideal.

These are the results of `Resolution.Algebra.ProjectiveResolution` for sequences that are given by
matrices.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped Matrix

namespace Resolution

variable {R : Type} [CommRing R] {rank : ℕ → ℕ}

/-- The matrices of an exact sequence of finite free modules define a free resolution of a module
`M`, given a surjection `ε` onto `M` whose kernel is the image of the first matrix. -/
theorem isExactResolution_mulVecLin (D : ∀ i, Matrix (Fin (rank i)) (Fin (rank (i + 1))) R)
    (ex : ∀ i, Function.Exact (D (i + 1)).mulVec (D i).mulVec) {M : Type} [AddCommGroup M]
    [Module R M] {ε : (Fin (rank 0) → R) →ₗ[R] M} (surj : Function.Surjective ε)
    (hε : Function.Exact (D 0).mulVec ε) :
    IsExactResolution (P := fun i ↦ Fin (rank i) → R) (fun i ↦ (D i).mulVecLin) ε :=
  ⟨surj, hε, ex⟩

/-- An exact pair of matrices stays exact if the target of the second map is replaced by its
image. -/
theorem exact_rangeRestrict {a b e : ℕ} {A : Matrix (Fin a) (Fin b) R}
    {B : Matrix (Fin b) (Fin e) R} (ex : Function.Exact B.mulVec A.mulVec) :
    Function.Exact B.mulVec A.mulVecLin.rangeRestrict :=
  fun v ↦ Subtype.ext_iff.trans (ex v)

/-- The later matrices of an exact sequence define a free resolution of the image of the first
matrix. -/
theorem isExactResolution_rangeRestrict (D : ∀ i, Matrix (Fin (rank i)) (Fin (rank (i + 1))) R)
    (ex : ∀ i, Function.Exact (D (i + 1)).mulVec (D i).mulVec) :
    IsExactResolution (P := fun i ↦ Fin (rank (i + 1)) → R) (fun i ↦ (D (i + 1)).mulVecLin)
      (D 0).mulVecLin.rangeRestrict :=
  ⟨(D 0).mulVecLin.surjective_rangeRestrict, exact_rangeRestrict (ex 0), fun i ↦ ex (i + 1)⟩

/-- If all matrices after the first one annihilate `N`, then `Torᵢ(N, M)`, for `M` the image of the
first matrix, is the power of `N` with exponent the rank of the `i`-th resolving term. -/
theorem nonempty_tor_iso (D : ∀ i, Matrix (Fin (rank i)) (Fin (rank (i + 1))) R)
    (ex : ∀ i, Function.Exact (D (i + 1)).mulVec (D i).mulVec) (N : Type) [AddCommGroup N]
    [Module R N] (zero : ∀ i a b, ∀ x : N, D (i + 1) a b • x = 0) (i : ℕ) :
    Nonempty ((((Tor (ModuleCat R) i).obj (ModuleCat.of R N)).obj
      (ModuleCat.of R (LinearMap.range (D 0).mulVecLin))) ≅
        ModuleCat.of R (Fin (rank (i + 1)) → N)) := by
  obtain ⟨e⟩ := (isExactResolution_rangeRestrict D ex).nonempty_tor_iso N (fun j ↦ by
    refine TensorProduct.ext' fun x v ↦
      (TensorProduct.piScalarRight R R N (Fin (rank (j + 1)))).injective (funext fun a ↦ ?_)
    have entry : (D (j + 1) *ᵥ v) a • x = 0 := by
      rw [Matrix.mulVec, dotProduct, Finset.sum_smul]
      exact Finset.sum_eq_zero fun b _ ↦ by rw [mul_comm, mul_smul, zero, smul_zero]
    simpa using entry) i
  exact ⟨e ≪≫ (TensorProduct.piScalarRight R R N (Fin (rank (i + 1)))).toModuleIso⟩

/-- The image of the first matrix of a finite exact sequence of free modules has projective
dimension less than the length. -/
theorem hasProjectiveDimensionLE_range (D : ∀ i, Matrix (Fin (rank i)) (Fin (rank (i + 1))) R)
    (ex : ∀ i, Function.Exact (D (i + 1)).mulVec (D i).mulVec) {d : ℕ}
    (hd : ∀ i, d + 1 < i → rank i = 0) :
    HasProjectiveDimensionLE (ModuleCat.of R (LinearMap.range (D 0).mulVecLin)) d := by
  refine (isExactResolution_rangeRestrict D ex).hasProjectiveDimensionLE fun i hi ↦ ?_
  have : IsEmpty (Fin (rank (i + 1))) := by
    rw [hd (i + 1) (by lia)]
    infer_instance
  infer_instance

/-- The projective dimension of the image of the first matrix of an exact sequence with `d + 1`
terms after the first one is exactly `d`, if the last term is not zero and the entries of the last
matrix lie in a proper ideal. -/
theorem projectiveDimension_range_eq (D : ∀ i, Matrix (Fin (rank i)) (Fin (rank (i + 1))) R)
    (ex : ∀ i, Function.Exact (D (i + 1)).mulVec (D i).mulVec) {d : ℕ}
    (top : ∀ i, d + 1 < i → rank i = 0) (pos : 0 < rank (d + 1)) {I : Ideal R} (hI : I ≠ ⊤)
    (mem : ∀ a b, D d a b ∈ I) :
    projectiveDimension (ModuleCat.of R (LinearMap.range (D 0).mulVecLin)) = d := by
  let c : Fin (rank (d + 1)) := ⟨0, pos⟩
  refine (isExactResolution_rangeRestrict D ex).projectiveDimension_eq (fun i hi ↦ ?_) (I := I)
    (fun i hi v ↦ ?_) (N := R ⧸ I) (fun r hr y ↦ ?_) (f := I.mkQ ∘ₗ LinearMap.proj c) fun zero ↦ ?_
  · have : IsEmpty (Fin (rank (i + 1))) := by
      rw [top (i + 1) (by lia)]
      infer_instance
    infer_instance
  · subst hi
    rw [Matrix.mulVecLin_apply, pi_eq_sum_univ (D (i + 1) *ᵥ v)]
    refine Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem_smul ?_ trivial
    change ∑ b, D (i + 1) a b * v b ∈ I
    exact Submodule.sum_mem _ fun b _ ↦ I.mul_mem_right _ (mem a b)
  · obtain ⟨y, rfl⟩ := I.mkQ_surjective y
    rw [← map_smul]
    exact (Submodule.Quotient.mk_eq_zero I).mpr (I.mul_mem_right y hr)
  · have value := LinearMap.congr_fun zero (Pi.single c 1)
    rw [LinearMap.comp_apply, LinearMap.proj_apply, Pi.single_eq_same] at value
    exact hI ((Ideal.eq_top_iff_one I).mpr ((Submodule.Quotient.mk_eq_zero I).mp value))

end Resolution
