module

public import Resolution.Projective
public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
public import Mathlib.CategoryTheory.Abelian.Projective.Ext
public import Mathlib.CategoryTheory.Monoidal.Tor
public import Mathlib.LinearAlgebra.TensorProduct.Pi

/-!
# Minimal finite free resolutions

Let `M` be the image of the first matrix of an exact sequence of finite free modules. If the entries
of all later matrices annihilate a module `N`, then `Torᵢ(N, M)` is a power of `N`. If the entries
of the last nonzero matrix lie in a proper ideal, the projective dimension of `M` is the length of
the sequence.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped Matrix

namespace Resolution

variable {R : Type} [CommRing R] {rank : ℕ → ℕ}

/-- The chain complex of finite free modules whose differentials are the matrices after the first
one. -/
def freeComplex (D : ∀ i, Matrix (Fin (rank i)) (Fin (rank (i + 1))) R)
    (ex : ∀ i, Function.Exact (D (i + 1)).mulVec (D i).mulVec) : ChainComplex (ModuleCat R) ℕ :=
  ChainComplex.of (fun i ↦ ModuleCat.of R (Fin (rank (i + 1)) → R))
    (fun i ↦ ModuleCat.ofHom (D (i + 1)).mulVecLin)
    fun i ↦ ModuleCat.hom_ext (LinearMap.ext fun v ↦ (ex (i + 1)).apply_apply_eq_zero v)

/-- The differentials of `freeComplex` are the matrices after the first one. -/
theorem freeComplex_d (D : ∀ i, Matrix (Fin (rank i)) (Fin (rank (i + 1))) R)
    (ex : ∀ i, Function.Exact (D (i + 1)).mulVec (D i).mulVec) (i : ℕ) :
    (freeComplex D ex).d (i + 1) i = ModuleCat.ofHom (D (i + 1)).mulVecLin :=
  ChainComplex.of_d (fun i ↦ ModuleCat.of R (Fin (rank (i + 1)) → R))
    (fun i ↦ ModuleCat.ofHom (D (i + 1)).mulVecLin) i

/-- The free resolution of the image of the first matrix by the later matrices. -/
def freeResolution (D : ∀ i, Matrix (Fin (rank i)) (Fin (rank (i + 1))) R)
    (ex : ∀ i, Function.Exact (D (i + 1)).mulVec (D i).mulVec) :
    ProjectiveResolution (ModuleCat.of R (LinearMap.range (D 0).mulVecLin)) where
  complex := freeComplex D ex
  projective n := by
    change Projective (ModuleCat.of R (Fin (rank (n + 1)) → R))
    exact ModuleCat.projective_of_categoryTheory_projective _
  π := (ChainComplex.toSingle₀Equiv _ _).symm
    ⟨ModuleCat.ofHom (D 0).mulVecLin.rangeRestrict, by
      rw [freeComplex_d]
      exact ModuleCat.hom_ext (LinearMap.ext fun v ↦ Subtype.ext ((ex 0).apply_apply_eq_zero v))⟩
  quasiIso := ⟨fun n ↦ by
    cases n with
    | zero =>
      rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros']
      · refine ⟨(ShortComplex.moduleCat_exact_iff _).mpr fun v hv ↦ ?_,
          (ModuleCat.epi_iff_surjective _).mpr (D 0).mulVecLin.surjective_rangeRestrict⟩
        obtain ⟨w, hw⟩ := (ex 0 v).mp (congrArg Subtype.val hv)
        exact ⟨w, (congrArg (fun f ↦ f.hom w) (freeComplex_d D ex 0)).trans hw⟩
      · exact (freeComplex D ex).shape 0 0 (by simp)
      all_goals rfl
    | succ n =>
      rw [quasiIsoAt_iff_exactAt' _ _ (ChainComplex.exactAt_succ_single_obj _ _),
        HomologicalComplex.exactAt_iff' _ (n + 1 + 1) (n + 1) n (by simp) (by simp),
        ShortComplex.moduleCat_exact_iff]
      intro v hv
      obtain ⟨w, hw⟩ := (ex (n + 1) v).mp
        ((congrArg (fun f ↦ f.hom v) (freeComplex_d D ex n)).symm.trans hv)
      exact ⟨w, (congrArg (fun f ↦ f.hom w) (freeComplex_d D ex (n + 1))).trans hw⟩⟩

/-- A matrix whose entries annihilate `N` becomes zero after the tensor product with `N`. -/
private theorem lTensor_mulVecLin_eq_zero {m n : ℕ} {A : Matrix (Fin m) (Fin n) R} {N : Type}
    [AddCommGroup N] [Module R N] (zero : ∀ a b, ∀ x : N, A a b • x = 0) :
    A.mulVecLin.lTensor N = 0 := by
  refine TensorProduct.ext' fun x v ↦
    (TensorProduct.piScalarRight R R N (Fin m)).injective (funext fun a ↦ ?_)
  have entry : (A *ᵥ v) a • x = 0 := by
    rw [Matrix.mulVec, dotProduct, Finset.sum_smul]
    exact Finset.sum_eq_zero fun b _ ↦ by rw [mul_comm, mul_smul, zero, smul_zero]
  simpa using entry

/-- The homology of a chain complex of modules with zero differentials is isomorphic to the terms of
the complex. -/
private theorem nonempty_homology_iso {K : ChainComplex (ModuleCat R) ℕ}
    (zero : ∀ i, K.d (i + 1) i = 0) (i : ℕ) : Nonempty (K.homology i ≅ K.X i) := by
  have d_eq_zero (j k : ℕ) : K.d j k = 0 := by
    by_cases h : k + 1 = j
    · subst h
      exact zero k
    · exact K.shape j k h
  exact ⟨(ShortComplex.LeftHomologyData.ofZeros (K.sc i) (d_eq_zero _ _)
    (d_eq_zero _ _)).homologyIso⟩

/-- If all matrices after the first one annihilate `N`, then `Torᵢ(N, M)`, for `M` the image of the
first matrix, is the power of `N` with exponent the rank of the `i`-th resolving term. -/
theorem nonempty_tor_iso (D : ∀ i, Matrix (Fin (rank i)) (Fin (rank (i + 1))) R)
    (ex : ∀ i, Function.Exact (D (i + 1)).mulVec (D i).mulVec) (N : Type) [AddCommGroup N]
    [Module R N] (zero : ∀ i a b, ∀ x : N, D (i + 1) a b • x = 0) (i : ℕ) :
    Nonempty ((((Tor (ModuleCat R) i).obj (ModuleCat.of R N)).obj
      (ModuleCat.of R (LinearMap.range (D 0).mulVecLin))) ≅
        ModuleCat.of R (Fin (rank (i + 1)) → N)) := by
  let F := (MonoidalCategory.tensoringLeft (ModuleCat R)).obj (ModuleCat.of R N)
  obtain ⟨e⟩ := nonempty_homology_iso
    (K := (F.mapHomologicalComplex (ComplexShape.down ℕ)).obj (freeComplex D ex)) (fun j ↦ by
      change F.map ((freeComplex D ex).d (j + 1) j) = 0
      rw [freeComplex_d]
      exact ModuleCat.hom_ext (lTensor_mulVecLin_eq_zero (zero j))) i
  exact ⟨(freeResolution D ex).isoLeftDerivedObj F i ≪≫ e ≪≫
    (TensorProduct.piScalarRight R R N (Fin (rank (i + 1)))).toModuleIso⟩

/-- If the image of the first matrix has projective dimension less than `d`, then `Ext` vanishes in
degree `d`: every linear map `f` on the `d`-th resolving term with `f ∘ D (d + 1) = 0` is of the
form `g ∘ D d`. -/
private theorem exists_comp_mulVecLin_eq (D : ∀ i, Matrix (Fin (rank i)) (Fin (rank (i + 1))) R)
    (ex : ∀ i, Function.Exact (D (i + 1)).mulVec (D i).mulVec) {d : ℕ}
    (small : HasProjectiveDimensionLT (ModuleCat.of R (LinearMap.range (D 0).mulVecLin)) d)
    {N : Type} [AddCommGroup N] [Module R N] (f : (Fin (rank (d + 1)) → R) →ₗ[R] N)
    (hf : f ∘ₗ (D (d + 1)).mulVecLin = 0) :
    ∃ g : (Fin (rank d) → R) →ₗ[R] N, g ∘ₗ (D d).mulVecLin = f := by
  cases d with
  | zero =>
    have := ModuleCat.subsingleton_of_isZero
      (isZero_of_hasProjectiveDimensionLT_zero (ModuleCat.of R (LinearMap.range (D 0).mulVecLin)))
    refine ⟨0, LinearMap.ext fun v ↦ ?_⟩
    obtain ⟨w, rfl⟩ := (ex 0 v).mp (congrArg Subtype.val
      (Subsingleton.elim ((D 0).mulVecLin.rangeRestrict v) 0))
    exact (LinearMap.congr_fun hf w).symm
  | succ d =>
    let P := freeResolution D ex
    have cocycle : P.complex.d (d + 1 + 1) (d + 1) ≫ ModuleCat.ofHom f = 0 := by
      rw [show P.complex.d (d + 1 + 1) (d + 1) = _ from freeComplex_d D ex (d + 1)]
      exact ModuleCat.hom_ext hf
    obtain ⟨g, hg⟩ := (P.extMk_eq_zero_iff (Y := ModuleCat.of R N) (ModuleCat.ofHom f) (d + 1 + 1)
      rfl cocycle d rfl).mp (Abelian.Ext.eq_zero_of_hasProjectiveDimensionLT _ (d + 1) le_rfl)
    rw [show P.complex.d (d + 1) d = _ from freeComplex_d D ex d] at hg
    exact ⟨g.hom, congrArg ModuleCat.Hom.hom hg⟩

/-- The projective dimension of the image of the first matrix of an exact sequence with `d + 1`
terms after the first one is exactly `d`, if the entries of its last matrix lie in a proper
ideal. -/
theorem projectiveDimension_range_eq (D : ∀ i, Matrix (Fin (rank i)) (Fin (rank (i + 1))) R)
    (ex : ∀ i, Function.Exact (D (i + 1)).mulVec (D i).mulVec) {d : ℕ}
    (top : ∀ i, d + 1 < i → rank i = 0) (pos : 0 < rank (d + 1)) {I : Ideal R} (hI : I ≠ ⊤)
    (mem : ∀ a b, D d a b ∈ I) :
    projectiveDimension (ModuleCat.of R (LinearMap.range (D 0).mulVecLin)) = d := by
  refine le_antisymm
    ((projectiveDimension_le_iff _ _).mpr (hasProjectiveDimensionLE_range D ex top))
    ((projectiveDimension_ge_iff _ _).mpr fun small ↦ ?_)
  have : IsEmpty (Fin (rank (d + 1 + 1))) := by
    rw [top (d + 1 + 1) (by lia)]
    infer_instance
  let c : Fin (rank (d + 1)) := ⟨0, pos⟩
  obtain ⟨g, hg⟩ := exists_comp_mulVecLin_eq D ex small (I.mkQ ∘ₗ LinearMap.proj c)
    (Subsingleton.elim _ _)
  have zero : g ((D d).col c) = 0 := by
    rw [LinearMap.pi_apply_eq_sum_univ]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    obtain ⟨r, hr⟩ := I.mkQ_surjective (g fun j ↦ if a = j then 1 else 0)
    rw [← hr, ← map_smul]
    exact (Submodule.Quotient.mk_eq_zero I).mpr (I.mul_mem_right r (mem a c))
  have value := LinearMap.congr_fun hg (Pi.single c 1)
  rw [LinearMap.comp_apply, Matrix.mulVecLin_apply, Matrix.mulVec_single_one, zero,
    LinearMap.comp_apply, LinearMap.proj_apply, Pi.single_eq_same] at value
  exact hI ((Ideal.eq_top_iff_one I).mpr ((Submodule.Quotient.mk_eq_zero I).mp value.symm))

end Resolution
