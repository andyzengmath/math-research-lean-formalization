module

public import Resolution.Analysis.Matrices
public import Resolution.Euler.Homological
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Topology.Semicontinuity.Hemicontinuity

/-!
# The blocks of the residue

Let `C₀(s)` be a smooth family of real square matrices, for example the residue of an Euler
equation, which consists of the values of the coefficient matrix at the zero section. Near a
parameter `s₀` there are smooth families of invertible matrices `P(s)` and of block diagonal
matrices `D(s)` with `P C₀ = D P`. There is one block for each integer eigenvalue `n` of `C₀(s₀)`,
and the eigenvalues of this block are near `n`. The eigenvalues of the last block are not near any
integer. This is `exists_residue_blocks`, the first step in the proof of Lemma 3.3 of the paper.

The paper uses the spectral projections `(2 π i)⁻¹ ∫ (z - C₀(s))⁻¹ dz`. Here the matrix `C₀(s₀)` is
brought to a block diagonal form `D₀ = P₀ C₀(s₀) P₀⁻¹` by the Fitting decompositions for the integer
eigenvalues. For the parameters near `s₀` the equation `(1 + H) A = (D₀ + M) (1 + H)` with
`A = P₀ C₀(s) P₀⁻¹` is solved by the implicit function theorem, where `M` is block diagonal and the
diagonal blocks of `H` are zero. The derivative of this equation with respect to `(H, M)` at
`s = s₀`, `H = M = 0` is the homological operator of degree `0`, which is injective because
different blocks of `D₀` have no common eigenvalue. The eigenvalues depend continuously on the
matrix, so they remain in given neighborhoods for the parameters near `s₀`.

The eigenvalues of a block triangular matrix are those of its diagonal blocks
(`mem_spectrum_iff_of_blockTriangular`).
-/

@[expose] public section

noncomputable section

open Filter Topology TopologicalSpace
open scoped ContDiff Matrix

namespace Resolution

/-! ### The eigenvalues of block matrices -/

section Spectrum

variable {ι κ : Type} [Fintype ι] [DecidableEq ι]

/-- The eigenvalues of a block are the complex zeros of its characteristic polynomial. -/
private theorem mem_blockSpectrum_iff [DecidableEq κ] {D : Matrix ι ι ℝ} {block : ι → κ} {k : κ}
    {z : ℂ} : z ∈ blockSpectrum D block k ↔
      Polynomial.aeval z (D.toSquareBlock block k).charpoly = 0 := by
  rw [blockSpectrum, Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_map,
    Polynomial.IsRoot, Polynomial.eval_map_algebraMap]

/-- A block without indices has no eigenvalues. -/
theorem blockSpectrum_eq_empty [DecidableEq κ] {D : Matrix ι ι ℝ} {block : ι → κ} {k : κ}
    (h : ∀ i, block i ≠ k) : blockSpectrum D block k = ∅ := by
  have _ : IsEmpty {i // block i = k} := ⟨fun i ↦ h i.1 i.2⟩
  ext z
  simp [mem_blockSpectrum_iff, Matrix.charpoly_isEmpty]

/-- The eigenvalues of a block triangular matrix are the eigenvalues of its diagonal blocks. -/
theorem mem_spectrum_iff_of_blockTriangular [LinearOrder κ] {D : Matrix ι ι ℝ} {block : ι → κ}
    (h : D.BlockTriangular block) {z : ℂ} :
    z ∈ spectrum ℂ (D.map (algebraMap ℝ ℂ)) ↔ ∃ k, z ∈ blockSpectrum D block k := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_map, Polynomial.IsRoot,
    Polynomial.eval_map_algebraMap, h.charpoly_eq, map_prod, Finset.prod_eq_zero_iff]
  refine ⟨fun ⟨k, _, hk⟩ ↦ ⟨k, mem_blockSpectrum_iff.mpr hk⟩, fun ⟨k, hk⟩ ↦ ?_⟩
  refine ⟨k, ?_, mem_blockSpectrum_iff.mp hk⟩
  by_contra not
  rw [blockSpectrum_eq_empty fun i hi ↦ not (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩)] at hk
  exact hk

/-- The eigenvalues of a block diagonal matrix are the eigenvalues of its diagonal blocks. -/
theorem mem_spectrum_iff_of_blockDiagonal [inst : DecidableEq κ] {D : Matrix ι ι ℝ}
    {block : ι → κ} (diag : ∀ i j, block i ≠ block j → D i j = 0) {z : ℂ} :
    z ∈ spectrum ℂ (D.map (algebraMap ℝ ℂ)) ↔ ∃ k, z ∈ blockSpectrum D block k := by
  let order : LinearOrder κ := IsWellOrder.linearOrder WellOrderingRel
  obtain rfl : inst = order.toDecidableEq := Subsingleton.elim _ _
  exact mem_spectrum_iff_of_blockTriangular fun i j lt ↦ diag i j lt.ne'

end Spectrum

/-! ### Blocks of direct sums -/

section Blocks

variable {ι ι' κ : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] [DecidableEq κ]

/-- The eigenvalues of the blocks do not change if the indices are numbered in another way. -/
private theorem blockSpectrum_submatrix (D : Matrix ι ι ℝ) (block : ι → κ) (e : ι ≃ ι') (k : κ) :
    blockSpectrum (D.submatrix e.symm e.symm) (block ∘ e.symm) k = blockSpectrum D block k := by
  ext z
  rw [mem_blockSpectrum_iff, mem_blockSpectrum_iff,
    ← Matrix.charpoly_reindex (e.subtypeEquiv fun i ↦ by simp :
      {i // block i = k} ≃ {i // (block ∘ e.symm) i = k})]
  rfl

/-- The eigenvalues of the blocks of a direct sum of matrices. -/
private theorem blockSpectrum_fromBlocks (D : Matrix ι ι ℝ) (D' : Matrix ι' ι' ℝ) (block : ι → κ)
    (block' : ι' → κ) (k : κ) :
    blockSpectrum (Matrix.fromBlocks D 0 0 D') (Sum.elim block block') k =
      blockSpectrum D block k ∪ blockSpectrum D' block' k := by
  let σ : {i // Sum.elim block block' i = k} ≃ {i // block i = k} ⊕ {i // block' i = k} :=
    Equiv.subtypeSum
  have e : Matrix.reindex σ σ
      ((Matrix.fromBlocks D 0 0 D').toSquareBlock (Sum.elim block block') k) =
      Matrix.fromBlocks (D.toSquareBlock block k) 0 0 (D'.toSquareBlock block' k) := by
    ext (i | i) (j | j) <;> rfl
  ext z
  rw [Set.mem_union, mem_blockSpectrum_iff, mem_blockSpectrum_iff, mem_blockSpectrum_iff,
    ← Matrix.charpoly_reindex σ, e, Matrix.charpoly_fromBlocks_zero₂₁, map_mul, mul_eq_zero]

/-- If there is only one block, then its eigenvalues are those of the matrix. -/
private theorem mem_blockSpectrum_const_iff {D : Matrix ι ι ℝ} {k : κ} {z : ℂ} :
    z ∈ blockSpectrum D (fun _ ↦ k) k ↔ Polynomial.aeval z D.charpoly = 0 := by
  rw [mem_blockSpectrum_iff, ← Matrix.charpoly_reindex (Equiv.subtypeUnivEquiv fun _ : ι ↦ rfl)]
  rfl

end Blocks

/-! ### The Fitting decomposition -/

section Fitting

variable {m : ℕ}

/-- A real square matrix `A` with the eigenvalue `r` is similar to a direct sum of a matrix `A₁`
with the only eigenvalue `r` and of a smaller matrix `A₂`. -/
private theorem exists_fitting (A : Matrix (Fin m) (Fin m) ℝ) {r : ℝ} (root : r ∈ spectrum ℝ A) :
    ∃ (k₁ k₂ : ℕ) (e : Fin k₁ ⊕ Fin k₂ ≃ Fin m) (A₁ : Matrix (Fin k₁) (Fin k₁) ℝ)
      (A₂ : Matrix (Fin k₂) (Fin k₂) ℝ) (Q : Matrix (Fin m) (Fin m) ℝ) (N : ℕ),
      k₂ < m ∧ IsUnit Q ∧
        Q * A = (Matrix.fromBlocks A₁ 0 0 A₂).submatrix e.symm e.symm * Q ∧
        (A₁ - algebraMap ℝ _ r) ^ N = 0 := by
  let f : Module.End ℝ (Fin m → ℝ) := Matrix.toLinAlgEquiv' A
  let g : Module.End ℝ (Fin m → ℝ) := f - algebraMap ℝ _ r
  obtain ⟨N, compl, pos⟩ :=
    (g.eventually_isCompl_ker_pow_range_pow.and (eventually_ge_atTop 1)).exists
  let K := LinearMap.ker (g ^ N)
  let W := LinearMap.range (g ^ N)
  let bK := Module.finBasis ℝ K
  let bW := Module.finBasis ℝ W
  let b := (bK.prod bW).map (K.prodEquivOfIsCompl W compl)
  have card : Module.finrank ℝ K + Module.finrank ℝ W = m := by
    rw [Submodule.finrank_add_eq_of_isCompl compl, Module.finrank_fin_fun]
  have positive : 0 < Module.finrank ℝ K := by
    have eigenvalue : f.HasEigenvalue r := by
      rw [Module.End.hasEigenvalue_iff_mem_spectrum]
      exact (AlgEquiv.spectrum_eq (Matrix.toLinAlgEquiv' (R := ℝ) (n := Fin m)) A).symm ▸ root
    obtain ⟨v, hv⟩ := eigenvalue.exists_hasEigenvector
    have zero : g v = 0 := sub_eq_zero.mpr hv.apply_eq_smul
    have mem : v ∈ K := by
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' pos
      change (g ^ (n + 1)) v = 0
      rw [pow_succ, mul_apply_eq_comp, zero, map_zero]
    exact Module.finrank_pos_iff_exists_ne_zero.mpr
      ⟨⟨v, mem⟩, fun h ↦ hv.2 (congrArg Subtype.val h)⟩
  have comm : Commute f (g ^ N) :=
    ((Commute.refl f).sub_right (Algebra.commutes r f).symm).pow_right N
  have stableK : K ∈ f.invtSubmodule := fun x hx ↦ by
    change (g ^ N) (f x) = 0
    rw [← mul_apply_eq_comp, ← comm.eq, mul_apply_eq_comp, LinearMap.mem_ker.mp hx, map_zero]
  have stableW : W ∈ f.invtSubmodule := by
    rintro _ ⟨y, rfl⟩
    exact ⟨f y, (LinearMap.congr_fun comm.eq y).symm⟩
  have blocks : LinearMap.toMatrix b b f = Matrix.fromBlocks
      (LinearMap.toMatrix bK bK (f.restrict stableK)) 0 0
      (LinearMap.toMatrix bW bW (f.restrict stableW)) := by
    rw [← LinearMap.toMatrix_prodMap,
      ← Submodule.conj_symm_prodEquivOfIsCompl_eq_prodMap_restrict compl stableK stableW]
    rfl
  have nilpotent : (LinearMap.toMatrix bK bK (f.restrict stableK) - algebraMap ℝ _ r) ^ N = 0 := by
    have stable (x) (hx : x ∈ K) : g x ∈ K := K.sub_mem (stableK hx) (K.smul_mem r hx)
    have power : ((f.restrict stableK : Module.End ℝ K) - algebraMap ℝ _ r) ^ N = 0 := by
      refine (Module.End.pow_restrict (f' := g) N stable).trans (LinearMap.ext fun x ↦ ?_)
      exact Subtype.ext (LinearMap.mem_ker.mp x.2)
    have h := congrArg (LinearMap.toMatrixAlgEquiv bK) power
    rwa [map_pow, map_sub, AlgEquiv.commutes, map_zero] at h
  let e := finSumFinEquiv.trans (finCongr card)
  let b' := b.reindex e
  let std := Pi.basisFun ℝ (Fin m)
  have reindex :
      LinearMap.toMatrix b' b' f = (LinearMap.toMatrix b b f).submatrix e.symm e.symm := by
    ext i j
    simp [b', LinearMap.toMatrix_apply]
  refine ⟨_, _, e, _, LinearMap.toMatrix bW bW (f.restrict stableW),
    LinearMap.toMatrix std b' LinearMap.id, N, by omega,
    .of_mul_eq_one (LinearMap.toMatrix b' std LinearMap.id) ?_, ?_, nilpotent⟩
  · rw [← LinearMap.toMatrix_comp, LinearMap.comp_id, LinearMap.toMatrix_id]
  · have standard : A = LinearMap.toMatrix std std f := by
      ext i j
      simp [std, f]
    rw [← blocks, ← reindex, ← LinearMap.toMatrix_comp, LinearMap.comp_id]
    conv_lhs => rw [standard]
    rw [← LinearMap.toMatrix_comp, LinearMap.id_comp]

end Fitting

/-! ### The residue at one parameter -/

section Constant

/-- The matrix `D` is block diagonal, the only eigenvalue of the block `some n` is the integer `n`,
and no integer is an eigenvalue of the block `none`. -/
private structure IsResidueForm {ι : Type} [Fintype ι] [DecidableEq ι] (D : Matrix ι ι ℝ)
    (block : ι → Option ℤ) : Prop where
  diag : ∀ i j, block i ≠ block j → D i j = 0
  integral : ∀ n : ℤ, ∀ z ∈ blockSpectrum D block (some n), z = n
  bad : ∀ n : ℤ, (n : ℂ) ∉ blockSpectrum D block none

/-- The blocks that occur belong to the integer eigenvalues. -/
private theorem IsResidueForm.exists_iff {ι : Type} [Fintype ι] [DecidableEq ι]
    {D : Matrix ι ι ℝ} {block : ι → Option ℤ} (form : IsResidueForm D block) (n : ℤ) :
    (∃ i, block i = some n) ↔ (n : ℂ) ∈ spectrum ℂ (D.map (algebraMap ℝ ℂ)) := by
  rw [mem_spectrum_iff_of_blockDiagonal form.diag]
  refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
  · have _ : Nonempty {i // block i = some n} := ⟨⟨i, hi⟩⟩
    obtain ⟨z, hz⟩ := spectrum.nonempty_of_isAlgClosed_of_finiteDimensional ℂ
      ((D.toSquareBlock block (some n)).map (algebraMap ℝ ℂ))
    exact ⟨some n, form.integral n z hz ▸ hz⟩
  · rcases k with _ | l
    · exact (form.bad n hk).elim
    · obtain rfl : n = l := Int.cast_injective (form.integral l n hk)
      by_contra! not
      rw [blockSpectrum_eq_empty not] at hk
      exact hk

/-- If `A - r` is nilpotent, then `r` is the only complex eigenvalue of `A`. -/
private theorem eq_of_aeval_charpoly_eq_zero {k N : ℕ} {A : Matrix (Fin k) (Fin k) ℝ} {r : ℝ}
    (nilpotent : (A - algebraMap ℝ _ r) ^ N = 0) {z : ℂ}
    (hz : Polynomial.aeval z A.charpoly = 0) : z = r := by
  have mem : z ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)) := by
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_map, Polynomial.IsRoot,
      Polynomial.eval_map_algebraMap, hz]
  have shift : (A - algebraMap ℝ _ r).map (algebraMap ℝ ℂ) =
      algebraMap ℂ _ (-r : ℂ) + A.map (algebraMap ℝ ℂ) := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.algebraMap_matrix_apply, h, sub_eq_neg_add]
  have power : ((A - algebraMap ℝ _ r).map (algebraMap ℝ ℂ)) ^ N = 0 := by
    rw [← Matrix.map_pow, nilpotent, Matrix.map_zero _ (map_zero _)]
  rw [← spectrum.add_mem_add_iff (s := (-r : ℂ)), ← shift] at mem
  have zero := spectrum.pow_mem_pow _ N mem
  rw [power, spectrum.mem_iff, sub_zero] at zero
  by_contra ne
  refine zero ((IsUnit.mk0 _ (pow_ne_zero N ?_)).map (algebraMap ℂ _))
  rwa [← sub_eq_add_neg, sub_ne_zero]

/-- Every real square matrix is similar to a block diagonal matrix with one block for each integer
eigenvalue and one block without integer eigenvalues. -/
private theorem exists_residueForm (m : ℕ) : ∀ A : Matrix (Fin m) (Fin m) ℝ,
    ∃ (block : Fin m → Option ℤ) (P D : Matrix (Fin m) (Fin m) ℝ),
      IsUnit P ∧ P * A = D * P ∧ IsResidueForm D block := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro A
  by_cases h : ∃ n : ℤ, (n : ℝ) ∈ spectrum ℝ A
  · obtain ⟨n, root⟩ := h
    obtain ⟨k₁, k₂, e, A₁, A₂, Q, N, lt, unit, eq, nilpotent⟩ := exists_fitting A root
    obtain ⟨block, P, D, hP, hPD, form⟩ := ih k₂ lt A₂
    have spec (k : Option ℤ) : blockSpectrum ((Matrix.fromBlocks A₁ 0 0 D).submatrix e.symm e.symm)
        (Sum.elim (fun _ ↦ some n) block ∘ e.symm) k =
        blockSpectrum A₁ (fun _ ↦ some n) k ∪ blockSpectrum D block k := by
      rw [blockSpectrum_submatrix, blockSpectrum_fromBlocks]
    refine ⟨Sum.elim (fun _ ↦ some n) block ∘ e.symm,
      (Matrix.fromBlocks 1 0 0 P).submatrix e.symm e.symm * Q,
      (Matrix.fromBlocks A₁ 0 0 D).submatrix e.symm e.symm, ?_, ?_, ?_, fun l z hz ↦ ?_,
      fun l hl ↦ ?_⟩
    · obtain ⟨⟨P, P', hPP', -⟩, rfl⟩ := hP
      refine .mul (.of_mul_eq_one ((Matrix.fromBlocks 1 0 0 P').submatrix e.symm e.symm) ?_) unit
      rw [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
      simp [hPP']
    · rw [Matrix.mul_assoc, eq, ← Matrix.mul_assoc, Matrix.submatrix_mul_equiv,
        ← Matrix.mul_assoc, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply,
        Matrix.fromBlocks_multiply]
      simp [hPD]
    · intro i j hij
      obtain ⟨i, rfl⟩ := e.surjective i
      obtain ⟨j, rfl⟩ := e.surjective j
      rcases i with i | i <;> rcases j with j | j
      · simp at hij
      · simp
      · simp
      · simpa using form.diag i j (by simpa using hij)
    · rw [spec] at hz
      rcases hz with hz | hz
      · by_cases hl : l = n
        · subst hl
          rw [mem_blockSpectrum_const_iff] at hz
          simpa using eq_of_aeval_charpoly_eq_zero nilpotent hz
        · rw [blockSpectrum_eq_empty fun _ h ↦ hl (Option.some_injective _ h).symm] at hz
          exact hz.elim
      · exact form.integral l z hz
    · rw [spec, blockSpectrum_eq_empty (D := A₁) fun _ ↦ Option.some_ne_none n,
        Set.empty_union] at hl
      exact form.bad l hl
  · refine ⟨fun _ ↦ none, 1, A, isUnit_one, by simp, fun i j h ↦ (h rfl).elim, fun n z hz ↦ ?_,
      fun n hn ↦ h ⟨n, ?_⟩⟩
    · rw [blockSpectrum_eq_empty fun _ h ↦ Option.some_ne_none n h.symm] at hz
      exact hz.elim
    · rw [mem_blockSpectrum_const_iff] at hn
      rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot]
      have value := Polynomial.aeval_algebraMap_apply ℂ (n : ℝ) A.charpoly
      rw [map_intCast, hn] at value
      exact ((map_eq_zero (algebraMap ℝ ℂ)).mp value.symm)

end Constant

/-! ### Families of residues -/

section Families

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {s₀ : E}

/-- Let `r` be a linear endomorphism of a finite-dimensional algebra such that the linear map
`Z ↦ H D₀ - D₀ H - r(Z)` with `H = Z - r(Z)` is injective. If `A(s)` is a smooth family near `s₀`
with `A(s₀) = D₀`, then there is a smooth family `Z(s)` near `s₀` with `Z(s₀) = 0` and
`(1 + H) A = (D₀ + r(Z)) (1 + H)`. This is the implicit function theorem. -/
private theorem exists_implicit {𝔄 : Type} [NormedRing 𝔄] [NormedAlgebra ℝ 𝔄]
    [FiniteDimensional ℝ 𝔄] {D₀ : 𝔄} {r : 𝔄 →ₗ[ℝ] 𝔄}
    (inj : Function.Injective fun Z ↦ (Z - r Z) * D₀ - D₀ * (Z - r Z) - r Z) {A : E → 𝔄}
    (hA : SmoothNear A s₀) (value : A s₀ = D₀) :
    ∃ Z : E → 𝔄, SmoothNear Z s₀ ∧ Z s₀ = 0 ∧
      ∀ᶠ s in 𝓝 s₀, (1 + (Z s - r (Z s))) * A s = (D₀ + r (Z s)) * (1 + (Z s - r (Z s))) := by
  have _ : CompleteSpace 𝔄 := FiniteDimensional.completeSpace ℝ 𝔄
  let q : 𝔄 →L[ℝ] 𝔄 := r.toContinuousLinearMap
  let h : 𝔄 →L[ℝ] 𝔄 := ContinuousLinearMap.id ℝ 𝔄 - q
  let T : 𝔄 →L[ℝ] 𝔄 := (ContinuousLinearMap.mul ℝ 𝔄).flip D₀ ∘L h -
    ContinuousLinearMap.mul ℝ 𝔄 D₀ ∘L h - q
  have hT : Function.Injective T := inj
  let Ψ : 𝔄 × 𝔄 → 𝔄 := fun x ↦ (1 + h x.2) * x.1 - (D₀ + q x.2) * (1 + h x.2)
  have smooth : ContDiff ℝ ω Ψ :=
    ((contDiff_const.add (h.contDiff.comp contDiff_snd)).mul contDiff_fst).sub
      ((contDiff_const.add (q.contDiff.comp contDiff_snd)).mul
        (contDiff_const.add (h.contDiff.comp contDiff_snd)))
  have derivative : HasFDerivAt (fun Z ↦ Ψ (D₀, Z)) T 0 := by
    have e : (fun Z ↦ Ψ (D₀, Z)) = fun Z ↦ T Z - q Z * h Z := by
      funext Z
      change (1 + h Z) * D₀ - (D₀ + q Z) * (1 + h Z) = h Z * D₀ - D₀ * h Z - q Z - q Z * h Z
      noncomm_ring
    have quadratic := (T.hasFDerivAt (x := 0)).sub
      ((q.hasFDerivAt (x := 0)).mul' (h.hasFDerivAt (x := 0)))
    rw [map_zero, map_zero, zero_smul, MulOpposite.op_zero, zero_smul, add_zero, sub_zero]
      at quadratic
    rw [e]
    exact quadratic
  have partialDerivative : fderiv ℝ Ψ (D₀, 0) ∘L ContinuousLinearMap.inr ℝ 𝔄 𝔄 = T :=
    (((smooth.differentiable (by simp)) (D₀, 0)).hasFDerivAt.comp (0 : 𝔄)
      (hasFDerivAt_prodMk_right D₀ (0 : 𝔄))).unique derivative
  have invertible : (fderiv ℝ Ψ (D₀, 0) ∘L ContinuousLinearMap.inr ℝ 𝔄 𝔄).IsInvertible := by
    rw [partialDerivative]
    exact ⟨(LinearEquiv.ofInjectiveEndo T.toLinearMap hT).toContinuousLinearEquiv, rfl⟩
  have cdf : ContDiffAt ℝ ω Ψ (D₀, 0) := smooth.contDiffAt
  let φ := cdf.implicitFunction (by simp) invertible
  have sφ : SmoothNear φ (A s₀) := by
    rw [value]
    exact ((cdf.contDiffAt_implicitFunction (by simp) invertible).eventually (by simp)).mono
      fun _ h ↦ h.of_le le_top
  refine ⟨fun s ↦ φ (A s), sφ.comp hA, ?_, ?_⟩
  · simp only [value]
    exact cdf.implicitFunction_apply_self (by simp) invertible
  · have tends : Tendsto A (𝓝 s₀) (𝓝 D₀) := value ▸ hA.contDiffAt.continuousAt.tendsto
    filter_upwards [tends.eventually
      (cdf.eventually_apply_implicitFunction (by simp) invertible)] with s hs
    have zero : Ψ (D₀, 0) = 0 := by simp [Ψ]
    exact sub_eq_zero.mp (hs.trans zero)

/-- If an open set contains the eigenvalues of a block of `D(s₀)`, then it contains the eigenvalues
of the same block of `D(s)` for the parameters `s` near `s₀`. -/
private theorem eventually_blockSpectrum_subset {m : ℕ} {κ : Type} [DecidableEq κ]
    {D : E → Matrix (Fin m) (Fin m) ℝ} (hD : SmoothMatrix D s₀) (block : Fin m → κ) (k : κ)
    {U : Set ℂ} (op : IsOpen U) (sub : blockSpectrum (D s₀) block k ⊆ U) :
    ∀ᶠ s in 𝓝 s₀, blockSpectrum (D s) block k ⊆ U := by
  let n := {i // block i = k}
  let _ : NormedRing (Matrix n n ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Matrix n n ℂ) := Matrix.linftyOpNormedAlgebra
  have _ : CompleteSpace (Matrix n n ℂ) := FiniteDimensional.completeSpace ℂ _
  let matrix : (n → n → ℂ) →L[ℂ] Matrix n n ℂ :=
    (Matrix.ofLinearEquiv ℂ).toLinearMap.toContinuousLinearMap
  have continuous : ContinuousAt
      (fun s ↦ matrix fun i j ↦ algebraMap ℝ ℂ (D s i.1 j.1)) s₀ :=
    matrix.continuous.continuousAt.comp (continuousAt_pi.mpr fun i ↦ continuousAt_pi.mpr fun j ↦
      Complex.continuous_ofReal.continuousAt.comp (hD i.1 j.1).continuousAt)
  exact continuous.eventually
    (UpperHemicontinuous.forall_isOpen (upperHemicontinuous_spectrum ℂ (Matrix n n ℂ)) _ U op sub)

/-- There is a number `δ` with `0 < δ < 1 / 4` such that the distance of the eigenvalues of the
block `none` from the set of the integers is greater than `3 δ`. -/
private theorem exists_separation {ι : Type} [Fintype ι] [DecidableEq ι] {D : Matrix ι ι ℝ}
    {block : ι → Option ℤ} (form : IsResidueForm D block) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 4 ∧
      ∀ z ∈ blockSpectrum D block none, 3 * δ < Metric.infDist z (Set.range ((↑) : ℤ → ℂ)) := by
  have nonempty : (Set.range ((↑) : ℤ → ℂ)).Nonempty := Set.range_nonempty _
  have finite : (blockSpectrum D block none).Finite := Matrix.finite_spectrum _
  obtain ⟨a, pos, ha⟩ := finite.isCompact.exists_forall_le'
    (Metric.continuous_infDist_pt (Set.range ((↑) : ℤ → ℂ))).continuousOn (a := 0) fun z hz ↦ by
      refine (Complex.isClosed_range_intCast.notMem_iff_infDist_pos nonempty).mp ?_
      rintro ⟨n, rfl⟩
      exact form.bad n hz
  refine ⟨min (1 / 5) (a / 4), by positivity, by linarith [min_le_left (1 / 5) (a / 4)],
    fun z hz ↦ ?_⟩
  linarith [ha z hz, min_le_right (1 / 5) (a / 4)]

/-- The splitting of the residue. Let `C₀(s)` be a family of real square matrices that is smooth
near `s₀`. Then there are a number `δ` with `0 < δ < 1 / 4`, a smooth family of invertible matrices
`P(s)` and a smooth family `D(s)` of block diagonal matrices with `P C₀ = D P` for the parameters
`s` near `s₀`. The blocks are numbered by `Option ℤ`: for `n : ℤ` all eigenvalues of the block
`some n` of `D(s)` lie in the disc of radius `δ` around `n`, and the distance of the eigenvalues of
the block `none` from every integer is greater than `3 δ`. The blocks `some n` that occur are those
for the integer eigenvalues `n` of `C₀(s₀)`. This is the first step in the proof of Lemma 3.3 of the
paper. -/
theorem exists_residue_blocks {m : ℕ} {C₀ : E → Matrix (Fin m) (Fin m) ℝ}
    (hC : SmoothMatrix C₀ s₀) :
    ∃ (block : Fin m → Option ℤ) (P D : E → Matrix (Fin m) (Fin m) ℝ) (δ : ℝ),
      0 < δ ∧ δ < 1 / 4 ∧
        (∀ n : ℤ, (∃ i, block i = some n) ↔
          (n : ℂ) ∈ spectrum ℂ ((C₀ s₀).map (algebraMap ℝ ℂ))) ∧
        SmoothMatrix P s₀ ∧ SmoothMatrix D s₀ ∧
        ∀ᶠ s in 𝓝 s₀, IsUnit (P s) ∧ P s * C₀ s = D s * P s ∧
          (∀ i j, block i ≠ block j → D s i j = 0) ∧
          (∀ n : ℤ, ∀ z ∈ blockSpectrum (D s) block (some n), ‖z - n‖ < δ) ∧
          ∀ n : ℤ, ∀ z ∈ blockSpectrum (D s) block none, 3 * δ < ‖z - n‖ := by
  obtain ⟨block, P₀, D₀, ⟨u, rfl⟩, eq, form⟩ := exists_residueForm m (C₀ s₀)
  obtain ⟨δ, pos, lt, far⟩ := exists_separation form
  have injective : Function.Injective (homological D₀ 0 block (· = ·)) := by
    refine homological_injective form.diag fun p q ne z hz hz' ↦ ?_
    rw [Complex.ofReal_zero, add_zero] at hz'
    rcases p with _ | p <;> rcases q with _ | q
    · exact ne rfl
    · rw [form.integral q z hz] at hz'
      exact form.bad q hz'
    · rw [form.integral p z hz'] at hz
      exact form.bad p hz
    · refine ne (congrArg some ?_)
      exact_mod_cast (form.integral p z hz').symm.trans (form.integral q z hz)
  let _ : NormedRing (Matrix (Fin m) (Fin m) ℝ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℝ (Matrix (Fin m) (Fin m) ℝ) := Matrix.linftyOpNormedAlgebra
  let matrix : (Fin m → Fin m → ℝ) →L[ℝ] Matrix (Fin m) (Fin m) ℝ :=
    (Matrix.ofLinearEquiv ℝ).toLinearMap.toContinuousLinearMap
  have entries : SmoothMatrix (fun s ↦ (u : Matrix (Fin m) (Fin m) ℝ) * C₀ s *
      ((u⁻¹ : (Matrix (Fin m) (Fin m) ℝ)ˣ) : Matrix (Fin m) (Fin m) ℝ)) s₀ :=
    ((SmoothMatrix.const _).mul hC).mul (.const _)
  have smooth : SmoothNear (fun s ↦ (u : Matrix (Fin m) (Fin m) ℝ) * C₀ s *
      ((u⁻¹ : (Matrix (Fin m) (Fin m) ℝ)ˣ) : Matrix (Fin m) (Fin m) ℝ)) s₀ := by
    have pi : SmoothNear (fun s i j ↦ ((u : Matrix (Fin m) (Fin m) ℝ) * C₀ s *
        ((u⁻¹ : (Matrix (Fin m) (Fin m) ℝ)ˣ) : Matrix (Fin m) (Fin m) ℝ)) i j) s₀ := by
      filter_upwards [eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦ entries i j] with s hs
      exact contDiffAt_pi.mpr fun i ↦ contDiffAt_pi.mpr fun j ↦ hs i j
    exact SmoothNear.comp (.of_contDiff matrix.contDiff) pi
  obtain ⟨Z, sZ, zero, solution⟩ := exists_implicit (D₀ := D₀)
    (r := keepBlocks block (· = ·)) (by
      refine fun Y Z h ↦ injective ?_
      rw [homological_apply, homological_apply, zero_smul, zero_smul, zero_sub, zero_sub,
        neg_add_eq_sub, neg_add_eq_sub]
      exact h) smooth (by rw [eq, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one])
  have sZ' : SmoothMatrix Z s₀ := fun i j ↦ SmoothNear.comp
    (.of_contDiff (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap.contDiff) sZ
  have sK : SmoothMatrix (fun s ↦ keepBlocks block (· = ·) (Z s)) s₀ := fun i j ↦ by
    by_cases h : block i = block j
    · simpa only [keepBlocks_of_pos _ h] using sZ' i j
    · simpa only [keepBlocks_of_neg _ h] using SmoothNear.const 0
  have sP : SmoothMatrix (fun s ↦ (1 + (Z s - keepBlocks block (· = ·) (Z s))) *
      (u : Matrix (Fin m) (Fin m) ℝ)) s₀ :=
    ((SmoothMatrix.const 1).add (sZ'.sub sK)).mul (.const _)
  have sD : SmoothMatrix (fun s ↦ D₀ + keepBlocks block (· = ·) (Z s)) s₀ :=
    (SmoothMatrix.const D₀).add sK
  let U : Option ℤ → Set ℂ := fun k ↦ k.elim
    {z | 3 * δ < Metric.infDist z (Set.range ((↑) : ℤ → ℂ))} fun n ↦ Metric.ball (n : ℂ) δ
  have opU (k : Option ℤ) : IsOpen (U k) := by
    rcases k with _ | n
    · exact isOpen_lt continuous_const (Metric.continuous_infDist_pt _)
    · exact Metric.isOpen_ball
  have value : D₀ + keepBlocks block (· = ·) (Z s₀) = D₀ := by rw [zero, map_zero, add_zero]
  have initial (k : Option ℤ) :
      blockSpectrum (D₀ + keepBlocks block (· = ·) (Z s₀)) block k ⊆ U k := by
    rw [value]
    rcases k with _ | n
    · exact far
    · intro z hz
      rw [form.integral n z hz]
      exact Metric.mem_ball_self pos
  have spectra : ∀ᶠ s in 𝓝 s₀, ∀ k,
      blockSpectrum (D₀ + keepBlocks block (· = ·) (Z s)) block k ⊆ U k := by
    filter_upwards [eventually_all.mpr fun i ↦ eventually_blockSpectrum_subset sD block (block i)
      (opU _) (initial _)] with s hs k
    by_cases h : ∃ i, block i = k
    · obtain ⟨i, rfl⟩ := h
      exact hs i
    · rw [blockSpectrum_eq_empty fun i hi ↦ h ⟨i, hi⟩]
      exact Set.empty_subset _
  have unit : ∀ᶠ s in 𝓝 s₀, ((1 + (Z s - keepBlocks block (· = ·) (Z s))) *
      (u : Matrix (Fin m) (Fin m) ℝ)).det ≠ 0 := by
    refine sP.det.continuousAt.eventually_ne ?_
    rw [zero, map_zero, sub_zero, add_zero, Matrix.one_mul]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp u.isUnit).ne_zero
  have similar : D₀.charpoly = (C₀ s₀).charpoly :=
    Matrix.charpoly_eq_of_mul_eq_mul ((Matrix.isUnit_iff_isUnit_det _).mp u.isUnit).ne_zero eq.symm
  refine ⟨block, _, _, δ, pos, lt, fun n ↦ ?_, sP, sD, ?_⟩
  · rw [form.exists_iff n, Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_map, similar,
      ← Matrix.charpoly_map, ← Matrix.mem_spectrum_iff_isRoot_charpoly]
  filter_upwards [solution, unit, spectra] with s hs hu hk
  refine ⟨(Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hu), ?_, fun i j h ↦ ?_,
    fun n z hz ↦ ?_, fun n z hz ↦ ?_⟩
  · rw [← Matrix.mul_assoc, ← hs]
    simp only [Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
  · rw [Matrix.add_apply, form.diag i j h, keepBlocks_of_neg _ h, add_zero]
  · exact mem_ball_iff_norm.mp (hk _ hz)
  · refine lt_of_lt_of_le (hk _ hz) ?_
    rw [← dist_eq_norm]
    exact Metric.infDist_le_dist_of_mem ⟨n, rfl⟩

end Families

end Resolution
