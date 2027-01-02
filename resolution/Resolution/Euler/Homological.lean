module

public import Resolution.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Homological operators of the Euler equation

The residue of an Euler equation with the coefficient matrix `C(s, y)` is the matrix `D = C(s, 0)`.
Let it be block diagonal for a function `block` on the indices. In degree `d` the equation
`E(G) + G C = M G` for a gauge transformation `G`, where `E` is the Euler field in the variables
`y`, leads to the operators `L_d H = d H - D H + H D` on the blocks of a matrix `H`. On a block
`(p, q)` this operator is invertible if there is no eigenvalue `z` of the block `q` of `D` such that
`z + d` is an eigenvalue of the block `p`. The blocks for which this condition is not required are
retained: there one takes `H = 0`, and the right side goes into the new coefficient matrix `M`.

* `eq_zero_of_mul_eq_mul_of_disjoint` says that the Sylvester equation `A H = H B` has only the
  solution `H = 0` if `A` and `B` have no common complex eigenvalue.
* `homological D a block K` is the operator `a H - D H + H D - M` for a matrix `Z = H + M`, where
  `M` is the part of `Z` in the retained blocks. These are the blocks `(p, q)` with `K p q`.
* `homological_injective` says that this operator is injective if the eigenvalues of the blocks
  satisfy the condition above for all blocks that are not retained.
* `homological_surjective` is the version for matrices with smooth coefficients: if the operator is
  injective at every parameter, then the equation has a smooth solution for every smooth right side.

The complex eigenvalues of the blocks of a real matrix are given by `blockSpectrum`.
-/

@[expose] public section

noncomputable section

open TopologicalSpace

namespace Resolution

/-! ### Sylvester equations -/

section Sylvester

variable {p q : Type} [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q]

/-- If `A H = H B`, then `P(A) H = H P(B)` for every polynomial `P`. -/
private theorem aeval_mul_eq_mul_aeval {A : Matrix p p ℝ} {B : Matrix q q ℝ} {H : Matrix p q ℝ}
    (h : A * H = H * B) (P : Polynomial ℝ) :
    Polynomial.aeval A P * H = H * Polynomial.aeval B P := by
  have pow (n : ℕ) : A ^ n * H = H * B ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Matrix.mul_assoc, h, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, ← pow_succ]
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => rw [map_add, map_add, Matrix.add_mul, Matrix.mul_add, hP, hQ]
  | monomial n a =>
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, ← Algebra.smul_def,
      ← Algebra.smul_def, Matrix.smul_mul, Matrix.mul_smul, pow]

/-- The Sylvester equation `A H = H B` for real matrices has only the solution `H = 0` if `A` and
`B` have no common complex eigenvalue. -/
theorem eq_zero_of_mul_eq_mul_of_disjoint {A : Matrix p p ℝ} {B : Matrix q q ℝ}
    {H : Matrix p q ℝ} (h : A * H = H * B)
    (disjoint : ∀ z ∈ spectrum ℂ (B.map (algebraMap ℝ ℂ)),
      z ∉ spectrum ℂ (A.map (algebraMap ℝ ℂ))) : H = 0 := by
  have cop : IsCoprime A.charpoly B.charpoly := by
    rw [Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℝ ℂ]
    intro z
    by_contra! both
    refine disjoint z ?_ ?_
    · rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_map, Polynomial.IsRoot,
        Polynomial.eval_map_algebraMap]
      exact both.2
    · rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_map, Polynomial.IsRoot,
        Polynomial.eval_map_algebraMap]
      exact both.1
  obtain ⟨u, v, e⟩ := cop
  calc H = Polynomial.aeval A (u * A.charpoly + v * B.charpoly) * H := by
        rw [e, map_one, Matrix.one_mul]
    _ = Polynomial.aeval A (v * B.charpoly) * H := by
        rw [map_add, map_mul, Matrix.aeval_self_charpoly, mul_zero, zero_add]
    _ = H * Polynomial.aeval B (v * B.charpoly) := aeval_mul_eq_mul_aeval h _
    _ = 0 := by rw [map_mul, Matrix.aeval_self_charpoly, mul_zero, Matrix.mul_zero]

end Sylvester

/-! ### Homological operators -/

section Homological

variable {ι κ R : Type} [CommRing R]

open scoped Classical in
/-- The part of a matrix in the blocks `(p, q)` with `K p q`. The entries in the other blocks are
replaced by zero. The function `block` divides the indices into blocks. -/
def keepBlocks (block : ι → κ) (K : κ → κ → Prop) : Matrix ι ι R →ₗ[R] Matrix ι ι R where
  toFun Z := Matrix.of fun i j ↦ if K (block i) (block j) then Z i j else 0
  map_add' Y Z := by
    ext i j
    by_cases h : K (block i) (block j) <;> simp [h]
  map_smul' r Z := by
    ext i j
    by_cases h : K (block i) (block j) <;> simp [h]

theorem keepBlocks_of_pos {block : ι → κ} {K : κ → κ → Prop} (Z : Matrix ι ι R) {i j : ι}
    (h : K (block i) (block j)) : keepBlocks block K Z i j = Z i j := ite_eq_left h

theorem keepBlocks_of_neg {block : ι → κ} {K : κ → κ → Prop} (Z : Matrix ι ι R) {i j : ι}
    (h : ¬K (block i) (block j)) : keepBlocks block K Z i j = 0 := ite_eq_right h

variable [Fintype ι]

/-- The homological operator of degree `a` for the residue `D`. A matrix `Z` consists of its part
`M` in the retained blocks `(p, q)`, for which `K p q` holds, and of its part `H` in the other
blocks. The value at `Z` is `a H - D H + H D - M`. -/
def homological (D : Matrix ι ι R) (a : R) (block : ι → κ) (K : κ → κ → Prop) :
    Matrix ι ι R →ₗ[R] Matrix ι ι R :=
  (a • LinearMap.id - LinearMap.mulLeft R D + LinearMap.mulRight R D) ∘ₗ
    (LinearMap.id - keepBlocks block K) - keepBlocks block K

theorem homological_apply (D : Matrix ι ι R) (a : R) (block : ι → κ) (K : κ → κ → Prop)
    (Z : Matrix ι ι R) : homological D a block K Z =
      a • (Z - keepBlocks block K Z) - D * (Z - keepBlocks block K Z) +
        (Z - keepBlocks block K Z) * D - keepBlocks block K Z := rfl

/-- A block of the product of a block diagonal matrix and a matrix `H`. -/
private theorem toBlock_mul_left {D : Matrix ι ι R} {block : ι → κ} [DecidableEq κ]
    (diag : ∀ i j, block i ≠ block j → D i j = 0) (H : Matrix ι ι R) (p q : κ) :
    (D * H).toBlock (block · = p) (block · = q) =
      D.toSquareBlock block p * H.toBlock (block · = p) (block · = q) := by
  ext i j
  refine (Fintype.sum_of_injective (fun l : {l // block l = p} ↦ l.1) Subtype.val_injective _ _
    (fun l hl ↦ ?_) fun l ↦ rfl).symm
  exact mul_eq_zero_of_left (diag i.1 l fun h ↦ hl ⟨⟨l, h.symm.trans i.2⟩, rfl⟩) _

/-- A block of the product of a matrix `H` and a block diagonal matrix. -/
private theorem toBlock_mul_right {D : Matrix ι ι R} {block : ι → κ} [DecidableEq κ]
    (diag : ∀ i j, block i ≠ block j → D i j = 0) (H : Matrix ι ι R) (p q : κ) :
    (H * D).toBlock (block · = p) (block · = q) =
      H.toBlock (block · = p) (block · = q) * D.toSquareBlock block q := by
  ext i j
  refine (Fintype.sum_of_injective (fun l : {l // block l = q} ↦ l.1) Subtype.val_injective _ _
    (fun l hl ↦ ?_) fun l ↦ rfl).symm
  exact mul_eq_zero_of_right _ (diag l j.1 fun h ↦ hl ⟨⟨l, h.trans j.2⟩, rfl⟩)

/-- The complex eigenvalues of the diagonal block with the number `k` of a real square matrix. The
function `block` divides the indices into blocks. -/
def blockSpectrum [DecidableEq ι] [DecidableEq κ] (D : Matrix ι ι ℝ) (block : ι → κ) (k : κ) :
    Set ℂ :=
  spectrum ℂ ((D.toSquareBlock block k).map (algebraMap ℝ ℂ))

/-- Let `D` be block diagonal, and let `a` be a real number such that `z + a` is not an eigenvalue
of the block `p` of `D` if `z` is an eigenvalue of the block `q` and the block `(p, q)` is not
retained. Then the homological operator is injective. -/
theorem homological_injective [DecidableEq ι] [DecidableEq κ] {D : Matrix ι ι ℝ} {block : ι → κ}
    (diag : ∀ i j, block i ≠ block j → D i j = 0) {K : κ → κ → Prop} {a : ℝ}
    (disjoint : ∀ p q, ¬K p q → ∀ z ∈ blockSpectrum D block q, z + a ∉ blockSpectrum D block p) :
    Function.Injective (homological D a block K) := by
  refine (injective_iff_map_eq_zero _).mpr fun Z hZ ↦ ?_
  rw [homological_apply] at hZ
  set H := Z - keepBlocks block K Z with hH
  have keep {i j : ι} (h : K (block i) (block j)) : H i j = 0 := by
    rw [hH, Matrix.sub_apply, keepBlocks_of_pos Z h, sub_self]
  have retained {i j : ι} (h : K (block i) (block j)) : Z i j = 0 := by
    have left : (D * H) i j = 0 := Finset.sum_eq_zero fun l _ ↦ by
      by_cases e : block i = block l
      · exact mul_eq_zero_of_right _ (keep (e ▸ h))
      · exact mul_eq_zero_of_left (diag i l e) _
    have right : (H * D) i j = 0 := Finset.sum_eq_zero fun l _ ↦ by
      by_cases e : block l = block j
      · exact mul_eq_zero_of_left (keep (e ▸ h)) _
      · exact mul_eq_zero_of_right _ (diag l j e)
    have entry := congrFun (congrFun hZ i) j
    rw [Matrix.sub_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, keep h, left,
      right, keepBlocks_of_pos Z h] at entry
    simpa using entry
  have zero : keepBlocks block K Z = 0 := by
    ext i j
    by_cases h : K (block i) (block j)
    · rw [keepBlocks_of_pos Z h, retained h, Matrix.zero_apply]
    · rw [keepBlocks_of_neg Z h, Matrix.zero_apply]
  have eq : D * H = H * D + a • H := by
    rw [zero, sub_zero] at hZ
    rw [← sub_eq_zero, ← neg_eq_zero, ← hZ]
    abel
  ext i j
  by_cases h : K (block i) (block j)
  · rw [retained h, Matrix.zero_apply]
  have sylvester : D.toSquareBlock block (block i) *
      H.toBlock (block · = block i) (block · = block j) =
      H.toBlock (block · = block i) (block · = block j) *
        (D.toSquareBlock block (block j) + algebraMap ℝ _ a) := by
    rw [← toBlock_mul_left diag, eq, Matrix.mul_add, ← toBlock_mul_right diag,
      Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.mul_one]
    rfl
  have vanish := eq_zero_of_mul_eq_mul_of_disjoint sylvester fun z hz ↦ ?_
  · have entry := congrFun (congrFun vanish ⟨i, rfl⟩) ⟨j, rfl⟩
    rw [Matrix.toBlock_apply, hH, zero, sub_zero] at entry
    exact entry
  · have shift := disjoint _ _ h (z - a) ?_
    · rwa [sub_add_cancel] at shift
    · have e : (D.toSquareBlock block (block j) + algebraMap ℝ _ a).map (algebraMap ℝ ℂ) =
          algebraMap ℂ _ (a : ℂ) + (D.toSquareBlock block (block j)).map (algebraMap ℝ ℂ) := by
        rw [Matrix.map_add _ (RingHom.map_add _), add_comm]
        congr 1
        ext k l
        by_cases h : k = l <;> simp [Matrix.algebraMap_matrix_apply, h]
      rw [e, ← sub_add_cancel z (a : ℂ), spectrum.add_mem_add_iff] at hz
      exact hz

omit [Fintype ι] in
/-- The part of a matrix in the retained blocks is compatible with homomorphisms of rings. -/
private theorem keepBlocks_map {S : Type} [CommRing S] (f : R →+* S) (block : ι → κ)
    (K : κ → κ → Prop) (Z : Matrix ι ι R) :
    (keepBlocks block K Z).map f = keepBlocks block K (Z.map f) := by
  ext i j
  by_cases h : K (block i) (block j)
  · rw [Matrix.map_apply, keepBlocks_of_pos Z h, keepBlocks_of_pos _ h, Matrix.map_apply]
  · rw [Matrix.map_apply, keepBlocks_of_neg Z h, keepBlocks_of_neg _ h, map_zero]

/-- The homological operator is compatible with homomorphisms of rings. -/
private theorem homological_map {S : Type} [CommRing S] (f : R →+* S) (D : Matrix ι ι R) (a : R)
    (block : ι → κ) (K : κ → κ → Prop) (Z : Matrix ι ι R) :
    (homological D a block K Z).map f = homological (D.map f) (f a) block K (Z.map f) := by
  have sub (A B : Matrix ι ι R) : (A - B).map f = A.map f - B.map f :=
    Matrix.map_sub f (map_sub f) A B
  rw [homological_apply, homological_apply, ← keepBlocks_map, sub, Matrix.map_add f (map_add f),
    sub, Matrix.map_mul, Matrix.map_mul, Matrix.map_smul' f _ _ (map_mul f), sub]

/-- If the homological operator is injective at every parameter, then it is surjective for matrices
whose entries are smooth functions of the parameter: the inverse operators depend smoothly on the
parameter. -/
theorem homological_surjective {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {V : Opens E}
    {D : Matrix ι ι (smoothOn V)} {a : ℝ} {block : ι → κ} {K : κ → κ → Prop}
    (inj : ∀ s : V, Function.Injective (homological (D.map (evalAt s)) a block K)) :
    Function.Surjective (homological D (algebraMap ℝ (smoothOn V) a) block K) := by
  classical
  have det (s : V) : evalAt s (LinearMap.det (homological D (algebraMap ℝ _ a) block K)) =
      LinearMap.det (homological (D.map (evalAt s)) a block K) := by
    rw [← LinearMap.det_toMatrix (Matrix.stdBasis _ ι ι),
      ← LinearMap.det_toMatrix (Matrix.stdBasis ℝ ι ι), AlgHom.map_det]
    congr 1
    ext ⟨i, j⟩ ⟨k, l⟩
    have h := congrFun (congrFun (homological_map (evalAt s : smoothOn V →+* ℝ) D
      (algebraMap ℝ _ a) block K (Matrix.single k l 1)) i) j
    have single : (Matrix.single k l (1 : smoothOn V)).map (evalAt s : smoothOn V →+* ℝ) =
        Matrix.single k l 1 := by
      rw [Matrix.map_single, map_one]
    rw [single] at h
    simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, LinearMap.toMatrix_apply,
      Matrix.stdBasis_eq_single]
    exact h
  have unit : IsUnit (LinearMap.det (homological D (algebraMap ℝ _ a) block K)) :=
    isUnit_smoothOn fun s ↦ by
      rw [← evalAt_apply, det]
      exact (LinearEquiv.isUnit_det' (LinearEquiv.ofInjectiveEndo _ (inj s))).ne_zero
  exact ((Module.End.isUnit_iff _).mp ((LinearMap.isUnit_iff_isUnit_det _).mpr unit)).surjective

end Homological

end Resolution
