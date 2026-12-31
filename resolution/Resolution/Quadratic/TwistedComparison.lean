module

public import Resolution.Algebra.Splice
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Comparison with a resolution of length one

Let `F` be a submodule of a module `N` over a commutative ring `R`, and let `0 → Rˡ → Rᵐ → F → 0` be
a resolution whose first map `f` becomes zero under a ring homomorphism `ε : R → K`. For every other
free resolution of `F`, the homology of its base change to `K` is isomorphic to `Kᵐ` in degree zero,
to `Kˡ` in degree one, and zero in the higher degrees. The isomorphisms come from a chain map
`(W, Y)` that lifts the identity of `F`.
-/

@[expose] public section

noncomputable section

open scoped Matrix

namespace Resolution

/-- The matrices `Φ` and `Ψ` identify the homology of the complex of the matrices `d i`: in degree
zero `Φ` is surjective, and its kernel is the image of `d 0`; in degree one the restriction of `Ψ`
to the kernel of `d 0` is surjective, and its kernel is the image of `d 1`; in the higher degrees
the complex is exact. -/
structure IsHomologyIso {K m l : Type} [CommRing K] {rank : ℕ → ℕ}
    (d : ∀ i, Matrix (Fin (rank i)) (Fin (rank (i + 1))) K) (Φ : Matrix m (Fin (rank 0)) K)
    (Ψ : Matrix l (Fin (rank (0 + 1))) K) : Prop where
  surjective : Function.Surjective Φ.mulVec
  exact : Function.Exact (d 0).mulVec Φ.mulVec
  onto : ∀ w, ∃ v, d 0 *ᵥ v = 0 ∧ Ψ *ᵥ v = w
  ker : ∀ v, (d 0 *ᵥ v = 0 ∧ Ψ *ᵥ v = 0) ↔ v ∈ Set.range (d (0 + 1)).mulVec
  higher : ∀ i, Function.Exact (d (i + 1 + 1)).mulVec (d (i + 1)).mulVec

/-- If the columns of `B` generate the kernel of `φ` and `φ` vanishes on the image of `M`, then `M`
is the product of `B` and another matrix. -/
private theorem twistedComparison_factor {R N a b e : Type} [CommRing R] [Zero N] [Fintype a]
    [DecidableEq a] [Fintype e] {B : Matrix b e R} {φ : (b → R) → N}
    (ex : Function.Exact B.mulVec φ) {M : Matrix b a R} (h : ∀ u, φ (M *ᵥ u) = 0) :
    ∃ S : Matrix e a R, M = B * S := by
  choose S hS using fun j ↦ (ex (M *ᵥ Pi.single j 1)).mp (h _)
  refine ⟨(Matrix.of S)ᵀ, Matrix.ext_of_mulVec_single fun j ↦ ?_⟩
  rw [← hS j, ← Matrix.mulVec_mulVec, Matrix.mulVec_single_one]
  rfl

/-- If the elements `P j` belong to the span of the elements `X i`, then a matrix expresses all
linear combinations of the `P j` as linear combinations of the `X i`. -/
private theorem twistedComparison_express {R N m k : Type} [CommRing R] [AddCommGroup N]
    [Module R N] [Fintype m] [Fintype k] {X : m → N} {P : k → N}
    (h : Submodule.span R (Set.range P) ≤ Submodule.span R (Set.range X)) :
    ∃ W : Matrix m k R, (∀ j, P j = ∑ i, W i j • X i) ∧
      ∀ u, Fintype.linearCombination R X (W *ᵥ u) = Fintype.linearCombination R P u := by
  choose W hW using fun j ↦
    (Submodule.mem_span_range_iff_exists_fun R).mp (h (Submodule.subset_span ⟨j, rfl⟩))
  refine ⟨fun i j ↦ W j i, fun j ↦ (hW j).symm, fun u ↦ ?_⟩
  simp only [Fintype.linearCombination_apply, Matrix.mulVec, dotProduct, ← hW, Finset.sum_smul,
    Finset.smul_sum, smul_smul, mul_comm]
  exact Finset.sum_comm

/-- A pair of matrices becomes exact under a ring homomorphism if its product becomes zero and there
is a contracting homotopy. -/
private theorem twistedComparison_exact {R K a b e : Type} [CommRing R] [CommRing K] [Fintype a]
    [Fintype b] [DecidableEq b] [Fintype e] (ε : R →+* K) {A : Matrix a b R} {B : Matrix b e R}
    {S : Matrix b a R} {S' : Matrix e b R} (zero : (A * B).map ε = 0) (h : 1 - S * A = B * S') :
    Function.Exact (B.map ε).mulVec (A.map ε).mulVec := by
  replace h : 1 - S.map ε * A.map ε = B.map ε * S'.map ε := by
    rw [← Matrix.map_mul, ← Matrix.map_mul, ← h, Matrix.map_sub ε (map_sub ε),
      Matrix.map_one ε (map_zero ε) (map_one ε)]
  refine fun v ↦ ⟨fun hv ↦ ⟨S'.map ε *ᵥ v, ?_⟩, ?_⟩
  · rw [Matrix.mulVec_mulVec, ← h, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, hv,
      Matrix.mulVec_zero, Matrix.one_mulVec, sub_zero]
  · rintro ⟨u, rfl⟩
    rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, zero, Matrix.zero_mulVec]

/-- An exact sequence of free modules remains exact in the degrees above one under a ring
homomorphism if the identity in degree one is a sum `C + D₁ S` with `C D₁ = 0`. -/
private theorem twistedComparison_higher {R K : Type} [CommRing R] [CommRing K] {rank : ℕ → ℕ}
    {D : ∀ i, Matrix (Fin (rank i)) (Fin (rank (i + 1))) R}
    (exD : ∀ i, Function.Exact (D (i + 1)).mulVec (D i).mulVec)
    {C : Matrix (Fin (rank (0 + 1))) (Fin (rank (0 + 1))) R}
    {S : Matrix (Fin (rank (0 + 1 + 1))) (Fin (rank (0 + 1))) R}
    (hC : C * D (0 + 1) = 0) (hS : 1 - C = D (0 + 1) * S) (ε : R →+* K) (i : ℕ) :
    Function.Exact ((D (i + 1 + 1)).map ε).mulVec ((D (i + 1)).map ε).mulVec := by
  have step {i : ℕ} {C : Matrix (Fin (rank (i + 1))) (Fin (rank (i + 1))) R}
      {S : Matrix (Fin (rank (i + 1 + 1))) (Fin (rank (i + 1))) R}
      (hC : C * D (i + 1) = 0) (hS : 1 - C = D (i + 1) * S) :
      ∃ S' : Matrix (Fin (rank (i + 1 + 1 + 1))) (Fin (rank (i + 1 + 1))) R,
        1 - S * D (i + 1) = D (i + 1 + 1) * S' :=
    twistedComparison_factor (exD (i + 1)) fun u ↦ by
      rw [Matrix.mulVec_mulVec, Matrix.mul_sub, ← Matrix.mul_assoc, ← hS, Matrix.sub_mul, hC,
        Matrix.mul_one, Matrix.one_mul, sub_zero, sub_self, Matrix.zero_mulVec]
  obtain ⟨C, S, hC, hS⟩ : ∃ (C : Matrix (Fin (rank (i + 1))) (Fin (rank (i + 1))) R)
      (S : Matrix (Fin (rank (i + 1 + 1))) (Fin (rank (i + 1))) R),
      C * D (i + 1) = 0 ∧ 1 - C = D (i + 1) * S := by
    induction i with
    | zero => exact ⟨C, S, hC, hS⟩
    | succ i ih =>
      obtain ⟨C, S, hC, hS⟩ := ih
      obtain ⟨S', hS'⟩ := step hC hS
      refine ⟨S * D (i + 1), S', ?_, hS'⟩
      rw [Matrix.mul_assoc, mul_eq_zero_of_exact_mulVec (exD _), Matrix.mul_zero]
  obtain ⟨S', hS'⟩ := step hC hS
  refine twistedComparison_exact ε ?_ hS'
  rw [mul_eq_zero_of_exact_mulVec (exD _), Matrix.map_zero ε (map_zero ε)]

/-- Let the elements `X i` of `N` generate the same submodule as the elements `P j`. Let the columns
of `f` be a basis of the relations of `X`, and let the matrices `D i` be a free resolution of the
relations of `P`. Let `ε` be a ring homomorphism with `ε f = 0`. Then there are matrices `W` and `Y`
with `P = X W` and `W D₀ = f Y`, and `ε W` and `ε Y` identify the homology of the complex of the
matrices `ε (D i)`. -/
theorem exists_comparison {R K N : Type} [CommRing R] [CommRing K] [AddCommGroup N] [Module R N]
    {m l : Type} [Fintype m] [DecidableEq m] [Fintype l] [DecidableEq l]
    {X : m → N} {f : Matrix m l R}
    (exX : Function.Exact f.mulVec (Fintype.linearCombination R X))
    (inj : Function.Injective f.mulVec)
    {rank : ℕ → ℕ} {P : Fin (rank 0) → N} {D : ∀ i, Matrix (Fin (rank i)) (Fin (rank (i + 1))) R}
    (span : Submodule.span R (Set.range P) = Submodule.span R (Set.range X))
    (exP : Function.Exact (D 0).mulVec (Fintype.linearCombination R P))
    (exD : ∀ i, Function.Exact (D (i + 1)).mulVec (D i).mulVec)
    (ε : R →+* K) (zero : f.map ε = 0) :
    ∃ (W : Matrix m (Fin (rank 0)) R) (Y : Matrix l (Fin (rank (0 + 1))) R),
      (∀ j, P j = ∑ i, W i j • X i) ∧ W * D 0 = f * Y ∧
      IsHomologyIso (fun i ↦ (D i).map ε) (W.map ε) (Y.map ε) := by
  obtain ⟨W, hW, liftW⟩ := twistedComparison_express span.le
  obtain ⟨V, -, liftV⟩ := twistedComparison_express span.ge
  -- the two chain maps `(W, Y)` and `(V, Z)`
  obtain ⟨Y, hY⟩ := twistedComparison_factor exX (M := W * D 0) fun u ↦ by
    rw [← Matrix.mulVec_mulVec, liftW, exP.apply_apply_eq_zero]
  obtain ⟨Z, hZ⟩ := twistedComparison_factor exP (M := V * f) fun u ↦ by
    rw [← Matrix.mulVec_mulVec, liftV, exX.apply_apply_eq_zero]
  -- the homotopies between their composites and the identities
  obtain ⟨t, ht⟩ := twistedComparison_factor exX (M := W * V - 1) fun u ↦ by
    rw [Matrix.sub_mulVec, map_sub, ← Matrix.mulVec_mulVec, liftW, liftV, Matrix.one_mulVec,
      sub_self]
  obtain ⟨S₀, hS₀⟩ := twistedComparison_factor exP (M := 1 - V * W) fun u ↦ by
    rw [Matrix.sub_mulVec, map_sub, ← Matrix.mulVec_mulVec, liftV, liftW, Matrix.one_mulVec,
      sub_self]
  have cancel {k : Type} [Fintype k] [DecidableEq k] {A B : Matrix l k R} (h : f * A = f * B) :
      A = B :=
    Matrix.ext_of_mulVec_single fun j ↦ inj (by rw [Matrix.mulVec_mulVec, h, Matrix.mulVec_mulVec])
  have hYZ : Y * Z = 1 + t * f := cancel <| by
    rw [← Matrix.mul_assoc, ← hY, Matrix.mul_assoc, ← hZ, ← Matrix.mul_assoc, eq_add_of_sub_eq ht,
      Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, Matrix.one_mul, Matrix.mul_one, add_comm]
  have hD := mul_eq_zero_of_exact_mulVec (exD 0)
  have hYD : Y * D (0 + 1) = 0 := cancel <| by
    rw [← Matrix.mul_assoc, ← hY, Matrix.mul_assoc, hD, Matrix.mul_zero, Matrix.mul_zero]
  obtain ⟨S₁, hS₁⟩ := twistedComparison_factor (exD 0) (M := 1 - (Z * Y + S₀ * D 0)) fun u ↦ by
    rw [Matrix.mulVec_mulVec, Matrix.mul_sub, Matrix.mul_add, ← Matrix.mul_assoc, ← hZ,
      ← Matrix.mul_assoc, ← hS₀, Matrix.sub_mul, Matrix.mul_assoc V, ← hY, Matrix.mul_assoc,
      Matrix.mul_one, Matrix.one_mul, add_sub_cancel, sub_self, Matrix.zero_mulVec]
  -- the base change
  have base {a b : Type} {M M' : Matrix a b R} (h : M = M') : M.map ε = M'.map ε := by rw [h]
  have one {a : Type} [DecidableEq a] : (1 : Matrix a a R).map ε = 1 :=
    Matrix.map_one ε (map_zero ε) (map_one ε)
  have high := twistedComparison_higher exD (by
    rw [Matrix.add_mul, Matrix.mul_assoc, hYD, Matrix.mul_assoc, hD, Matrix.mul_zero,
      Matrix.mul_zero, add_zero]) hS₁ ε
  replace ht := base ht
  replace hZ := base hZ
  replace hYZ := base hYZ
  replace hD := base hD
  replace hYD := base hYD
  replace hS₁ := base hS₁
  simp only [Matrix.map_mul, Matrix.map_sub ε (map_sub ε), Matrix.map_add ε (map_add ε), one, zero,
    Matrix.map_zero ε (map_zero ε), Matrix.zero_mul, Matrix.mul_zero, add_zero, sub_eq_zero]
    at ht hZ hYZ hD hYD hS₁
  refine ⟨W, Y, hW, hY, fun w ↦ ⟨V.map ε *ᵥ w, by rw [Matrix.mulVec_mulVec, ht, Matrix.one_mulVec]⟩,
    twistedComparison_exact ε (by rw [hY, Matrix.map_mul, zero, Matrix.zero_mul]) hS₀,
    fun w ↦ ⟨Z.map ε *ᵥ w, by rw [Matrix.mulVec_mulVec, ← hZ, Matrix.zero_mulVec],
      by rw [Matrix.mulVec_mulVec, hYZ, Matrix.one_mulVec]⟩, fun v ↦ ⟨fun ⟨h₀, h₁⟩ ↦ ?_, ?_⟩, high⟩
  · refine ⟨S₁.map ε *ᵥ v, ?_⟩
    rw [Matrix.mulVec_mulVec, ← hS₁, Matrix.sub_mulVec, Matrix.add_mulVec, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, h₀, h₁, Matrix.mulVec_zero, Matrix.mulVec_zero, Matrix.one_mulVec,
      add_zero, sub_zero]
  · rintro ⟨u, rfl⟩
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hD, hYD, Matrix.zero_mulVec, Matrix.zero_mulVec]
    exact ⟨rfl, rfl⟩

end Resolution
