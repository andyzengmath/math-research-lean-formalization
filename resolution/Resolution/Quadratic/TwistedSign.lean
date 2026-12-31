module

public import Resolution.Quadratic.TwistedComparison
public import Mathlib.Basic.Sign.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Instances.Sign

/-!
# The determinants of the holonomies of a complex over the circle

A finite complex of vector bundles over the circle is described on the real line: its terms are the
spaces `ℝ^{rank i}` with orthogonal matrices `g i`, and its differentials are continuous families
`d i θ` of matrices with `d i (θ + 1) * g (i + 1) = g i * d i θ`. If the homology is concentrated in
the degrees zero and one and is given by bundles with the holonomies `p` and `r`, then the product
of the determinants of all `g i` has the sign of `det p * det r`. All these determinants are `±1`,
so it does not matter that the paper takes the alternating product.

The proof shortens the complex. If `T` followed by the surjective map `A` is exact, then the map
`(u, v) ↦ T u + Aᵀ v` is surjective, and its kernel is the kernel of `T`. At the end there is one
continuous family of invertible matrices, whose determinant has a constant sign.
-/

@[expose] public section

noncomputable section

open scoped Matrix

namespace Resolution

/-- If a continuous family of invertible matrices is compatible with the matrix `p` and the
orthogonal matrix `q` when the parameter increases by one, then the determinants of `p` and `q` have
the same sign. -/
private theorem twistedSign_det_pos {m n : Type} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] {A : ℝ → Matrix m n ℝ} {p : Matrix m m ℝ} {q : Matrix n n ℝ}
    (cA : Continuous A) (hq : q * qᵀ = 1) (bij : ∀ θ, Function.Bijective (A θ).mulVec)
    (eqA : ∀ θ, A (θ + 1) * q = p * A θ) : 0 < p.det * q.det := by
  obtain ⟨e⟩ : Nonempty (m ≃ n) := Fintype.card_eq.mp <| by
    simpa using (LinearEquiv.ofBijective (A 0).mulVecLin (bij 0)).finrank_eq.symm
  let f (θ : ℝ) : ℝ := ((A θ).submatrix id e).det
  have cf : Continuous f := (cA.matrix_submatrix id e).matrix_det
  have ne (θ : ℝ) : f θ ≠ 0 := by
    refine ((Matrix.isUnit_iff_isUnit_det _).mp <|
      Matrix.mulVec_injective_iff_isUnit.mp fun u v h ↦ ?_).ne_zero
    simp only [Matrix.submatrix_mulVec_equiv, Function.comp_id] at h
    exact e.symm.surjective.injective_comp_right ((bij θ).1 h)
  have rel : f 1 * q.det = p.det * f 0 := by
    have := congrArg (fun M ↦ (M.submatrix id e).det) (eqA 0)
    rwa [zero_add, ← Matrix.submatrix_mul_equiv _ _ _ e, Matrix.det_mul,
      Matrix.det_submatrix_equiv_self, ← Matrix.submatrix_mul_equiv _ _ _ (Equiv.refl m),
      Matrix.det_mul] at this
  have sign : SignType.sign (f 0) = SignType.sign (f 1) :=
    isPreconnected_univ.sign_eq_of_continuousOn cf.continuousOn (fun θ _ ↦ ne θ) trivial trivial
  have unit : q.det ≠ 0 := fun h ↦ by simpa [h] using congrArg Matrix.det hq
  have := congrArg SignType.sign rel
  rw [sign_mul, sign_mul, ← sign, mul_comm, mul_left_inj' (by simpa using ne 0)] at this
  rw [← sign_eq_one_iff, sign_mul, ← this, ← sign_mul, sign_eq_one_iff]
  exact mul_self_pos.mpr unit

/-- If `D`, `T`, `A` is an exact sequence with `A` surjective, then `(u, v) ↦ T u + Aᵀ v` is
surjective, and its kernel consists of the vectors `(D c, 0)`. -/
private theorem twistedSign_shorten {m n a b : Type} [Fintype m] [DecidableEq m] [Fintype n]
    [Fintype a] [Fintype b] {A : Matrix m n ℝ} {T : Matrix n a ℝ} {D : Matrix a b ℝ}
    (surj : Function.Surjective A.mulVec) (exA : Function.Exact T.mulVec A.mulVec)
    (exT : Function.Exact D.mulVec T.mulVec) :
    Function.Surjective (T.fromCols Aᵀ).mulVec ∧
      Function.Exact (D.fromRows (0 : Matrix m b ℝ)).mulVec (T.fromCols Aᵀ).mulVec := by
  have unit : IsUnit (A * Aᵀ) := by
    rwa [← Matrix.mulVec_surjective_iff_isUnit, Matrix.mulVec_surjective_iff_rank_eq_card,
      Matrix.rank_self_mul_transpose, ← Matrix.mulVec_surjective_iff_rank_eq_card]
  refine ⟨fun v ↦ ?_, fun z ↦ ?_⟩
  · obtain ⟨u, hu⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr unit (A *ᵥ v)
    obtain ⟨w, hw⟩ := (exA (v - Aᵀ *ᵥ u)).mp (by
      rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hu, sub_self])
    exact ⟨Sum.elim w u, by rw [Matrix.fromCols_mulVec_sumElim, hw, sub_add_cancel]⟩
  · obtain ⟨w, u, rfl⟩ : ∃ w u, Sum.elim w u = z := ⟨_, _, Sum.elim_comp_inl_inr z⟩
    simp only [Matrix.fromCols_mulVec_sumElim, Set.mem_range, Matrix.fromRows_mulVec,
      Matrix.zero_mulVec, Sum.elim_eq_iff]
    constructor
    · intro h
      obtain rfl : u = 0 := Matrix.mulVec_injective_of_isUnit unit <| by
        simpa [Matrix.mulVec_add, exA.apply_apply_eq_zero] using congrArg A.mulVec h
      obtain ⟨c, hc⟩ := (exT w).mp (by simpa using h)
      exact ⟨c, hc, rfl⟩
    · rintro ⟨c, rfl, rfl⟩
      simpa using exT.apply_apply_eq_zero c

/-- Let `⋯ → ℝ^{rank 1} → ℝ^{rank 0} → ℝⁿ → ℝᵐ → 0` be a finite exact sequence that depends
continuously on a real parameter and is compatible with orthogonal matrices when the parameter
increases by one. Then the product of the determinants of these matrices is positive. -/
theorem prod_det_pos_of_exact {rank : ℕ → ℕ} {k : ℕ} (top : ∀ i, k ≤ i → rank i = 0)
    {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {A : ℝ → Matrix m n ℝ} {T : ℝ → Matrix n (Fin (rank 0)) ℝ}
    {D : ∀ i, ℝ → Matrix (Fin (rank i)) (Fin (rank (i + 1))) ℝ}
    {p : Matrix m m ℝ} {q : Matrix n n ℝ} {g : ∀ i, Matrix (Fin (rank i)) (Fin (rank i)) ℝ}
    (cA : Continuous A) (cT : Continuous T) (cD : ∀ i, Continuous (D i))
    (hp : p * pᵀ = 1) (hq : q * qᵀ = 1) (hg : ∀ i, g i * (g i)ᵀ = 1)
    (surj : ∀ θ, Function.Surjective (A θ).mulVec)
    (exA : ∀ θ, Function.Exact (T θ).mulVec (A θ).mulVec)
    (exT : ∀ θ, Function.Exact (D 0 θ).mulVec (T θ).mulVec)
    (exD : ∀ i θ, Function.Exact (D (i + 1) θ).mulVec (D i θ).mulVec)
    (eqA : ∀ θ, A (θ + 1) * q = p * A θ) (eqT : ∀ θ, T (θ + 1) * g 0 = q * T θ)
    (eqD : ∀ i θ, D i (θ + 1) * g (i + 1) = g i * D i θ) :
    0 < p.det * q.det * ∏ i ∈ Finset.range k, (g i).det := by
  induction k generalizing m n rank with
  | zero =>
    have : IsEmpty (Fin (rank 0)) := Fin.isEmpty_iff.mpr (top 0 le_rfl)
    rw [Finset.prod_range_zero, mul_one]
    refine twistedSign_det_pos cA hq (fun θ ↦ ⟨?_, surj θ⟩) eqA
    refine (injective_iff_map_eq_zero (A θ).mulVecLin).mpr fun v hv ↦ ?_
    obtain ⟨u, rfl⟩ := (exA θ v).mp hv
    rw [Subsingleton.elim u 0, Matrix.mulVec_zero]
  | succ k ih =>
    have eqA' (θ : ℝ) : (A (θ + 1))ᵀ * p = q * (A θ)ᵀ := by
      have hA : A (θ + 1) = p * A θ * qᵀ := by
        rw [← eqA, Matrix.mul_assoc, hq, Matrix.mul_one]
      rw [hA, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.mul_assoc, Matrix.mul_assoc, mul_eq_one_comm.mp hp, Matrix.mul_one]
    have step := ih (rank := fun i ↦ rank (i + 1)) (fun i hi ↦ top (i + 1) (by lia))
      (A := fun θ ↦ (T θ).fromCols (A θ)ᵀ) (T := fun θ ↦ (D 0 θ).fromRows 0)
      (D := fun i ↦ D (i + 1)) (p := q) (q := Matrix.fromBlocks (g 0) 0 0 p)
      (g := fun i ↦ g (i + 1)) ?_ ?_ (fun i ↦ cD (i + 1)) hq ?_ (fun i ↦ hg (i + 1))
      (fun θ ↦ (twistedSign_shorten (surj θ) (exA θ) (exT θ)).1)
      (fun θ ↦ (twistedSign_shorten (surj θ) (exA θ) (exT θ)).2) ?_ (fun i ↦ exD (i + 1)) ?_ ?_
      (fun i ↦ eqD (i + 1))
    · rw [Matrix.det_fromBlocks_zero₂₁] at step
      rw [Finset.prod_range_succ']
      linarith
    · exact continuous_matrix fun i ↦ Sum.forall.mpr ⟨cT.matrix_elem i, fun j ↦ cA.matrix_elem j i⟩
    · exact continuous_matrix (Sum.forall.mpr ⟨(cD 0).matrix_elem, fun _ _ ↦ continuous_const⟩)
    · simp [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, hg 0, hp]
    · intro θ c
      rw [← exD 0 θ c, Matrix.fromRows_mulVec, Matrix.zero_mulVec, ← Sum.elim_zero_zero,
        Sum.elim_eq_iff]
      simp
    · intro θ
      rw [Matrix.fromCols_mul_fromBlocks, Matrix.mul_fromCols, eqT, eqA']
      simp
    · intro θ
      rw [Matrix.fromRows_mul, Matrix.fromBlocks_mul_fromRows, eqD 0]
      simp

/-- Let `d i θ` be the differentials of a finite complex that depends continuously on a real
parameter and is compatible with the orthogonal matrices `g i` when the parameter increases by one.
Suppose that `Φ` identifies its homology in degree zero with `ℝᵐ`, that `Ψ` restricted to the kernel
of `d 0` identifies its homology in degree one with `ℝˡ`, that these maps are compatible with the
orthogonal matrices `p` and `r`, and that the higher homology vanishes. Then the product of `det p`,
`det r` and the determinants of all `g i` is positive. -/
theorem prod_det_pos_of_homology {rank : ℕ → ℕ} {k : ℕ} (top : ∀ i, k ≤ i → rank i = 0)
    {m l : Type} [Fintype m] [DecidableEq m] [Fintype l] [DecidableEq l]
    {d : ∀ i, ℝ → Matrix (Fin (rank i)) (Fin (rank (i + 1))) ℝ}
    {Φ : ℝ → Matrix m (Fin (rank 0)) ℝ} {Ψ : ℝ → Matrix l (Fin (rank (0 + 1))) ℝ}
    {g : ∀ i, Matrix (Fin (rank i)) (Fin (rank i)) ℝ} {p : Matrix m m ℝ} {r : Matrix l l ℝ}
    (cd : ∀ i, Continuous (d i)) (cΦ : Continuous Φ) (cΨ : Continuous Ψ)
    (hg : ∀ i, g i * (g i)ᵀ = 1) (hp : p * pᵀ = 1) (hr : r * rᵀ = 1)
    (hom : ∀ θ, IsHomologyIso (fun i ↦ d i θ) (Φ θ) (Ψ θ))
    (eqd : ∀ i θ, d i (θ + 1) * g (i + 1) = g i * d i θ)
    (eqΦ : ∀ θ, Φ (θ + 1) * g 0 = p * Φ θ) (eqΨ : ∀ θ, Ψ (θ + 1) * g (0 + 1) = r * Ψ θ) :
    0 < p.det * r.det * ∏ i ∈ Finset.range k, (g i).det := by
  have step := prod_det_pos_of_exact (rank := fun i ↦ rank (i + 1)) (k := k)
    (fun i hi ↦ top (i + 1) (by lia)) (A := fun θ ↦ (Φ θ).fromCols (0 : Matrix m l ℝ))
    (T := fun θ ↦ (d 0 θ).fromRows (Ψ θ)) (D := fun i ↦ d (i + 1)) (p := p)
    (q := Matrix.fromBlocks (g 0) 0 0 r) (g := fun i ↦ g (i + 1)) ?_ ?_ (fun i ↦ cd (i + 1)) hp ?_
    (fun i ↦ hg (i + 1)) ?_ ?_ ?_ (fun i θ ↦ (hom θ).higher i) ?_ ?_ (fun i ↦ eqd (i + 1))
  · have : IsEmpty (Fin (rank k)) := Fin.isEmpty_iff.mpr (top k le_rfl)
    have prod : (∏ i ∈ Finset.range k, (g (i + 1)).det) * (g 0).det =
        ∏ i ∈ Finset.range k, (g i).det := by
      rw [← Finset.prod_range_succ' fun i ↦ (g i).det, Finset.prod_range_succ, Matrix.det_isEmpty,
        mul_one]
    rw [Matrix.det_fromBlocks_zero₂₁] at step
    rw [← prod]
    linarith
  · exact continuous_matrix fun i ↦ Sum.forall.mpr ⟨cΦ.matrix_elem i, fun _ ↦ continuous_const⟩
  · exact continuous_matrix (Sum.forall.mpr ⟨(cd 0).matrix_elem, cΨ.matrix_elem⟩)
  · simp [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, hg 0, hr]
  · intro θ w
    obtain ⟨u, hu⟩ := (hom θ).surjective w
    exact ⟨Sum.elim u 0, by simpa [Matrix.fromCols_mulVec_sumElim] using hu⟩
  · intro θ z
    obtain ⟨u, v, rfl⟩ : ∃ u v, Sum.elim u v = z := ⟨_, _, Sum.elim_comp_inl_inr z⟩
    simp only [Matrix.fromCols_mulVec_sumElim, Matrix.zero_mulVec, add_zero, Set.mem_range,
      Matrix.fromRows_mulVec, Sum.elim_eq_iff]
    refine ((hom θ).exact u).trans ⟨?_, fun ⟨c, hc, _⟩ ↦ ⟨c, hc⟩⟩
    rintro ⟨c, rfl⟩
    obtain ⟨c', hc, hv⟩ := (hom θ).onto (v - Ψ θ *ᵥ c)
    exact ⟨c + c', by simp [Matrix.mulVec_add, hc], by simp [Matrix.mulVec_add, hv]⟩
  · intro θ c
    rw [← (hom θ).ker c, Matrix.fromRows_mulVec, ← Sum.elim_zero_zero, Sum.elim_eq_iff]
  · intro θ
    rw [Matrix.fromCols_mul_fromBlocks, Matrix.mul_fromCols, eqΦ]
    simp
  · intro θ
    rw [Matrix.fromRows_mul, Matrix.fromBlocks_mul_fromRows, eqd 0, eqΨ]
    simp

end Resolution
