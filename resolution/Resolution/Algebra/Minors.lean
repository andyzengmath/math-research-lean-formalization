module

public import Resolution.Analysis.Matrices
public import Mathlib.LinearAlgebra.Dimension.Localization
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Minors and generalized inverses

If all minors of order `r + 1` of a matrix `D` vanish, then every minor `δ` of order `r` comes with
a matrix `B` such that `D B D = δ D`. Over the real numbers this gives a generalized inverse
depending smoothly on a matrix of constant rank.
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ContDiff Matrix

namespace Resolution

section CommRing

variable {R S : Type} [CommRing R] [CommRing S] {l m n : Type} [Fintype l] [Fintype m] [Fintype n]
  [DecidableEq m] [DecidableEq n] {r : ℕ}

/-- The minor with rows `I` and columns `J`. -/
def minor (D : Matrix m n R) (I : Fin r → m) (J : Fin r → n) : R := (D.submatrix I J).det

/-- The adjugate of the block with rows `I` and columns `J`, placed in the transposed position. -/
def minorInverse (D : Matrix m n R) (I : Fin r → m) (J : Fin r → n) : Matrix n m R :=
  fun b a ↦ ∑ p, ∑ q, if J p = b ∧ I q = a then (D.submatrix I J).adjugate p q else 0

omit [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] in
theorem minor_map (f : R →+* S) (D : Matrix m n R) (I : Fin r → m) (J : Fin r → n) :
    minor (D.map f) I J = f (minor D I J) := by
  rw [minor, minor, Matrix.submatrix_map, RingHom.map_det, RingHom.mapMatrix_apply]

omit [Fintype m] [Fintype n] in
theorem minorInverse_map (f : R →+* S) (D : Matrix m n R) (I : Fin r → m) (J : Fin r → n) :
    minorInverse (D.map f) I J = (minorInverse D I J).map f := by
  have adj : ((D.submatrix I J).map f).adjugate = (D.submatrix I J).adjugate.map f :=
    (f.map_adjugate (D.submatrix I J)).symm
  ext b a
  simp only [minorInverse, Matrix.map_apply, Matrix.submatrix_map, adj, map_sum, apply_ite f,
    map_zero]

/-- A determinant expanded along the first row and the first column, in terms of the adjugate of
the complementary block. -/
private theorem det_border (M : Matrix (Fin (r + 1)) (Fin (r + 1)) R) :
    M.det = M 0 0 * (M.submatrix Fin.succ Fin.succ).det -
      ∑ p, ∑ q, M 0 p.succ * (M.submatrix Fin.succ Fin.succ).adjugate p q * M q.succ 0 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · simp
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    obtain _ | r := r
    · exact p.elim0
    · rw [Matrix.det_succ_column_zero, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      have block : (M.submatrix Fin.succ p.succ.succAbove).submatrix q.succAbove Fin.succ =
          (M.submatrix Fin.succ Fin.succ).submatrix q.succAbove p.succAbove := by
        ext i j
        simp only [Matrix.submatrix_apply, Fin.succ_succAbove_succ]
      rw [Matrix.adjugate_fin_succ_eq_det_submatrix, block, Matrix.submatrix_apply,
        Fin.succ_succAbove_zero, Fin.val_succ]
      ring

omit [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] in
/-- The minor obtained by adding the row `i` and the column `j` to the block with rows `I` and
columns `J`, in terms of the determinant and the adjugate of that block. -/
private theorem minor_cons (D : Matrix m n R) (I : Fin r → m) (J : Fin r → n) (i : m) (j : n) :
    minor D (Fin.cons i I) (Fin.cons j J) = D i j * minor D I J -
      ∑ p, ∑ q, D i (J p) * (D.submatrix I J).adjugate p q * D (I q) j :=
  det_border (D.submatrix (Fin.cons i I) (Fin.cons j J))

/-- The product `D * minorInverse D I J * D` factors through the block with rows `I` and
columns `J`. -/
private theorem mul_minorInverse_mul_eq (D : Matrix m n R) (I : Fin r → m) (J : Fin r → n) :
    D * minorInverse D I J * D =
      D.submatrix id J * ((D.submatrix I J).adjugate * D.submatrix I id) := by
  have factor : minorInverse D I J = (1 : Matrix n n R).submatrix id J *
      ((D.submatrix I J).adjugate * (1 : Matrix m m R).submatrix I id) := by
    ext b a
    simp only [minorInverse, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.one_apply, id,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    by_cases hp : J p = b <;> by_cases hq : I q = a <;> simp [hp, hq, eq_comm (a := b)]
  have left : D * (1 : Matrix n n R).submatrix id J = D.submatrix id J := by
    ext i p
    simp [Matrix.mul_apply, Matrix.one_apply]
  have right : (1 : Matrix m m R).submatrix I id * D = D.submatrix I id := by
    ext q j
    simp [Matrix.mul_apply, Matrix.one_apply]
  rw [factor, ← Matrix.mul_assoc, left, Matrix.mul_assoc, Matrix.mul_assoc, right]

theorem mul_minorInverse_mul (D : Matrix m n R) (I : Fin r → m) (J : Fin r → n)
    (h : ∀ (I' : Fin (r + 1) → m) (J' : Fin (r + 1) → n), minor D I' J' = 0) :
    D * minorInverse D I J * D = minor D I J • D := by
  ext i j
  have border := minor_cons D I J i j
  rw [h, eq_comm, sub_eq_zero] at border
  rw [mul_minorInverse_mul_eq, Matrix.smul_apply, smul_eq_mul, mul_comm, border]
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id, Finset.mul_sum, mul_assoc]

variable [IsDomain R]

omit [Fintype m] [DecidableEq m] [DecidableEq n] in
theorem minor_eq_zero_of_rank_lt [Finite m] {D : Matrix m n R} (h : D.rank < r) (I : Fin r → m)
    (J : Fin r → n) : minor D I J = 0 := by
  by_contra ne
  have le := D.rank_submatrix_le I J
  rw [Matrix.rank_of_det_ne_zero ne, Fintype.card_fin] at le
  exact absurd h le.not_gt

omit [Fintype m] [DecidableEq m] [DecidableEq n] in
theorem exists_minor_ne_zero [Finite m] {D : Matrix m n R} (h : r ≤ D.rank) :
    ∃ (I : Fin r → m) (J : Fin r → n), minor D I J ≠ 0 := by
  classical
  have := Fintype.ofFinite m
  induction r with
  | zero => exact ⟨Fin.elim0, Fin.elim0, by simp [minor]⟩
  | succ r ih =>
    obtain ⟨I, J, ne⟩ := ih (Nat.le_of_succ_le h)
    by_contra! zero
    -- a nonzero multiple of `D` factors through a free module of rank `r`
    have le : (minor D I J • D).rank ≤ r := by
      rw [← mul_minorInverse_mul D I J zero, mul_minorInverse_mul_eq]
      exact (Matrix.rank_mul_le_left _ _).trans
        ((D.submatrix id J).rank_le_card_width.trans (Fintype.card_fin r).le)
    rw [Matrix.rank_smul_of_mem_nonZeroDivisors D (mem_nonZeroDivisors_of_ne_zero ne)] at le
    exact absurd (h.trans le) (Nat.not_succ_le_self r)

omit [Fintype l] [DecidableEq m] [DecidableEq n] in
/-- The ranks of two consecutive matrices of an exact sequence add up to the size in between. -/
theorem rank_add_rank_of_exact [Finite l] {M : Matrix l m R} {N : Matrix m n R}
    (h : Function.Exact N.mulVec M.mulVec) : M.rank + N.rank = Fintype.card m := by
  have ker : LinearMap.ker M.mulVecLin = LinearMap.range N.mulVecLin := LinearMap.exact_iff.mp h
  rw [← M.finrank_range_mulVecLin, ← N.finrank_range_mulVecLin, ← ker,
    M.mulVecLin.finrank_range_add_finrank_ker, Module.finrank_fintype_fun_eq_card]

end CommRing

section Real

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {p : X} {m n : Type} [Fintype m]
  [Fintype n] [DecidableEq m] [DecidableEq n] {r : ℕ}

/-- A generalized inverse of `D`, given by a formula that is smooth in `D` on matrices of
rank `r`. -/
def pinv (r : ℕ) (D : Matrix m n ℝ) : Matrix n m ℝ :=
  (∑ I : Fin r → m, ∑ J : Fin r → n, minor D I J ^ 2)⁻¹ •
    ∑ I : Fin r → m, ∑ J : Fin r → n, minor D I J • minorInverse D I J

omit [DecidableEq m] [DecidableEq n] in
/-- The sum of the squares of the minors of order `r` of a real matrix of rank `r` is nonzero. -/
private theorem sum_minor_sq_ne_zero {D : Matrix m n ℝ} (h : D.rank = r) :
    ∑ I : Fin r → m, ∑ J : Fin r → n, minor D I J ^ 2 ≠ 0 := by
  obtain ⟨I, J, ne⟩ := exists_minor_ne_zero h.ge
  refine (Finset.sum_pos' (fun I _ ↦ Finset.sum_nonneg fun J _ ↦ sq_nonneg _)
    ⟨I, Finset.mem_univ I, ?_⟩).ne'
  exact Finset.sum_pos' (fun J _ ↦ sq_nonneg _) ⟨J, Finset.mem_univ J, by positivity⟩

theorem mul_pinv_mul {D : Matrix m n ℝ} (h : D.rank = r) : D * pinv r D * D = D := by
  have zero (I : Fin (r + 1) → m) (J : Fin (r + 1) → n) : minor D I J = 0 :=
    minor_eq_zero_of_rank_lt (h.trans_lt r.lt_succ_self) I J
  simp only [pinv, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul,
    mul_minorInverse_mul D _ _ zero, smul_smul, ← sq, ← Finset.sum_smul,
    inv_mul_cancel₀ (sum_minor_sq_ne_zero h), one_smul]

theorem mulVec_pinv {D : Matrix m n ℝ} (h : D.rank = r) {z : m → ℝ} (hz : ∃ u, D *ᵥ u = z) :
    D *ᵥ (pinv r D *ᵥ z) = z := by
  obtain ⟨u, rfl⟩ := hz
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, mul_pinv_mul h]

omit [Fintype m] [Fintype n] in
/-- The matrix `minorInverse (M x) I J` is smooth in `x` when `M` is. -/
private theorem SmoothMatrix.minorInverse {M : X → Matrix m n ℝ} (hM : SmoothMatrix M p)
    (I : Fin r → m) (J : Fin r → n) :
    SmoothMatrix (fun x ↦ Resolution.minorInverse (M x) I J) p := by
  intro b a
  refine SmoothNear.sum fun k _ ↦ SmoothNear.sum fun q _ ↦ ?_
  by_cases h : J k = b ∧ I q = a
  · simpa only [ite_eq_left h] using (hM.submatrix I J).adjugate k q
  · simpa only [ite_eq_right h] using SmoothNear.const 0

theorem SmoothMatrix.pinv {M : X → Matrix m n ℝ} (hM : SmoothMatrix M p) (h : (M p).rank = r) :
    SmoothMatrix (fun x ↦ Resolution.pinv r (M x)) p := by
  have smooth (I : Fin r → m) (J : Fin r → n) : SmoothNear (fun x ↦ minor (M x) I J) p :=
    (hM.submatrix I J).det
  refine SmoothMatrix.smul (SmoothNear.inv ?_ (sum_minor_sq_ne_zero h)) ?_
  · simp only [sq]
    exact SmoothNear.sum fun I _ ↦ SmoothNear.sum fun J _ ↦ (smooth I J).mul (smooth I J)
  · exact SmoothMatrix.sum fun I _ ↦ SmoothMatrix.sum fun J _ ↦
      SmoothMatrix.smul (smooth I J) (hM.minorInverse I J)

set_option linter.unusedSectionVars false in
omit [DecidableEq m] [DecidableEq n] in
/-- The rank cannot drop suddenly. -/
theorem eventually_rank_le {M : X → Matrix m n ℝ} (hM : ∀ i j, ContinuousAt (fun x ↦ M x i j) p) :
    ∀ᶠ x in 𝓝 p, (M p).rank ≤ (M x).rank := by
  obtain ⟨I, J, ne⟩ := exists_minor_ne_zero (le_refl (M p).rank)
  have cont : ContinuousAt (fun x ↦ minor (M x) I J) p := by
    simp only [minor, Matrix.det_apply', Matrix.submatrix_apply]
    exact tendsto_finsetSum _ fun σ _ ↦ tendsto_const_nhds.mul
      (tendsto_finsetProd _ fun k _ ↦ hM (I (σ k)) (J k))
  filter_upwards [cont.eventually_ne ne] with x hx
  exact not_lt.mp fun lt ↦ hx (minor_eq_zero_of_rank_lt lt I J)

end Real

end Resolution
