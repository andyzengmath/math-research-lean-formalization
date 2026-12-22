module

public import Submersion.Interval.Fractions.Regular
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Maximal minors and the column relations

For regular entries on an interval of positive length the generic rank is
the maximum real rank on that interval. The argument allows empty minors
and uses all maps of index sets so that replacement columns are included.
-/

@[expose] public section

noncomputable section

namespace Submersion.Interval.Fractions

open Set

variable {a : ℝ} {D b q r : ℕ} {M : ℝ → Mat b q}

def GenericRank (a : ℝ) (r : ℕ) (M : ℝ → Mat b q) : Prop :=
  (∀ x ∈ window a, (Matrix.of (M x)).rank ≤ r) ∧
    ∃ x ∈ window a, (Matrix.of (M x)).rank = r

abbrev Index (b q r : ℕ) := (Fin r → Fin b) × (Fin r → Fin q)

def minor (A : Mat b q) (i : Index b q r) :=
  ((Matrix.of A).submatrix i.1 i.2).det

def minorDegree (r D : ℕ) := Fintype.card (Equiv.Perm (Fin r)) * (r * D)

theorem regular_minor (h : Entries a D M) (i : Index b q r) :
    Regular a (minorDegree r D) (fun t ↦ minor (M t) i) := by
  simp only [minor, Matrix.det_apply', Matrix.submatrix_apply, Matrix.of_apply]
  apply Regular.sum (D := r * D)
  intro σ
  apply Regular.scale
  simpa only [Finset.card_univ, Fintype.card_fin] using
    Regular.prod Finset.univ (fun l ↦ h (i.1 (σ l)) (i.2 l))

theorem choose_columns {A : Matrix (Fin b) (Fin q) ℝ} (h : A.rank = r) :
    ∃ v : Fin r → Fin q, (A.submatrix id v).rank = r := by
  obtain ⟨ι, u, hu, span, li⟩ := exists_linearIndependent' ℝ A.col
  let := Fintype.ofInjective u hu
  have card : Fintype.card ι = r := by
    rw [← finrank_span_eq_card li, span, A.finrank_span_range_col, h]
  let e := (Fintype.equivFinOfCardEq card).symm
  refine ⟨u ∘ e, ?_⟩
  rw [← Matrix.finrank_span_range_col]
  exact (finrank_span_eq_card (li.comp e e.injective)).trans (Fintype.card_fin r)

theorem nonzero_minor {A : Mat b q} (h : (Matrix.of A).rank = r) :
    ∃ i : Index b q r, minor A i ≠ 0 := by
  obtain ⟨v, hv⟩ := choose_columns h
  obtain ⟨u, hu⟩ := choose_columns ((Matrix.rank_transpose _).trans hv)
  let B := (Matrix.of A).submatrix u v
  have br : B.rank = Fintype.card (Fin r) := by
    rw [Fintype.card_fin, ← B.rank_transpose]
    exact hu
  refine ⟨(u, v), ?_⟩
  exact ((B.isUnit_iff_isUnit_det).mp
    (Matrix.mulVec_surjective_iff_isUnit.mp
      (Matrix.mulVec_surjective_iff_rank_eq_card.mpr br))).ne_zero

theorem span_columns (A : Matrix (Fin b) (Fin q) ℝ) (h : A.rank ≤ r)
    {u : Fin r → Fin b} {v : Fin r → Fin q} (ne : (A.submatrix u v).det ≠ 0)
    (j : Fin q) : ∃ w, (A.submatrix id v).mulVec w = A.col j := by
  let B := A.submatrix id v
  have le : r ≤ B.rank := by
    have m : (A.submatrix u v).rank ≤ B.rank := B.rank_submatrix_le u id
    rwa [Matrix.rank_of_det_ne_zero ne, Fintype.card_fin] at m
  have eq : LinearMap.range B.mulVecLin = LinearMap.range A.mulVecLin := by
    apply Submodule.eq_of_le_of_finrank_le
    · rw [Matrix.range_mulVecLin, Matrix.range_mulVecLin]
      exact Submodule.span_mono fun _ ⟨k, hk⟩ ↦ ⟨v k, hk⟩
    rw [Matrix.finrank_range_mulVecLin, Matrix.finrank_range_mulVecLin]
    exact h.trans le
  change A.col j ∈ LinearMap.range B.mulVecLin
  rw [eq]
  exact ⟨_, Matrix.mulVec_single_one _ j⟩

/-- Cramer's rule simultaneously for every source column. -/
theorem cramer_columns (A : Mat b q) (h : (Matrix.of A).rank ≤ r)
    (i : Index b q r) (ne : minor A i ≠ 0) (j : Fin q) (k : Fin b) :
    minor A i * A k j =
      ∑ l, A k (i.2 l) * minor A (i.1, Function.update i.2 l j) := by
  let B := (Matrix.of A).submatrix i.1 i.2
  let y := fun l ↦ A (i.1 l) j
  obtain ⟨w, hw⟩ := span_columns (Matrix.of A) h (u := i.1) (v := i.2) ne j
  have ey : B.mulVec w = y := funext fun l ↦ congrFun hw (i.1 l)
  have cy : B.cramer y = B.det • w := by
    rw [← ey, Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec,
      Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  have replace (l : Fin r) :
      minor A (i.1, Function.update i.2 l j) = (B.det • w) l := by
    rw [← cy, Matrix.cramer_apply]
    apply congrArg Matrix.det
    ext m n
    simp only [B, y, Matrix.updateCol_apply, Matrix.submatrix_apply, Matrix.of_apply,
      Function.update_apply]
    split <;> rfl
  simp_rw [replace]
  change (B.det • (Matrix.of A).col j) k =
    ((Matrix.of A).submatrix id i.2).mulVec (B.det • w) k
  rw [Matrix.mulVec_smul, hw]

end Submersion.Interval.Fractions
