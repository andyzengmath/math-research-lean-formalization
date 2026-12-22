module

public import Submersion.Factorization.GramJets.Residual
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# A positive pivot lowers rank by exactly one

The residual columns lie in the original column span and vanish in the
pivot coordinate. The single pivot column recovers the entire span.
-/

@[expose] public section

noncomputable section

namespace Submersion.Factorization.GramJets

open Module Set Submersion.Interval

abbrev rank {p : ℕ} (A : Mat p p) := (Matrix.of A).rank

variable {p : ℕ} {A : Mat p p} {k : Fin p}

def space (A : Mat p p) := Submodule.span ℝ (range (Matrix.of A).col)

theorem dimension (A : Mat p p) : finrank ℝ (space A) = rank A :=
  Matrix.finrank_span_range_col _

theorem column_mem (A : Mat p p) (i : Fin p) : (Matrix.of A).col i ∈ space A :=
  Submodule.subset_span (mem_range_self _)

theorem zero_of_rank_zero (h : rank A = 0) : A = 0 := by
  have e : space A = ⊥ := Submodule.finrank_eq_zero.mp ((dimension A).trans h)
  funext i j
  have v := column_mem A j
  rw [e, Submodule.mem_bot] at v
  exact congrFun v i

theorem residual_column (h : 0 < A k k) (j) :
    (Matrix.of (residual A k)).col j = (Matrix.of A).col j -
      ratio A k j • (Matrix.of A).col k := by
  funext i
  simp only [Matrix.col_apply, Matrix.of_apply, residual, weight_product h, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, mul_comm]

theorem coordinate_zero (ps : PSD A) (h : 0 < A k k) {v : Fin p → ℝ}
    (hv : v ∈ space (residual A k)) : v k = 0 := by
  obtain ⟨u, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hv
  rw [Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro j _
  have e : residual A k k j = 0 := by
    rw [residual, weight_product h, ratio, mul_div_cancel₀ _ h.ne', symmetric ps, sub_self]
  simp only [Pi.smul_apply, Matrix.col_apply, Matrix.of_apply, e, smul_zero]

theorem rank_drop (ps : PSD A) (h : 0 < A k k) : rank (residual A k) + 1 = rank A := by
  let u := (Matrix.of A).col k
  have ne : u ≠ 0 := fun e ↦ h.ne' (congrFun e k)
  have lt : space (residual A k) < space A := by
    constructor
    · apply Submodule.span_le.mpr
      rintro _ ⟨j, rfl⟩
      rw [residual_column h]
      exact (space A).sub_mem (column_mem _ _) ((space A).smul_mem _ (column_mem _ _))
    exact fun le ↦ h.ne' (coordinate_zero (v := u) ps h (le (column_mem A k)))
  have le : space A ≤ space (residual A k) ⊔ ℝ ∙ u := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    exact Submodule.mem_sup.mpr ⟨_, column_mem _ j, _,
      Submodule.mem_span_singleton.mpr ⟨ratio A k j, rfl⟩,
      by rw [residual_column h]; exact sub_add_cancel _ _⟩
  have dim := Submodule.finrank_sup_add_finrank_inf_eq (space (residual A k)) (ℝ ∙ u)
  rw [finrank_span_singleton ne] at dim
  rw [← dimension, ← dimension A]
  have := Submodule.finrank_mono le
  have := Submodule.finrank_lt_finrank_of_lt lt
  omega

theorem pivot_exists (ps : PSD A) (rk : 0 < rank A) :
    ∃ k, 0 < A k k ∧ ∀ i, |A i k| < 2 * A k k := by
  have nz : ∃ i, 0 < A i i := by
    by_contra! no
    have z : Matrix.of A = 0 := by
      ext i j
      exact zero_column ps j ((no j).antisymm ps.diag_nonneg) i
    simp [rank, z] at rk
  obtain ⟨j, pj⟩ := nz
  obtain ⟨k, _, high⟩ := Finset.exists_max_image Finset.univ
    (fun i ↦ A i i) ⟨j, Finset.mem_univ _⟩
  have h := pj.trans_le (high j (Finset.mem_univ _))
  refine ⟨k, h, fun i ↦ ?_⟩
  have s : 0 ≤ residual A k i i := (residual_positive ps h).diag_nonneg
  rw [residual, weight_product h, ratio, ← mul_div_assoc, sub_nonneg, div_le_iff₀ h] at s
  have l := s.trans (mul_le_mul_of_nonneg_right (high i (Finset.mem_univ _)) h.le)
  nlinarith [sq_abs (A i k)]

end Submersion.Factorization.GramJets
