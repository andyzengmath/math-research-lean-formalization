module

public import Submersion.Interval.Image
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Positive semidefinite Schur reduction

The polynomial complement is the ordinary Schur complement multiplied
by the pivot. At a zero diagonal entry positivity kills the entire
column, so the multiplied complement is again positive semidefinite.
-/

@[expose] public section

noncomputable section

namespace Submersion.Factorization.GramJets

open Submersion.Interval

variable {p : ℕ} {A : Mat p p} {M : Mat (p+1) (p+1)}

abbrev PSD (A : Mat p p) := (Matrix.of A).PosSemidef

theorem symmetric (h : PSD A) (i j) : A j i = A i j := by
  simpa using h.isHermitian.apply i j

theorem zero_column (h : PSD A) (i : Fin p) (z : A i i = 0) (j : Fin p) :
    A j i = 0 := by
  let v : Fin p → ℝ := Pi.single i 1
  have e : (Matrix.of A).mulVec v = 0 := by
    apply h.dotProduct_mulVec_zero_iff.mp
    rw [star_trivial, Matrix.mulVec_single_one, single_dotProduct, Matrix.col_apply,
      Matrix.of_apply, z, mul_zero]
  rw [Matrix.mulVec_single_one] at e
  exact congrFun e j

def schur (M : Mat (p+1) (p+1)) : Mat p p :=
  fun i j ↦ M 0 0 * M i.succ j.succ - M i.succ 0 * M j.succ 0

theorem schur_positive (h : PSD M) : PSD (schur M) := by
  by_cases zero : M 0 0 = 0
  · have eq : Matrix.of (schur M) = 0 := by
      ext i j
      simp [schur, zero, zero_column h 0 zero]
    rw [PSD, eq]
    exact Matrix.PosSemidef.zero
  have pos : 0 < M 0 0 := lt_of_le_of_ne h.diag_nonneg (Ne.symm zero)
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · apply Matrix.IsHermitian.ext
    intro i j
    simp only [Matrix.of_apply, star_trivial, schur]
    rw [symmetric h i.succ j.succ, mul_comm (M j.succ 0)]
  intro v
  let s := ∑ j, M j.succ 0 * v j
  let y : Fin (p+1) → ℝ := Fin.cons (-s / M 0 0) v
  have a (i) : (Matrix.of M).mulVec y i =
      M i 0 * (-s / M 0 0) + ∑ j : Fin p, M i j.succ * v j := by
    simp only [Matrix.mulVec, Matrix.of_apply, dotProduct, y, Fin.sum_univ_succ,
      Fin.cons_zero, Fin.cons_succ]
  have b : (Matrix.of M).mulVec y 0 = 0 := by
    rw [a, mul_div_cancel₀ _ zero]
    have e : ∑ j : Fin p, M 0 j.succ * v j = s := by
      exact Finset.sum_congr rfl fun j _ ↦ by rw [symmetric h j.succ 0]
    rw [e, neg_add_cancel]
  have c (i : Fin p) :
      (Matrix.of (schur M)).mulVec v i = M 0 0 * (Matrix.of M).mulVec y i.succ := by
    rw [a, mul_add, mul_left_comm (M 0 0) (M i.succ 0), mul_div_cancel₀ _ zero]
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, schur, sub_mul,
      Finset.sum_sub_distrib, mul_assoc, mul_neg, s, Finset.mul_sum]
    ring
  have t := h.dotProduct_mulVec_nonneg y
  rw [star_trivial, dotProduct, Fin.sum_univ_succ, b, mul_zero, zero_add] at t
  simp only [y, Fin.cons_succ] at t
  rw [star_trivial, dotProduct]
  simp_rw [c, mul_left_comm (v _) (M 0 0), ← Finset.mul_sum]
  exact mul_nonneg pos.le t

end Submersion.Factorization.GramJets
