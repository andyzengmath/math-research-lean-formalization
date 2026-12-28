module

public import BanachK.Whitehead
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Topology.UniformSpace.Matrix

/-!
# Norms and topology on matrix rings

Matrices over a normed ring carry the maximal row sum norm, which makes square matrices a normed
ring whose topology is entrywise. This file collects the bounds used later and the continuity of
`whitehead`.
-/

@[expose] public section

namespace BanachK

open Matrix
open scoped Matrix.Norms.Operator NNReal

section Norm

variable {R S : Type*} [NormedRing R] [NormedRing S] {m n : Type*} [Fintype m] [Fintype n]

theorem row_sum_le_norm (M : Matrix m n R) (i : m) : ∑ j, ‖M i j‖ ≤ ‖M‖ := by
  rw [Matrix.linfty_opNorm_def]
  calc ∑ j, ‖M i j‖ = ((∑ j, ‖M i j‖₊ : ℝ≥0) : ℝ) := by rw [NNReal.coe_sum]; rfl
    _ ≤ _ := NNReal.coe_le_coe.2
      (Finset.le_sup (f := fun i ↦ ∑ j, ‖M i j‖₊) (Finset.mem_univ i))

theorem norm_le_of_row_sum_le {M : Matrix m n R} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i, ∑ j, ‖M i j‖ ≤ r) : ‖M‖ ≤ r := by
  rw [Matrix.linfty_opNorm_def]
  lift r to ℝ≥0 using hr
  refine NNReal.coe_le_coe.2 (Finset.sup_le fun i _ ↦ ?_)
  rw [← NNReal.coe_le_coe, NNReal.coe_sum]
  exact h i

/-- Applying a map which does not increase norms to the entries of a matrix does not increase the
norm. -/
theorem norm_matrixMap_le (φ : R → S) (hφ : ∀ x, ‖φ x‖ ≤ ‖x‖) (M : Matrix m n R) :
    ‖M.map φ‖ ≤ ‖M‖ :=
  norm_le_of_row_sum_le (norm_nonneg M) fun i ↦
    (Finset.sum_le_sum fun _ _ ↦ hφ _).trans (row_sum_le_norm M i)

/-- Matrices over a complete normed ring are complete in the maximal row sum norm, which Mathlib
calls the `L∞` operator norm. -/
instance instCompleteSpaceMatrix [CompleteSpace R] :
    @CompleteSpace (Matrix m n R)
      (Matrix.linftyOpNormedAddCommGroup (α := R)).toPseudoMetricSpace.toUniformSpace :=
  inferInstanceAs (@CompleteSpace (Matrix m n R) (Matrix.instUniformSpace m n R))

end Norm

section Topology

variable {m n : Type*}

/-- Applying a map with dense range to the entries of matrices has dense range. -/
theorem denseRange_matrixMap {R S : Type*} [TopologicalSpace S] (f : R → S) (hf : DenseRange f) :
    DenseRange fun M : Matrix m n R ↦ M.map f :=
  DenseRange.piMap fun _ ↦ DenseRange.piMap fun _ ↦ hf

variable [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

theorem continuous_whitehead {R : Type*} [Ring R] [TopologicalSpace R] [IsTopologicalRing R] :
    Continuous fun p : Matrix n m R × Matrix m n R ↦ (whitehead p.1 p.2).val := by
  simp only [whitehead_val]
  fun_prop

theorem continuous_whitehead_inv {R : Type*} [Ring R] [TopologicalSpace R] [IsTopologicalRing R] :
    Continuous fun p : Matrix n m R × Matrix m n R ↦ (whitehead p.1 p.2)⁻¹.val := by
  have h : Continuous fun p : Matrix n m R × Matrix m n R ↦ (-p.1, -p.2) := continuous_neg
  have h' := (continuous_whitehead (m := m) (n := n) (R := R)).comp h
  simpa only [whitehead_inv_val, Function.comp_def] using h'

end Topology

end BanachK
