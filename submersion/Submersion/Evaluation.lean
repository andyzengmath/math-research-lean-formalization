module

public import Submersion.Euclidean

/-!
# Evaluation of smooth families in an algebraic tensor product

The evaluation at each fixed fiber point splits the unit on every module.
Even the collection of all evaluations can kill a nonzero element, as in §7.2
of the higher-dimensional paper.
-/

@[expose] public section

noncomputable section

open Module TensorProduct
open scoped ContDiff

namespace Submersion

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Evaluation on the slice of constant fiber coordinate. -/
def slice (y : F) : Smooth (E × F) →+* Smooth E :=
  pull (fun x ↦ (x, y)) (contDiff_id.prodMk contDiff_const)

section

variable (E F)

local instance : Algebra (Smooth E) (Smooth (E × F)) := (projection E F).toAlgebra

/-- Evaluation preserves the action by pullbacks from the base. -/
def sliceLinear (y : F) : Smooth (E × F) →ₗ[Smooth E] Smooth E where
  toFun := slice y
  map_add' := map_add _
  map_smul' _ _ := rfl

variable (M : Type) [AddCommGroup M] [Module (Smooth E) M]

def evaluate (y : F) : M ⊗[Smooth E] Smooth (E × F) →ₗ[Smooth E] M :=
  (TensorProduct.rid (Smooth E) M).toLinearMap.comp ((sliceLinear E F y).lTensor M)

theorem evaluate_tmul (y : F) (m : M) (b : Smooth (E × F)) :
    evaluate E F M y (m ⊗ₜ b) = slice y b • m := rfl

theorem unit_split (y : F) (m : M) : evaluate E F M y (m ⊗ₜ 1) = m := by
  rw [evaluate_tmul, map_one, one_smul]

/-- One nonzero tensor in a finitely generated ideal vanishes in every fiber. -/
theorem evaluation_kernel [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (base : 2 ≤ finrank ℝ E) (fiber : 1 ≤ finrank ℝ F) :
    ∃ (a : Fin 2 → Smooth E) (τ : (rowIdeal a) ⊗[Smooth E] Smooth (E × F)),
      τ ≠ 0 ∧ ∀ y : F, evaluate E F (rowIdeal a) y τ = 0 := by
  obtain ⟨a, b, ne, zero⟩ := (projection_obstruction base fiber).1.tensor
  refine ⟨a, rowTensor _ a b, ne, fun y ↦ ?_⟩
  rw [multiply_rowTensor] at zero
  apply (rowIdeal a).injective_subtype
  rw [map_zero]
  unfold rowTensor
  rw [map_sum, map_sum]
  have h := congrArg (slice y) zero
  rw [map_sum, map_zero] at h
  rw [← h]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [evaluate_tmul, map_smul, map_mul, smul_eq_mul, mul_comm]
  rfl

end
end Submersion
