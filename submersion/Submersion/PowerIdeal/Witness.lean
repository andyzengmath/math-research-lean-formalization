module

public import Submersion.PowerIdeal.Interpolation
public import Submersion.Tor

/-!
# The tensor and Tor witnesses for the specified power ideal

The remaining algebraic input for this model is precisely the local
generator lower bound. The image of the same tensor is zero under all
fiber evaluations.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.PowerIdeal

open TensorProduct

local instance : Algebra Ring (Smooth (Space × ℝ)) := (projection Space ℝ).toAlgebra

theorem witness_of_lower (lower : ∀ n, Lower n) :
    ∃ b : Fin 4 → Smooth (Space × ℝ), rowTensor (projection Space ℝ) row b ≠ 0 ∧
      multiply (projection Space ℝ) ideal (rowTensor (projection Space ℝ) row b) = 0 ∧
      ∀ y : ℝ, evaluate Space ℝ ideal y (rowTensor (projection Space ℝ) row b) = 0 := by
  obtain ⟨u, h, _⟩ := unbounded_of_lower lower
  have rel := family_relation u h
  refine ⟨family u, mt (rowTensor_eq_zero_iff _ _ _).mp (family_obstructed u h),
    (multiply_rowTensor _ _ _).trans rel, ?_⟩
  intro y
  apply ideal.injective_subtype
  rw [map_zero]
  unfold ideal rowTensor
  rw [map_sum, map_sum]
  have e := congrArg (slice y) rel
  rw [map_sum, map_zero] at e
  rw [← e]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [evaluate_tmul, map_smul, map_mul, smul_eq_mul, mul_comm]
  rfl

theorem tor_of_lower (lower : ∀ n, Lower n) :
    Nontrivial (quotientTor (projection Space ℝ) ideal) := by
  obtain ⟨b, nz, zero, _⟩ := witness_of_lower lower
  rw [← not_subsingleton_iff_nontrivial, ← ModuleCat.isZero_iff_subsingleton]
  intro h
  apply nz
  apply tensor_injective_of_tor_zero ideal (Smooth (Space × ℝ)) h
  apply (TensorProduct.lid Ring (Smooth (Space × ℝ))).injective
  unfold ideal
  rw [map_zero, map_zero]
  exact zero

end Submersion.PowerIdeal
