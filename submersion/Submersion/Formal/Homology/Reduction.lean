module

public import Submersion.Formal.Homology.Division
public import Mathlib.LinearAlgebra.TensorProduct.Quotient

/-!
# Exactness of a resolution after reduction by the base-flat ideal

A cycle modulo I has differential r·y with y an I-multiple.
Both at the augmentation and at higher degrees y is a cycle.
-/

@[expose] public section

noncomputable section

namespace Submersion.Formal.Homology

open Function TensorProduct

variable {R S X Y Z W : Type} [CommRing R] [CommRing S]
  [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
  [AddCommGroup Z] [Module R Z] [AddCommGroup W] [Module R W]
  {I : Ideal R} {φ : R →+* S} {d : X →ₗ[R] Y} {f : Y →ₗ[R] Z} {g : Z →ₗ[R] W}

theorem lift_mod (I : Ideal R) (t : (R ⧸ I) ⊗[R] X) :
    ∃ x : X, 1 ⊗ₜ[R] x = t := by
  obtain ⟨x, e⟩ := (I • (⊤ : Submodule R X)).mkQ_surjective
    (quotTensorEquivQuotSMul X I t)
  exact ⟨x, (quotTensorEquivQuotSMul X I).injective
    ((quotTensorEquivQuotSMul_mk_one_tmul I x).trans e)⟩

theorem reduced_zero (I : Ideal R) (x : X) :
    (1 : R ⧸ I) ⊗ₜ[R] x = 0 ↔ x ∈ I • (⊤ : Submodule R X) := by
  rw [← (quotTensorEquivQuotSMul X I).injective.eq_iff, map_zero,
    quotTensorEquivQuotSMul_mk_one_tmul, Submodule.Quotient.mk_eq_zero]

theorem tensor_complex (h : Exact d f) (M : Type) [AddCommGroup M] [Module R M] :
    (f.lTensor M).comp (d.lTensor M) = 0 := by
  rw [← LinearMap.lTensor_comp, h.linearMap_comp_eq_zero, LinearMap.lTensor_zero]

theorem reduced_exact (h : Common φ I) (e : Exact d f) (e' : Exact f g) (c : Cancel I g) :
    Exact (d.lTensor (R ⧸ I)) (f.lTensor (R ⧸ I)) := by
  refine LinearMap.exact_of_comp_of_mem_range (tensor_complex e _) ?_
  intro t ht
  obtain ⟨x, rfl⟩ := lift_mod I t
  rw [LinearMap.lTensor_tmul, reduced_zero] at ht
  obtain ⟨r, hr, reg, _, y, hy, eq⟩ := multiple h ht
  have zero : r • g y = 0 := by
    rw [← map_smul, ← eq]
    exact LinearMap.congr_fun e'.linearMap_comp_eq_zero x
  obtain ⟨v, hv⟩ := (e' y).mp (c r hr reg y hy zero)
  have cycle : f (x - r • v) = 0 := by rw [map_sub, map_smul, hv, eq, sub_self]
  obtain ⟨w, hw⟩ := (e _).mp cycle
  have van : (1 : R ⧸ I) ⊗ₜ[R] (r • v) = 0 :=
    (reduced_zero I _).mpr (Submodule.smul_mem_smul hr Submodule.mem_top)
  exact ⟨1 ⊗ₜ[R] w, by rw [LinearMap.lTensor_tmul, hw, tmul_sub, van, sub_zero]⟩

end Submersion.Formal.Homology
