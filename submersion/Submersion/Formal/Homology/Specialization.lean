module

public import Submersion.Formal.Homology.BaseChange
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-!
# Kernel of reduction on the tensor with the joint ring

Right exactness gives a sum of tensors with first entries in
the extended ideal. Every such tensor belongs to the corresponding
ideal multiple of the full tensor product.
-/

@[expose] public section

noncomputable section

namespace Submersion.Formal.Homology

open Function TensorProduct

variable {R S X Y : Type} [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y] {I : Ideal R}

def reduction (I : Ideal R) (S : Type) [CommRing S] [Algebra R S] :
    S →ₗ[R] fiber I S := (Ideal.Quotient.mkₐ R (I.map (algebraMap R S))).toLinearMap

theorem reduce_surjective (I : Ideal R) (S : Type) [CommRing S] [Algebra R S]
    (M : Type) [AddCommGroup M] [Module R M] :
    Surjective ((reduction I S).rTensor M) :=
  LinearMap.rTensor_surjective _ Ideal.Quotient.mk_surjective

theorem reduce_diff (I : Ideal R) (S : Type) [CommRing S] [Algebra R S]
    (d : X →ₗ[R] Y) (t : S ⊗[R] X) :
    d.lTensor (fiber I S) ((reduction I S).rTensor X t) =
      (reduction I S).rTensor Y (d.lTensor S t) := by
  rw [← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor, ← LinearMap.comp_apply,
    LinearMap.rTensor_comp_lTensor]

theorem reduce_kernel (h : Common (algebraMap R S) I) {t : S ⊗[R] X}
    (zero : (reduction I S).rTensor X t = 0) :
    t ∈ I • (⊤ : Submodule R (S ⊗[R] X)) := by
  let π := reduction I S
  have onto : Surjective π := Ideal.Quotient.mk_surjective
  obtain ⟨u, rfl⟩ := (rTensor_exact X
    (LinearMap.exact_subtype_ker_map π) onto t).mp zero
  clear zero
  induction u using TensorProduct.inductionOn with
  | tmul x y =>
    have mem : x.val ∈ I • (⊤ : Submodule R S) := by
      rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_mem]
      exact Ideal.Quotient.eq_zero_iff_mem.mp x.property
    obtain ⟨r, hr, _, _, z, _, eq⟩ := multiple h mem
    change x.val ⊗ₜ[R] y ∈ _
    rw [eq, ← smul_tmul']
    exact Submodule.smul_mem_smul hr Submodule.mem_top
  | add u v p q =>
    rw [map_add]
    exact Submodule.add_mem _ p q

theorem regular_tensor [Module.Flat R X] {r : R} (reg : IsRegular (algebraMap R S r)) :
    IsSMulRegular (S ⊗[R] X) r := by
  have inj : Injective (r • (LinearMap.id : S →ₗ[R] S)) := by
    intro u v eq
    apply reg.left
    change algebraMap R S r * u = algebraMap R S r * v
    rw [← Algebra.smul_def, ← Algebra.smul_def]
    exact eq
  have eq := Module.Flat.rTensor_preserves_injective_linearMap (M := X) _ inj
  rw [LinearMap.rTensor_smul, LinearMap.rTensor_id] at eq
  exact eq

end Submersion.Formal.Homology
