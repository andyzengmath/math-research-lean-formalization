module

public import Mathlib.LinearAlgebra.Contraction

@[expose] public section

/-!
# Tensors and evaluations on the dual

For a finite projective source module, evaluation on the dual recovers
the tensor with an arbitrary coefficient module. The identification is
natural in both modules.
-/

open TensorProduct

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable {A M N : Type*} [CommRing A]
    [AddCommGroup M] [Module A M] [Module.Finite A M] [Module.Projective A M]
    [AddCommGroup N] [Module A N]

variable (A M N) in
def tensorPair : M ⊗[A] N ≃ₗ[A] ((M →ₗ[A] A) →ₗ[A] N) :=
  (TensorProduct.congr (Module.evalEquiv A M) (LinearEquiv.refl A N)).trans
    (dualTensorHomEquiv A (Module.Dual A M) N)

theorem tensorPair_tmul (x : M) (y : N) (l : M →ₗ[A] A) :
    tensorPair A M N (x ⊗ₜ[A] y) l = l x • y := rfl

variable {P Q : Type*}
    [AddCommGroup P] [Module A P] [Module.Finite A P] [Module.Projective A P]
    [AddCommGroup Q] [Module A Q]

private theorem tensorPair_map_both (f : M →ₗ[A] P) (g : N →ₗ[A] Q)
    (t : M ⊗[A] N) (l : P →ₗ[A] A) :
    tensorPair A P Q (TensorProduct.map f g t) l =
      g (tensorPair A M N t (l.comp f)) := by
  induction t using TensorProduct.inductionOn with
  | tmul x y =>
    rw [TensorProduct.map_tmul, tensorPair_tmul, tensorPair_tmul, LinearMap.comp_apply, map_smul]
  | add u v hu hv =>
    simp only [map_add, LinearMap.add_apply, hu, hv]

theorem tensorPair_map (g : N →ₗ[A] Q) (t : M ⊗[A] N) (l : M →ₗ[A] A) :
    tensorPair A M Q (TensorProduct.map LinearMap.id g t) l = g (tensorPair A M N t l) :=
  tensorPair_map_both LinearMap.id g t l

theorem tensorPair_map_left (f : M →ₗ[A] P) (t : M ⊗[A] N) (l : P →ₗ[A] A) :
    tensorPair A P N (TensorProduct.map f LinearMap.id t) l = tensorPair A M N t (l.comp f) :=
  tensorPair_map_both f LinearMap.id t l

end GlobalResolutions.Kernel.CE
