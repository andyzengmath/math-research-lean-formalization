module

public import GlobalResolutions.CETensorWeight

@[expose] public section

/-!
# Koszul signs on the real tensor square of suspended words

The graded swap and tensor evaluation use the product of the two input
weights. The crossing sign of a cut belongs to the unshuffle itself.
-/

open scoped TensorProduct

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable {M : Type*} [AddCommGroup M] [Module ℝ M] (γ : Balanced.Grading M)

/-- Multiply each bidegree by its Koszul sign. -/
def signTensorOfGrading : Module.End ℝ (M ⊗[ℝ] M) :=
  TensorProduct.lift (γ.liftPieces fun p =>
    (γ.liftPieces fun q => koszul (p * q) • (TensorProduct.mk ℝ M M).flip).flip)

theorem signTensorOfGrading_tmul {p q : ℤ} {x y : M}
    (hx : x ∈ γ.part p) (hy : y ∈ γ.part q) :
    signTensorOfGrading γ (x ⊗ₜ[ℝ] y) = koszul (p * q) • (x ⊗ₜ[ℝ] y) := by
  rw [signTensorOfGrading, TensorProduct.lift.tmul, γ.liftPieces_of_mem _ hx,
    LinearMap.flip_apply, γ.liftPieces_of_mem _ hy]
  rfl

variable (G : ℕ → Type*) [∀ i, AddCommGroup (G i)] [∀ i, Module ℝ (G i)]

def signTensor : Module.End ℝ (Split ℝ G ⊗[ℝ] Split ℝ G) :=
  signTensorOfGrading (grading ℝ G).grade

theorem signTensor_tmul {p q : ℤ} {x y : Split ℝ G}
    (hx : Homogeneous ℝ G p x) (hy : Homogeneous ℝ G q y) :
    signTensor G (x ⊗ₜ[ℝ] y) = koszul (p * q) • (x ⊗ₜ[ℝ] y) :=
  signTensorOfGrading_tmul (grading ℝ G).grade
    ((mem_grading ℝ G).mpr hx) ((mem_grading ℝ G).mpr hy)

def gradedSwap : Module.End ℝ (Split ℝ G ⊗[ℝ] Split ℝ G) :=
  (TensorProduct.comm ℝ _ _).toLinearMap.comp (signTensor G)

theorem gradedSwap_tmul {p q : ℤ} {x y : Split ℝ G}
    (hx : Homogeneous ℝ G p x) (hy : Homogeneous ℝ G q y) :
    gradedSwap G (x ⊗ₜ[ℝ] y) = koszul (p * q) • (y ⊗ₜ[ℝ] x) := by
  rw [gradedSwap, LinearMap.comp_apply, signTensor_tmul G hx hy, map_zsmul]
  rfl

theorem gradedSwap_involutive : Function.Involutive (gradedSwap G) := by
  intro t
  induction t using gradedTensor_induction with
  | add u v hu hv => rw [map_add, map_add, hu, hv]
  | tmul p q x y hx hy =>
    rw [gradedSwap_tmul G hx hy, map_zsmul, gradedSwap_tmul G hy hx, mul_comm q p,
      TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_smul, koszul_sq, one_smul]

end GlobalResolutions.Kernel.CE
