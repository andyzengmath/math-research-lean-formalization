module

public import GlobalResolutions.CECoderivationSwap
public import GlobalResolutions.CECoassociative

@[expose] public section

/-!
# Coproduct of the unshuffle extension

On a pure tensor, insert the component into the left output of the
second cut. Coassociativity turns the result into the action of the
lift on the first output of the original cut.
-/

open scoped TensorProduct DirectSum

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable (G : ℕ → Type*) [∀ i, AddCommGroup (G i)] [∀ i, Module ℝ (G i)]

variable (F : Split ℝ G →ₗ[ℝ] (⨁ i, G i))

private theorem insertComponent_assoc (x : Split ℝ G) (t : Split ℝ G ⊗[ℝ] Split ℝ G) :
    (insertComponent G F).rTensor (Split ℝ G)
        ((TensorProduct.assoc ℝ _ _ _).symm (x ⊗ₜ[ℝ] t)) =
      (LinearMap.mul ℝ (Split ℝ G) (linearPart ℝ G (F x))).rTensor (Split ℝ G) t := by
  induction t using TensorProduct.inductionOn with
  | tmul y z =>
    rw [TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul, insertComponent_tmul,
      LinearMap.rTensor_tmul, LinearMap.mul_apply']
  | add u v hu hv => rw [TensorProduct.tmul_add, map_add, map_add, hu, hv, map_add]

private theorem coproduct_insertComponent (t : Split ℝ G ⊗[ℝ] Split ℝ G) :
    coproduct G (insertComponent G F t) =
      let u := (insertComponent G F).rTensor (Split ℝ G)
        ((TensorProduct.assoc ℝ _ _ _).symm ((coproduct G).lTensor (Split ℝ G) t))
      u + gradedSwap G u := by
  induction t using TensorProduct.inductionOn with
  | tmul x y =>
    dsimp only
    rw [insertComponent_tmul, coproduct_linearPart_mul, LinearMap.lTensor_tmul,
      insertComponent_assoc]
  | add u v hu hv =>
    dsimp only at hu hv ⊢
    simp only [map_add, hu, hv]
    exact add_add_add_comm _ _ _ _

theorem coproduct_coderivationLift (z : Split ℝ G) :
    coproduct G (coderivationLift G F z) =
      (coderivationLift G F).rTensor (Split ℝ G) (coproduct G z) +
        gradedSwap G ((coderivationLift G F).rTensor (Split ℝ G) (coproduct G z)) := by
  rw [coderivationLift, LinearMap.comp_apply, coproduct_insertComponent,
    ← coproduct_coassoc, LinearEquiv.symm_apply_apply, LinearMap.rTensor_comp_apply]

end GlobalResolutions.Kernel.CE
