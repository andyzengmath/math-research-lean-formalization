module

public import GlobalResolutions.CESignedCup
public import GlobalResolutions.CECoassociative

@[expose] public section

/-!
# Iteration of the signed bilinear convolution
-/

open scoped TensorProduct DirectSum

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable (G : ℕ → Type*) [∀ i, AddCommGroup (G i)] [∀ i, Module ℝ (G i)]

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
variable {E F H : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    [AddCommGroup H] [Module ℝ H]

/-- Expand a second convolution on the right input of the outer operation. -/
theorem signedCup_right_nested (μ : E →ₗ[ℝ] F →ₗ[ℝ] H) (ν : V →ₗ[ℝ] H →ₗ[ℝ] W)
    (f : Split ℝ G →ₗ[ℝ] V) (g : Split ℝ G →ₗ[ℝ] E) (h : Split ℝ G →ₗ[ℝ] F)
    (z : Split ℝ G) :
    signedCup G ν f (signedCup G μ g h) z =
      reversedEval ν f (reversedEval μ g h)
        ((coproduct G).rTensor (Split ℝ G) (coproduct G z)) := by
  rw [signedCup_apply]
  induction coproduct G z using TensorProduct.inductionOn with
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul x y => rw [LinearMap.rTensor_tmul, reversedEval_tmul, reversedEval_tmul,
      signedCup_apply]

/-- Expand a second convolution on the left input of the outer operation. -/
theorem signedCup_left_nested (μ : E →ₗ[ℝ] F →ₗ[ℝ] H) (ν : H →ₗ[ℝ] V →ₗ[ℝ] W)
    (f : Split ℝ G →ₗ[ℝ] E) (g : Split ℝ G →ₗ[ℝ] F) (h : Split ℝ G →ₗ[ℝ] V)
    (z : Split ℝ G) :
    signedCup G ν (signedCup G μ f g) h z =
      reversedEval ν (reversedEval μ f g) h
        ((coproduct G).lTensor (Split ℝ G) (coproduct G z)) := by
  rw [signedCup_apply]
  induction coproduct G z using TensorProduct.inductionOn with
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul x y => rw [LinearMap.lTensor_tmul, reversedEval_tmul, reversedEval_tmul,
      signedCup_apply]

end GlobalResolutions.Kernel.CE
