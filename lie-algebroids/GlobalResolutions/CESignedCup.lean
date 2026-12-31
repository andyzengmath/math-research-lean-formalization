module

public import GlobalResolutions.CESignedEvaluation
public import GlobalResolutions.CEGradedCocomm

@[expose] public section

/-!
# Signed convolution with a bilinear coefficient operation
-/

open scoped TensorProduct DirectSum

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable (G : ℕ → Type*) [∀ i, AddCommGroup (G i)] [∀ i, Module ℝ (G i)]

variable {E F H : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    [AddCommGroup H] [Module ℝ H]

variable (μ : E →ₗ[ℝ] F →ₗ[ℝ] H) (f : Split ℝ G →ₗ[ℝ] E) (g : Split ℝ G →ₗ[ℝ] F)

/-- The tensor evaluation sign is independent of the coefficient operation. -/
def signedCup : Split ℝ G →ₗ[ℝ] H :=
  ((TensorProduct.lift μ).comp ((TensorProduct.map f g).comp (signTensor G))).comp (coproduct G)

section

variable {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
    (u : Y →ₗ[ℝ] E) (v : X →ₗ[ℝ] F)

/-- Exchange the inputs before evaluating. The coefficient operation
still takes its arguments in the displayed order. -/
def reversedEval : X ⊗[ℝ] Y →ₗ[ℝ] H :=
  (TensorProduct.lift μ.flip).comp (TensorProduct.map v u)

theorem reversedEval_tmul (x : X) (y : Y) :
    reversedEval μ u v (x ⊗ₜ[ℝ] y) = μ (u y) (v x) := by
  rw [reversedEval, LinearMap.comp_apply, TensorProduct.map_tmul, TensorProduct.lift.tmul,
    LinearMap.flip_apply]

end

/-- On the unshuffle coproduct the Koszul evaluation sign has precisely
the effect of an ordinary exchange of the factors. -/
theorem signedCup_apply (z : Split ℝ G) :
    signedCup G μ f g z = reversedEval μ f g (coproduct G z) := by
  rw [signedCup, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply]
  conv_rhs => rw [← gradedSwap_coproduct G z, gradedSwap, LinearMap.comp_apply]
  generalize signTensor G (coproduct G z) = t
  induction t using TensorProduct.inductionOn with
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul x y =>
    rw [LinearEquiv.coe_toLinearMap, TensorProduct.comm_tmul, reversedEval_tmul,
      TensorProduct.map_tmul, TensorProduct.lift.tmul]

variable (A : Type*) [Ring A] [Algebra ℝ A]

theorem signedCup_mul (u v : Split ℝ G →ₗ[ℝ] A) :
    signedCup G (LinearMap.mul ℝ A) u v = signedConvolution A G u v := rfl

end GlobalResolutions.Kernel.CE
