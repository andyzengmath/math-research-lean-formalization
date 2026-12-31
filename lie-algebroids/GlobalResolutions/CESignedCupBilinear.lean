module

public import GlobalResolutions.CESignedCup

@[expose] public section

/-!
# Linearity in both cochains
-/

open scoped TensorProduct DirectSum

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable (G : ℕ → Type*) [∀ i, AddCommGroup (G i)] [∀ i, Module ℝ (G i)]

variable {E F H : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    [AddCommGroup H] [Module ℝ H]

variable (μ : E →ₗ[ℝ] F →ₗ[ℝ] H)

/-- The signed convolution is bilinear, including on cochains with
unbounded support in the weights. -/
def cupBilinear : (Split ℝ G →ₗ[ℝ] E) →ₗ[ℝ] (Split ℝ G →ₗ[ℝ] F) →ₗ[ℝ] Split ℝ G →ₗ[ℝ] H :=
  (TensorProduct.mapBilinear (RingHom.id ℝ) (Split ℝ G) (Split ℝ G) E F).compr₂
    ((LinearMap.lcomp ℝ H ((signTensor G).comp (coproduct G))).comp
      (LinearMap.llcomp ℝ _ _ _ (TensorProduct.lift μ)))

theorem cupBilinear_apply (f : Split ℝ G →ₗ[ℝ] E) (g : Split ℝ G →ₗ[ℝ] F) :
    cupBilinear G μ f g = signedCup G μ f g := rfl

end GlobalResolutions.Kernel.CE
