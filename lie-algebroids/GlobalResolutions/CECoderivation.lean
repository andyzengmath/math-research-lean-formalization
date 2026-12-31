module

public import GlobalResolutions.CECogenerators
public import GlobalResolutions.CECoproduct

@[expose] public section

/-!
# The signed coderivation law on the real suspension
-/

open scoped TensorProduct DirectSum

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable (G : ℕ → Type*) [∀ i, AddCommGroup (G i)] [∀ i, Module ℝ (G i)]

/-- A real linear map of degree `a` for the suspended weights. -/
def HasWeightShift (a : ℤ) (D : Module.End ℝ (Split ℝ G)) : Prop :=
  ∀ ⦃d : ℤ⦄ ⦃z : Split ℝ G⦄, Homogeneous ℝ G d z → Homogeneous ℝ G (d + a) (D z)

/-- The two terms in the coderivation law, with the sign on the left input. -/
def coderivationTensor (a : ℤ) (D : Module.End ℝ (Split ℝ G)) :
    Module.End ℝ (Split ℝ G ⊗[ℝ] Split ℝ G) :=
  D.rTensor (Split ℝ G) + TensorProduct.map (weightSign G a) D

theorem coderivationTensor_tmul (a : ℤ) (D : Module.End ℝ (Split ℝ G))
    (x y : Split ℝ G) :
    coderivationTensor G a D (x ⊗ₜ[ℝ] y) =
      D x ⊗ₜ[ℝ] y + weightSign G a x ⊗ₜ[ℝ] D y := by
  rw [coderivationTensor, LinearMap.add_apply, LinearMap.rTensor_tmul, TensorProduct.map_tmul]

/-- The tensor identity by itself. Degree and the value on the empty word
are separate conditions. -/
def CoderivationLaw (a : ℤ) (D : Module.End ℝ (Split ℝ G)) : Prop :=
  ∀ z, coproduct G (D z) = coderivationTensor G a D (coproduct G z)

/-- Replace the first factor by its component and multiply on the left. -/
def insertComponent (F : Split ℝ G →ₗ[ℝ] (⨁ i, G i)) :
    (Split ℝ G ⊗[ℝ] Split ℝ G) →ₗ[ℝ] Split ℝ G :=
  (LinearMap.mul' ℝ (Split ℝ G)).comp (((linearPart ℝ G).comp F).rTensor (Split ℝ G))

theorem insertComponent_tmul (F : Split ℝ G →ₗ[ℝ] (⨁ i, G i))
    (x y : Split ℝ G) :
    insertComponent G F (x ⊗ₜ[ℝ] y) = linearPart ℝ G (F x) * y := by
  rw [insertComponent, LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearMap.comp_apply,
    LinearMap.mul'_apply]

/-- Extend the cogenerator component by summing over all ordered cuts. -/
def coderivationLift (F : Split ℝ G →ₗ[ℝ] (⨁ i, G i)) : Module.End ℝ (Split ℝ G) :=
  (insertComponent G F).comp (coproduct G)

theorem coderivationLift_one (F : Split ℝ G →ₗ[ℝ] (⨁ i, G i)) :
    coderivationLift G F 1 = linearPart ℝ G (F 1) := by
  rw [coderivationLift, LinearMap.comp_apply, coproduct_one, insertComponent_tmul, mul_one]

end GlobalResolutions.Kernel.CE
