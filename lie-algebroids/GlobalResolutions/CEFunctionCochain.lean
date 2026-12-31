module

public import GlobalResolutions.CESignedCup
public import GlobalResolutions.CECochainDegree
public import GlobalResolutions.CECounit
public import GlobalResolutions.CEPairingWeight
import Mathlib.LinearAlgebra.TensorProduct.Associator

@[expose] public section

/-!
# Coefficients and evaluation at the counit
-/

open scoped TensorProduct DirectSum

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable (G : ℕ → Type*) [∀ i, AddCommGroup (G i)] [∀ i, Module ℝ (G i)]

variable {E F H : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    [AddCommGroup H] [Module ℝ H]

/-- A coefficient, viewed as a cochain by the counit of the suspension. -/
def functionCochain (a : F) : Split ℝ G →ₗ[ℝ] F :=
  (constantTerm ℝ G).toLinearMap.smulRight a

theorem functionCochain_apply (a : F) (z : Split ℝ G) :
    functionCochain G a z = constantTerm ℝ G z • a := rfl

theorem functionCochain_degree (a : F) : CochainDegree G 0 (functionCochain G a) := by
  intro d z hz h
  rw [functionCochain_apply, Homogeneous.constantTerm_eq_zero ℝ G hz h.symm, zero_smul]

theorem signedCup_function (μ : E →ₗ[ℝ] F →ₗ[ℝ] H) (f : Split ℝ G →ₗ[ℝ] E)
    (a : F) (z : Split ℝ G) :
    signedCup G μ f (functionCochain G a) z = μ (f z) a := by
  have he (t : Split ℝ G ⊗[ℝ] Split ℝ G) :
      reversedEval μ f (functionCochain G a) t =
        μ (f (TensorProduct.lid ℝ (Split ℝ G)
          ((constantTerm ℝ G).toLinearMap.rTensor (Split ℝ G) t))) a := by
    induction t using TensorProduct.inductionOn with
    | add u v hu hv => simp only [map_add, hu, hv, LinearMap.add_apply]
    | tmul x y =>
      rw [reversedEval_tmul, functionCochain_apply, LinearMap.rTensor_tmul,
        AlgHom.toLinearMap_apply, TensorProduct.lid_tmul, map_smul, map_smul, map_smul,
        LinearMap.smul_apply]
  rw [signedCup_apply, he, rTensor_constantTerm_coproduct, TensorProduct.lid_tmul, one_smul]

end GlobalResolutions.Kernel.CE
