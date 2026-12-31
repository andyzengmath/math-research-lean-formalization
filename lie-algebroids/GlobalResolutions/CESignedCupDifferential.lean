module

public import GlobalResolutions.CESignedCup
public import GlobalResolutions.CECochainPrecomposition
public import GlobalResolutions.CECoproductSigns

@[expose] public section

/-!
# The signed product rule for precomposition
-/

open scoped TensorProduct DirectSum

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable (G : ℕ → Type*) [∀ i, AddCommGroup (G i)] [∀ i, Module ℝ (G i)]

variable {E F H : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    [AddCommGroup H] [Module ℝ H]

variable {G} {b : Module.End ℝ (Split ℝ G)}

/-- After the exchange of the tensor factors, the sign in the second
coderivation term cancels one of the two input signs. -/
theorem CoderivationLaw.preDifferential_cup (hb : CoderivationLaw G (-1) b)
    (μ : E →ₗ[ℝ] F →ₗ[ℝ] H) (f : Split ℝ G →ₗ[ℝ] E) (g : Split ℝ G →ₗ[ℝ] F) :
    preDifferential G b (signedCup G μ f g) =
      signedCup G μ (preDifferential G b f) g +
      signedCup G μ (f.comp (weightSign G (-1))) (preDifferential G b g) := by
  apply LinearMap.ext
  intro z
  rw [preDifferential_apply, LinearMap.add_apply, signedCup_apply, signedCup_apply,
    signedCup_apply, hb, coproduct_weightSign]
  induction coproduct G z using TensorProduct.inductionOn with
  | add u v hu hv => rw [map_add, map_add, map_add, map_add, map_add, hu, hv, add_add_add_comm]
  | tmul x y =>
    rw [TensorProduct.map_tmul, coderivationTensor_tmul, weightSign_neg_one_twice, map_add,
      reversedEval_tmul, reversedEval_tmul, reversedEval_tmul, reversedEval_tmul,
      preDifferential_apply, preDifferential_apply, LinearMap.comp_apply, add_comm]

end GlobalResolutions.Kernel.CE
