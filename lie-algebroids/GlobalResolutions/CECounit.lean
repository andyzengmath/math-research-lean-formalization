module

public import GlobalResolutions.CECoproduct

@[expose] public section

/-!
# The constant term is the counit of the suspended coproduct

A letter sent to the factor evaluated by the constant term kills the
summand. A letter sent to the other factor survives with its original sign.
-/

open scoped TensorProduct

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable (G : ℕ → Type*) [∀ i, AddCommGroup (G i)] [∀ i, Module ℝ (G i)]

theorem constantTerm_weightSign (p : ℤ) (z : Split ℝ G) :
    constantTerm ℝ G (weightSign G p z) = constantTerm ℝ G z := by
  induction z using cons_induction ℝ G with
  | one => rw [weightSign_one]
  | smul a z hz => rw [map_smul, map_smul, hz, map_smul]
  | gen_mul i x z _ =>
    rw [weightSign_mul, weightSign_symbol, map_mul, map_zsmul, constantTerm_symbol,
      smul_zero, zero_mul, map_mul, constantTerm_symbol, zero_mul]
  | add u v hu hv => rw [map_add, map_add, hu, hv, map_add]

private theorem rTensor_constantTerm_cutAction (i : ℕ) (x : G i)
    (t : Split ℝ G ⊗[ℝ] Split ℝ G) :
    (constantTerm ℝ G).toLinearMap.rTensor (Split ℝ G) (cutAction G i x t) =
      (LinearMap.mul ℝ (Split ℝ G) (symbol ℝ G i x)).lTensor ℝ
        ((constantTerm ℝ G).toLinearMap.rTensor (Split ℝ G) t) := by
  induction t using TensorProduct.inductionOn with
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul u v =>
    simp only [cutAction_tmul, map_add, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply,
      map_mul, constantTerm_symbol, zero_mul, TensorProduct.zero_tmul, zero_add,
      constantTerm_weightSign, LinearMap.lTensor_tmul,
      LinearMap.mul_apply']

private theorem lTensor_constantTerm_cutAction (i : ℕ) (x : G i)
    (t : Split ℝ G ⊗[ℝ] Split ℝ G) :
    (constantTerm ℝ G).toLinearMap.lTensor (Split ℝ G) (cutAction G i x t) =
      (LinearMap.mul ℝ (Split ℝ G) (symbol ℝ G i x)).rTensor ℝ
        ((constantTerm ℝ G).toLinearMap.lTensor (Split ℝ G) t) := by
  induction t using TensorProduct.inductionOn with
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul u v =>
    simp only [cutAction_tmul, map_add, LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply,
      map_mul, constantTerm_symbol, zero_mul, TensorProduct.tmul_zero, add_zero,
      LinearMap.rTensor_tmul,
      LinearMap.mul_apply']

theorem rTensor_constantTerm_coproduct (z : Split ℝ G) :
    (constantTerm ℝ G).toLinearMap.rTensor (Split ℝ G) (coproduct G z) = (1 : ℝ) ⊗ₜ[ℝ] z := by
  induction z using cons_induction ℝ G with
  | one => rw [coproduct_one, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, map_one]
  | smul a z hz => rw [map_smul, map_smul, hz, TensorProduct.tmul_smul]
  | gen_mul i x z hz =>
    rw [coproduct_cons, rTensor_constantTerm_cutAction, hz, LinearMap.lTensor_tmul,
      LinearMap.mul_apply']
  | add u v hu hv => rw [map_add, map_add, hu, hv, TensorProduct.tmul_add]

theorem lTensor_constantTerm_coproduct (z : Split ℝ G) :
    (constantTerm ℝ G).toLinearMap.lTensor (Split ℝ G) (coproduct G z) = z ⊗ₜ[ℝ] (1 : ℝ) := by
  induction z using cons_induction ℝ G with
  | one => rw [coproduct_one, LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply, map_one]
  | smul a z hz => rw [map_smul, map_smul, hz, TensorProduct.smul_tmul']
  | gen_mul i x z hz =>
    rw [coproduct_cons, lTensor_constantTerm_cutAction, hz, LinearMap.rTensor_tmul,
      LinearMap.mul_apply']
  | add u v hu hv => rw [map_add, map_add, hu, hv, TensorProduct.add_tmul]

end GlobalResolutions.Kernel.CE
