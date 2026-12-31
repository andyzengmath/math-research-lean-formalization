module

public import GlobalResolutions.CECoproductSigns
public import GlobalResolutions.CETripleAction

@[expose] public section

/-!
# Coassociativity of the real unshuffle coproduct
-/

open scoped TensorProduct

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable (G : ℕ → Type*) [∀ i, AddCommGroup (G i)] [∀ i, Module ℝ (G i)]

private theorem lTensor_coproduct_cutAction (i : ℕ) (x : G i)
    (t : Split ℝ G ⊗[ℝ] Split ℝ G) :
    (coproduct G).lTensor (Split ℝ G) (cutAction G i x t) =
      tripleAction G i x ((coproduct G).lTensor (Split ℝ G) t) := by
  induction t using TensorProduct.inductionOn with
  | tmul u v => simp only [cutAction_tmul, map_add, LinearMap.lTensor_tmul,
      tripleAction_tmul, coproduct_cons]
  | add u v hu hv => simp only [map_add, hu, hv]

private theorem rTensor_coproduct_cutAction (i : ℕ) (x : G i)
    (t : Split ℝ G ⊗[ℝ] Split ℝ G) :
    TensorProduct.assoc ℝ _ _ _ ((coproduct G).rTensor (Split ℝ G) (cutAction G i x t)) =
      tripleAction G i x (TensorProduct.assoc ℝ _ _ _ ((coproduct G).rTensor (Split ℝ G) t)) := by
  induction t using TensorProduct.inductionOn with
  | tmul u v =>
    rw [cutAction_tmul, map_add, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul,
      LinearMap.rTensor_tmul, coproduct_cons, coproduct_weightSign, tripleAction_assoc]
  | add u v hu hv => simp only [map_add, hu, hv]

theorem coproduct_coassoc (z : Split ℝ G) :
    TensorProduct.assoc ℝ _ _ _ ((coproduct G).rTensor (Split ℝ G) (coproduct G z)) =
      (coproduct G).lTensor (Split ℝ G) (coproduct G z) := by
  induction z using cons_induction ℝ G with
  | one => simp only [coproduct_one, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
      TensorProduct.assoc_tmul]
  | smul a z hz => simp only [map_smul, hz]
  | gen_mul i x z hz =>
    rw [coproduct_cons, rTensor_coproduct_cutAction, hz, lTensor_coproduct_cutAction]
  | add u v hu hv => simp only [map_add, hu, hv]

end GlobalResolutions.Kernel.CE
