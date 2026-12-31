module

public import GlobalResolutions.CECutAction
public import Mathlib.LinearAlgebra.TensorProduct.Associator

@[expose] public section

/-!
# Prepending a letter to a threefold cut
-/

open scoped TensorProduct

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable (G : ℕ → Type*) [∀ i, AddCommGroup (G i)] [∀ i, Module ℝ (G i)]

/-- In a threefold cut, the new input crosses exactly the factors before its own. -/
def tripleAction (i : ℕ) (x : G i) :
    Module.End ℝ (Split ℝ G ⊗[ℝ] (Split ℝ G ⊗[ℝ] Split ℝ G)) :=
  TensorProduct.map (LinearMap.mul ℝ _ (symbol ℝ G i x)) LinearMap.id +
    TensorProduct.map (weightSign G (degree i)) (cutAction G i x)

theorem tripleAction_tmul (i : ℕ) (x : G i) (u : Split ℝ G)
    (t : Split ℝ G ⊗[ℝ] Split ℝ G) :
    tripleAction G i x (u ⊗ₜ[ℝ] t) =
      (symbol ℝ G i x * u) ⊗ₜ[ℝ] t +
        weightSign G (degree i) u ⊗ₜ[ℝ] cutAction G i x t := rfl

theorem tripleAction_assoc (i : ℕ) (x : G i)
    (t : Split ℝ G ⊗[ℝ] Split ℝ G) (v : Split ℝ G) :
    tripleAction G i x (TensorProduct.assoc ℝ _ _ _ (t ⊗ₜ[ℝ] v)) =
      TensorProduct.assoc ℝ _ _ _ (cutAction G i x t ⊗ₜ[ℝ] v +
        TensorProduct.map (weightSign G (degree i)) (weightSign G (degree i)) t ⊗ₜ[ℝ]
          (symbol ℝ G i x * v)) := by
  induction t using TensorProduct.inductionOn with
  | tmul u w =>
    simp only [TensorProduct.assoc_tmul, tripleAction_tmul, cutAction_tmul,
      TensorProduct.map_tmul, TensorProduct.add_tmul, TensorProduct.tmul_add, map_add,
      add_assoc]
  | add u w hu hw =>
    simp only [TensorProduct.add_tmul, map_add, hu, hw]
    exact add_add_add_comm _ _ _ _

end GlobalResolutions.Kernel.CE
