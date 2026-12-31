module

public import GlobalResolutions.CECoderivationCharacterization

@[expose] public section

/-!
# A homogeneous coderivation has zero counit
-/

open scoped TensorProduct DirectSum

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable (G : ℕ → Type*) [∀ i, AddCommGroup (G i)] [∀ i, Module ℝ (G i)]

variable {G} {d : ℤ} {b : Module.End ℝ (Split ℝ G)}

/-- Every term of the coderivation lift contains a letter. -/
theorem CoderivationLaw.constantTerm_eq_zero (hb : CoderivationLaw G d b)
    (hw : HasWeightShift G d b) (z : Split ℝ G) : constantTerm ℝ G (b z) = 0 := by
  have h (v : ⨁ i, G i) : constantTerm ℝ G (linearPart ℝ G v) = 0 := by
    induction v using DirectSum.induction_on with
    | zero => rw [map_zero, map_zero]
    | of i x => rw [linearPart_of, constantTerm_symbol]
    | add u v hu hv => rw [map_add, map_add, hu, hv, add_zero]
  have he (F : Split ℝ G →ₗ[ℝ] (⨁ i, G i)) (t : Split ℝ G ⊗[ℝ] Split ℝ G) :
      constantTerm ℝ G (insertComponent G F t) = 0 := by
    induction t using TensorProduct.inductionOn with
    | add u v hu hv => rw [map_add, map_add, hu, hv, add_zero]
    | tmul u v => rw [insertComponent_tmul, map_mul, h, zero_mul]
  rw [hb.eq_lift hw, coderivationLift, LinearMap.comp_apply, he]

end GlobalResolutions.Kernel.CE
