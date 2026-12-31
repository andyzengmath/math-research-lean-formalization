module

public import GlobalResolutions.CECoderivation
public import GlobalResolutions.CECoproductWords

@[expose] public section

/-!
# Values of the lift on words

The first subword is the argument of the component. Its value
precedes the ordered complement. Only the cut contributes a sign.
-/

open scoped TensorProduct DirectSum

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable (G : ℕ → Type*) [∀ i, AddCommGroup (G i)] [∀ i, Module ℝ (G i)]

variable (F : Split ℝ G →ₗ[ℝ] (⨁ i, G i))

theorem coderivationLift_word {n : ℕ} (w : Fin n → Σ i, G i) :
    coderivationLift G F (word ℝ w) = ∑ c : Fin n → Bool,
      koszul (cross w c) • (linearPart ℝ G (F (leftWord ℝ w c)) * rightWord ℝ w c) := by
  simp only [coderivationLift, LinearMap.comp_apply, coproduct_word, map_sum, map_zsmul,
    insertComponent_tmul]

theorem coderivationLift_symbol (h₀ : F 1 = 0) (i : ℕ) (x : G i) :
    coderivationLift G F (symbol ℝ G i x) = linearPart ℝ G (F (symbol ℝ G i x)) := by
  rw [coderivationLift, LinearMap.comp_apply, coproduct_symbol, map_add, insertComponent_tmul,
    insertComponent_tmul, mul_one, h₀, map_zero, zero_mul, add_zero]

theorem coderivationLift_mul_symbol (h₀ : F 1 = 0) (i j : ℕ) (x : G i) (y : G j) :
    coderivationLift G F (symbol ℝ G i x * symbol ℝ G j y) =
      linearPart ℝ G (F (symbol ℝ G i x * symbol ℝ G j y)) +
        koszul (degree i * degree j) • (linearPart ℝ G (F (symbol ℝ G j y)) * symbol ℝ G i x) +
        linearPart ℝ G (F (symbol ℝ G i x)) * symbol ℝ G j y := by
  simp only [coderivationLift, LinearMap.comp_apply, coproduct_cons, coproduct_symbol,
    map_add, cutAction_tmul, insertComponent_tmul, weightSign_one, weightSign_symbol, h₀,
    mul_one, map_zsmul, smul_mul_assoc, map_zero, zero_mul, add_zero]

end GlobalResolutions.Kernel.CE
