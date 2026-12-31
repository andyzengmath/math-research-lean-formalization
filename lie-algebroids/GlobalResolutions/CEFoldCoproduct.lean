module

public import GlobalResolutions.CECoproduct

@[expose] public section

/-!
# Multiplication after a signed cut

Moving a letter back across the left tensor factor cancels its Koszul sign.
Both choices for the letter then give the same product.
-/

open scoped TensorProduct

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable (G : ℕ → Type*) [∀ i, AddCommGroup (G i)] [∀ i, Module ℝ (G i)]

theorem mul_cutAction (i : ℕ) (x : G i) (t : Split ℝ G ⊗[ℝ] Split ℝ G) :
    LinearMap.mul' ℝ (Split ℝ G) (cutAction G i x t) =
      (2 : ℝ) • (symbol ℝ G i x * LinearMap.mul' ℝ (Split ℝ G) t) := by
  induction t using TensorProduct.inductionOn with
  | tmul u v =>
    simp only [cutAction_tmul, map_add, LinearMap.mul'_apply, two_smul, ← mul_assoc]
    rw [← symbol_mul_weightSign G i x u]
  | add a b ha hb => simp only [map_add, ha, hb, mul_add, smul_add]

theorem mul_coproduct_wordValue (w : List (Σ i, G i)) :
    LinearMap.mul' ℝ (Split ℝ G) (coproduct G (wordValue ℝ w)) =
      (2 : ℝ) ^ w.length • wordValue ℝ w := by
  induction w with
  | nil =>
    rw [wordValue_nil, coproduct_one, LinearMap.mul'_apply, one_mul, List.length_nil, pow_zero,
      one_smul]
  | cons a w ih =>
    obtain ⟨i, x⟩ := a
    rw [wordValue_cons, coproduct_cons, mul_cutAction, ih, mul_smul_comm, List.length_cons,
      pow_succ' (2 : ℝ), mul_smul]

end GlobalResolutions.Kernel.CE
