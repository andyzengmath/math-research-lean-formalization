module

public import GlobalResolutions.CECoproduct

@[expose] public section

/-!
# Appending a letter to a signed cut
-/

open scoped TensorProduct

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable (G : ℕ → Type*) [∀ i, AddCommGroup (G i)] [∀ i, Module ℝ (G i)]

/-- A last input sent to the left crosses precisely the right subword. -/
def cutAppend (i : ℕ) (x : G i) : Module.End ℝ (Split ℝ G ⊗[ℝ] Split ℝ G) :=
  let f := (LinearMap.mul ℝ (Split ℝ G)).flip (symbol ℝ G i x)
  TensorProduct.map f (weightSign G (degree i)) + TensorProduct.map LinearMap.id f

theorem cutAppend_tmul (i : ℕ) (x : G i) (u v : Split ℝ G) :
    cutAppend G i x (u ⊗ₜ[ℝ] v) =
      (u * symbol ℝ G i x) ⊗ₜ[ℝ] weightSign G (degree i) v +
        u ⊗ₜ[ℝ] (v * symbol ℝ G i x) := rfl

theorem cutAppend_comm (i j : ℕ) (x : G i) (y : G j) (t : Split ℝ G ⊗[ℝ] Split ℝ G) :
    cutAppend G i x (cutAction G j y t) = cutAction G j y (cutAppend G i x t) := by
  induction t using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul u v =>
    simp only [cutAction_tmul, cutAppend_tmul, map_add, weightSign_mul, weightSign_symbol,
      mul_assoc, smul_mul_assoc, mul_smul_comm, zsmul_left_tensor,
      zsmul_right_tensor]
    rw [mul_comm (degree j) (degree i)]
    exact add_add_add_comm _ _ _ _

theorem coproduct_snoc (z : Split ℝ G) (i : ℕ) (x : G i) :
    coproduct G (z * symbol ℝ G i x) = cutAppend G i x (coproduct G z) := by
  induction z using cons_induction ℝ G with
  | one => rw [one_mul, coproduct_symbol, coproduct_one, cutAppend_tmul, one_mul,
      weightSign_one]
  | smul a z ih => rw [smul_mul_assoc, map_smul, map_smul, map_smul, ih]
  | gen_mul j y z ih => rw [mul_assoc, coproduct_cons, ih, coproduct_cons, cutAppend_comm]
  | add u v hu hv => rw [add_mul, map_add, map_add, map_add, hu, hv]

end GlobalResolutions.Kernel.CE
