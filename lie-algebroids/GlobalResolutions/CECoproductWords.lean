module

public import GlobalResolutions.CECutAppend
public import GlobalResolutions.CEWordProducts

@[expose] public section

/-!
# Unshuffles in every arity
-/

open scoped TensorProduct

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable (G : ℕ → Type*) [∀ i, AddCommGroup (G i)] [∀ i, Module ℝ (G i)]

/-- The sum runs over assignments of positions, even when some letters coincide. -/
theorem coproduct_word {n : ℕ} (w : Fin n → Σ i, G i) :
    coproduct G (word ℝ w) = ∑ b : Fin n → Bool,
      koszul (cross w b) • (leftWord ℝ w b ⊗ₜ[ℝ] rightWord ℝ w b) := by
  induction w using Fin.snocInduction with
  | elim0 =>
    simp [word, leftWord, rightWord, cross]
  | @snoc n w x ih =>
    rw [word_snoc, coproduct_snoc, ih, map_sum,
      ← (Fin.snocEquiv (n := n) (fun _ => Bool)).sum_comp
        (fun b => koszul (cross (Fin.snoc w x) b) •
          (leftWord ℝ (Fin.snoc w x) b ⊗ₜ[ℝ] rightWord ℝ (Fin.snoc w x) b)),
      Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro c _
    simp only [Fin.snocEquiv_apply, cross_snoc, leftWord_snoc, rightWord_snoc,
      Bool.true_eq_false, Bool.false_eq_true, ite_true, ite_false, mul_one, add_zero,
      map_zsmul, cutAppend_tmul, weightSign_apply G _ (homogeneous_rightWord ℝ w c),
      zsmul_right_tensor, zsmul_tensor_add, koszul_add, mul_comm (degree x.1)]
    congr 1
    exact (mul_smul _ _ _).symm

end GlobalResolutions.Kernel.CE
