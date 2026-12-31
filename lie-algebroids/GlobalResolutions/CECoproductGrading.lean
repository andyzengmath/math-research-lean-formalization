module

public import GlobalResolutions.CETensorWeight
public import GlobalResolutions.CECoproductWords
public import GlobalResolutions.CEWordIndex

@[expose] public section

/-!
# The coproduct preserves total weight
-/

open scoped TensorProduct

noncomputable section

namespace GlobalResolutions.Kernel.CE

universe u

variable {G : ℕ → Type u}

theorem leftWt_add_rightWt {n : ℕ} (w : Fin n → Σ i, G i) (b : Fin n → Bool) :
    leftWt w b + rightWt w b = wordWt w := by
  rw [leftWt, rightWt, wordWt, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases b i <;> simp

variable [∀ i, AddCommGroup (G i)] [∀ i, Module ℝ (G i)]

theorem coproduct_mem_tensorPart {d : ℤ} {x : Split ℝ G} (hx : Homogeneous ℝ G d x) :
    coproduct G x ∈ tensorPart G d := by
  refine hx.word_induction (P := fun e z => coproduct G z ∈ tensorPart G e) ?_ ?_ ?_ ?_
  · intro e
    rw [map_zero]
    exact zero_mem _
  · intro w
    rw [← word_get ℝ w, ← wordWt_get w, coproduct_word]
    refine Submodule.sum_mem _ fun b _ => ?_
    rw [← leftWt_add_rightWt w.get b, ← Int.cast_smul_eq_zsmul ℝ]
    exact Submodule.smul_mem _ _ (tmul_mem_tensorPart
      (homogeneous_leftWord ℝ w.get b) (homogeneous_rightWord ℝ w.get b))
  · intro a _ _ hz
    rw [map_smul]
    exact Submodule.smul_mem _ a hz
  · intro _ _ _ hz ht
    rw [map_add]
    exact add_mem hz ht

end GlobalResolutions.Kernel.CE
