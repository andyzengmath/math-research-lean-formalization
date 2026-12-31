module

public import GlobalResolutions.CEBracketInsertion
public import GlobalResolutions.CEBracketPermutation
public import GlobalResolutions.CEUnshuffleCross
public import GlobalResolutions.CEJacobiator

@[expose] public section

/-!
# The two insertion signs on an arbitrary unshuffle
-/

open scoped TensorProduct DirectSum

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable (G : ℕ → Type*) [∀ i, AddCommGroup (G i)] [∀ i, Module ℝ (G i)]

variable {G} {l : List (⨁ i, G i) → ⨁ i, G i} {n : ℕ}

/-- One positional cut of the suspended square is one unshuffle term
in the original grading, up to a sign common to the whole sum. -/
theorem BracketLaw.jacobi_cut (h : BracketLaw G l)
    (w : Fin n → Σ i, G i) (c : Fin n → Bool) :
    koszul (cross w c) •
        h.component (linearPart ℝ G (h.component (leftWord ℝ w c)) * rightWord ℝ w c) =
      koszul (decalage (slotDegrees (List.ofFn w))) •
        jacobiTerm G l w (unshuffleEquiv n c).val.1 (unshuffleEquiv n c).val.2 := by
  let k := (unshuffleEquiv n c).val.1
  let σ := (unshuffleEquiv n c).val.2
  have he : List.ofFn σ = (List.finRange n).filter c ++
      (List.finRange n).filter (fun i => !c i) := by
    rw [← unshuffleEquiv_take, ← unshuffleEquiv_drop, List.take_append_drop]
  have hk : k.val ≤ (List.ofFn σ).length := by
    rw [List.length_ofFn]
    exact Nat.le_of_lt_succ k.isLt
  rw [cross_eq_inversionWeight w c σ he, leftWord_eq_wordValue_filter,
    rightWord_eq_wordValue_filter, ← unshuffleEquiv_take, ← unshuffleEquiv_drop,
    h.component_insert, ← List.map_append, List.take_append_drop, List.map_ofFn,
    List.length_map, List.length_map, List.length_take_of_le hk,
    List.length_drop, List.length_ofFn, ← mul_smul, ← mul_assoc, decalage_slots_perm]
  unfold jacobiTerm
  dsimp only
  rw [← mul_smul]
  congr 1
  ac_rfl

end GlobalResolutions.Kernel.CE
