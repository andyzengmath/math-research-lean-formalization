module

public import GlobalResolutions.CEJacobiCut
public import GlobalResolutions.CEUnshuffleSum
public import GlobalResolutions.CEBracketCoderivation

@[expose] public section

/-!
# The projected square in every arity
-/

open scoped TensorProduct DirectSum

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable (G : ℕ → Type*) [∀ i, AddCommGroup (G i)] [∀ i, Module ℝ (G i)]

variable {G} {l : List (⨁ i, G i) → ⨁ i, G i}

/-- The displayed identity in the décalage lemma. It includes the empty
sum at arity zero and the unary composite at arity one. -/
theorem BracketLaw.project_square (h : BracketLaw G l) {n : ℕ} (w : Fin n → Σ i, G i) :
    cogeneratorProjection ℝ G ((h.coderivation ^ 2) (word ℝ w)) =
      koszul (decalage (slotDegrees (List.ofFn w))) • jacobiator G l w := by
  rw [coderivation, cogeneratorProjection_coderivationLift_sq_positive G _ h.component_one,
    jacobiator, ← sum_pos_unshuffles, Finset.smul_sum]
  exact Finset.sum_congr rfl fun c _ => h.jacobi_cut w c

theorem BracketLaw.square_iff (h : BracketLaw G l) :
    h.coderivation ^ 2 = 0 ↔ ∀ (n : ℕ) (w : Fin n → Σ i, G i), jacobiator G l w = 0 := by
  rw [h.coderivation_law.sq_eq_zero_iff_word h.coderivation_degree (Int.odd_iff.mpr (by decide))]
  refine forall_congr' fun n => forall_congr' fun w => ?_
  rw [h.project_square]
  constructor
  · intro he
    have hh := congrArg (fun x => koszul (decalage (slotDegrees (List.ofFn w))) • x) he
    simpa only [← mul_smul, koszul_sq, one_smul, smul_zero] using hh
  · intro he
    rw [he, smul_zero]

end GlobalResolutions.Kernel.CE
