module

public import GlobalResolutions.CESuspendedComponent
public import GlobalResolutions.CEDecalagePerm
public import GlobalResolutions.CEWordPermutation

@[expose] public section

/-!
# The permutation rule for the antisymmetric operations
-/

open scoped TensorProduct DirectSum

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable (G : ℕ → Type*) [∀ i, AddCommGroup (G i)] [∀ i, Module ℝ (G i)]

variable {G} {n : ℕ}

omit [∀ i, AddCommGroup (G i)] in
theorem decalage_slots_perm (w : Fin n → Σ i, G i) (σ : Equiv.Perm (Fin n)) :
    koszul (inversionWeight (fun i => degree (w i).1) σ) *
        koszul (decalage (slotDegrees (List.ofFn (w ∘ σ)))) =
      koszul (decalage (slotDegrees (List.ofFn w))) *
        ((σ.sign : ℤ) * koszul (inversionWeight (fun i => ((w i).1 : ℤ)) σ)) := by
  rw [slotDegrees, List.map_ofFn, slotDegrees, List.map_ofFn, ← mul_assoc]
  exact decalage_perm (fun i => ((w i).1 : ℤ)) σ

theorem BracketLaw.perm {l : List (⨁ i, G i) → ⨁ i, G i} (h : BracketLaw G l)
    (w : Fin n → Σ i, G i) (σ : Equiv.Perm (Fin n)) :
    l (slotInputs G (List.ofFn (w ∘ σ))) =
      ((σ.sign : ℤ) * koszul (inversionWeight (fun i => ((w i).1 : ℤ)) σ)) •
        l (slotInputs G (List.ofFn w)) := by
  have he := h.component_slots (List.ofFn (w ∘ σ))
  rw [wordValue_ofFn, word_perm, map_zsmul, ← wordValue_ofFn, h.component_slots] at he
  conv_lhs =>
    rw [← one_smul ℤ (l _), ← koszul_sq (decalage (slotDegrees (List.ofFn (w ∘ σ)))),
      mul_smul, ← he]
  rw [← mul_smul, mul_comm, decalage_slots_perm, mul_smul, smul_comm,
    ← mul_smul (koszul _), koszul_sq, one_smul]

end GlobalResolutions.Kernel.CE
