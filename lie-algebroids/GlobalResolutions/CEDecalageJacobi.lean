module

public import GlobalResolutions.CEJacobiSquare
public import GlobalResolutions.CEJacobiUnary
public import GlobalResolutions.CEBracketDifferential
public import GlobalResolutions.CEBracketRecovery

@[expose] public section

/-!
# Décalage and the Jacobi identities
-/

open scoped TensorProduct DirectSum

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable (G : ℕ → Type*) [∀ i, AddCommGroup (G i)] [∀ i, Module ℝ (G i)]

/-- Section 2, including the given unary convention. The square on the
right acts on the entire underlying direct sum. -/
theorem decalage_jacobi (l : List (⨁ i, G i) → ⨁ i, G i) (h : BracketLaw G l)
    (d : Module.End ℝ (⨁ i, G i)) (hu : ∀ x, l [x] = -d x) :
    let D := h.coderivation
    HasWeightShift G (-1) D ∧ CoderivationLaw G (-1) D ∧ D 1 = 0 ∧
      (∀ x, D (linearPart ℝ G x) = -linearPart ℝ G (d x)) ∧
      (∀ w, cogeneratorProjection ℝ G (D (wordValue ℝ w)) =
        koszul (decalage (slotDegrees w)) • l (slotInputs G w)) ∧
      (∀ (n : ℕ) (w : Fin n → Σ i, G i),
        cogeneratorProjection ℝ G ((D ^ 2) (word ℝ w)) =
          koszul (decalage (slotDegrees (List.ofFn w))) • jacobiator G l w) ∧
      (D ^ 2 = 0 ↔ d ^ 2 = 0 ∧ JacobiIdentities G l) := by
  refine ⟨h.coderivation_degree, h.coderivation_law, h.coderivation_one,
    h.coderivation_unary d hu, ?_, fun _ w => h.project_square w,
    h.square_iff.trans (jacobiator_eq_zero_iff G l d hu)⟩
  intro w
  rw [h.coderivation_projection, h.component_slots]

variable {G} {D : Module.End ℝ (Split ℝ G)}

/-- The converse reads both the differential and the operations from D. -/
theorem CoderivationLaw.jacobi_iff (h : CoderivationLaw G (-1) D)
    (hd : HasWeightShift G (-1) D) :
    D ^ 2 = 0 ↔ hd.bracketsOf.differential ^ 2 = 0 ∧ JacobiIdentities G (bracketsOf G D) := by
  have he := hd.bracketsOf.square_iff.trans
    (jacobiator_eq_zero_iff G _ _ hd.bracketsOf.unary)
  rwa [h.coderivation_bracketsOf hd] at he

end GlobalResolutions.Kernel.CE
