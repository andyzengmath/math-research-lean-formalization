module

public import GlobalResolutions.CEBracketCoderivation

@[expose] public section

/-!
# Recovering the brackets of a degree minus one coderivation
-/

open scoped TensorProduct DirectSum

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable (G : ℕ → Type*) [∀ i, AddCommGroup (G i)] [∀ i, Module ℝ (G i)]

/-- Recover the original operations from the cogenerator projection. -/
def bracketsOf (D : Module.End ℝ (Split ℝ G)) : List (⨁ i, G i) → ⨁ i, G i :=
  applyDecalage G fun w => cogeneratorProjection ℝ G (D (mixedWord ℝ G w))

variable {G} {D : Module.End ℝ (Split ℝ G)}

theorem HasWeightShift.bracketsOf (hd : HasWeightShift G (-1) D) :
    BracketLaw G (CE.bracketsOf G D) := by
  apply bracketLaw_of_suspended
  · exact mixedWordLaw_of_linear ℝ G _ ((cogeneratorProjection ℝ G).comp D)
  · intro w i hi
    rw [slotInputs, mixedWord_map_of]
    exact (component_degree_iff G (-1) _).mp hd.cogenerators w i hi

theorem HasWeightShift.component_bracketsOf (hd : HasWeightShift G (-1) D) :
    hd.bracketsOf.component = (cogeneratorProjection ℝ G).comp D := by
  symm
  apply hd.bracketsOf.component_unique
  intro w
  rw [CE.bracketsOf, applyDecalage_involutive G _]
  rfl

theorem CoderivationLaw.coderivation_bracketsOf (h : CoderivationLaw G (-1) D)
    (hd : HasWeightShift G (-1) D) : hd.bracketsOf.coderivation = D := by
  rw [BracketLaw.coderivation, hd.component_bracketsOf]
  exact (h.eq_lift hd).symm

theorem BracketLaw.bracketsOf_coderivation {l : List (⨁ i, G i) → ⨁ i, G i}
    (h : BracketLaw G l) : bracketsOf G h.coderivation = l := by
  funext w
  simp only [bracketsOf, applyDecalage, h.coderivation_projection, h.component_mixed,
    decalageInputs_involutive G _ w]

variable (G)

/-- A degree minus one coderivation automatically kills the unit. -/
def bracketCoderivationEquiv :
    {l : List (⨁ i, G i) → ⨁ i, G i // BracketLaw G l} ≃
      {D : Module.End ℝ (Split ℝ G) // HasWeightShift G (-1) D ∧ CoderivationLaw G (-1) D} where
  toFun l := ⟨l.property.coderivation, l.property.coderivation_degree, l.property.coderivation_law⟩
  invFun D := ⟨bracketsOf G D.val, D.property.1.bracketsOf⟩
  left_inv l := Subtype.ext l.property.bracketsOf_coderivation
  right_inv D := Subtype.ext (D.property.2.coderivation_bracketsOf D.property.1)

end GlobalResolutions.Kernel.CE
