module

public import GlobalResolutions.CEDecalageSymmetry
public import GlobalResolutions.CEMinusOneCoderivation

@[expose] public section

/-!
# The suspended component on the signed symmetric quotient
-/

open scoped TensorProduct DirectSum

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable (G : ℕ → Type*) [∀ i, AddCommGroup (G i)] [∀ i, Module ℝ (G i)]

variable {G} {l : List (⨁ i, G i) → ⨁ i, G i}

/-- The unique real linear extension of the suspended operations. -/
def BracketLaw.component (h : BracketLaw G l) : Split ℝ G →ₗ[ℝ] (⨁ i, G i) :=
  ((mixedWord_lift_iff ℝ G _ _).mpr h.suspend).choose

theorem BracketLaw.component_mixed (h : BracketLaw G l) (w : List (⨁ i, G i)) :
    h.component (mixedWord ℝ G w) = applyDecalage G l w :=
  ((mixedWord_lift_iff ℝ G _ _).mpr h.suspend).choose_spec.1 w

theorem BracketLaw.component_unique (h : BracketLaw G l)
    (F : Split ℝ G →ₗ[ℝ] (⨁ i, G i))
    (hF : ∀ w, F (mixedWord ℝ G w) = applyDecalage G l w) :
    F = h.component :=
  ((mixedWord_lift_iff ℝ G _ _).mpr h.suspend).unique hF h.component_mixed

/-- The component formula on homogeneous inputs, in the signs of Section 2. -/
theorem BracketLaw.component_slots (h : BracketLaw G l) (w : List (Σ i, G i)) :
    h.component (wordValue ℝ w) =
      koszul (decalage (slotDegrees w)) • l (slotInputs G w) := by
  rw [← mixedWord_map_of ℝ G, h.component_mixed]
  exact h.toMultilinearLaw.applyDecalage_slots w

theorem BracketLaw.component_slot (h : BracketLaw G l) (w : List (Σ i, G i))
    (i : ℕ) (hi : degree i ≠ inputWeight w - 1) :
    h.component (wordValue ℝ w) i = 0 := by
  rw [degree, inputWeight_slots] at hi
  rw [h.component_slots, DirectSum.smul_apply, h.slot w i (by omega), smul_zero]

theorem BracketLaw.component_degree (h : BracketLaw G l) :
    HasWeightShift G (-1) ((linearPart ℝ G).comp h.component) :=
  (component_degree_iff G (-1) h.component).mpr h.component_slot

theorem BracketLaw.component_one (h : BracketLaw G l) : h.component 1 = 0 := by
  rw [← wordValue_nil (G := G) ℝ, h.component_slots]
  simp only [slotInputs, List.map_nil, h.empty, smul_zero]

end GlobalResolutions.Kernel.CE
