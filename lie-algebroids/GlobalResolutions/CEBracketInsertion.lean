module

public import GlobalResolutions.CESuspendedComponent

@[expose] public section

/-!
# Décalage of a nested pair of brackets
-/

open scoped TensorProduct DirectSum

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable (G : ℕ → Type*) [∀ i, AddCommGroup (G i)] [∀ i, Module ℝ (G i)]

variable {G} {l : List (⨁ i, G i) → ⨁ i, G i}

/-- The original degree of the first output is the sum of its input
degrees plus its arity minus two. Acting on the second word with this
output gives the two décalage signs in the insertion formula. -/
theorem BracketLaw.component_insert (h : BracketLaw G l) (u v : List (Σ i, G i)) :
    h.component (linearPart ℝ G (h.component (wordValue ℝ u)) * wordValue ℝ v) =
      (koszul (decalage (slotDegrees (u ++ v))) * koszul ((u.length : ℤ) * v.length)) •
        l (l (slotInputs G u) :: slotInputs G v) := by
  rw [h.component_slots u, map_zsmul, smul_mul_assoc, map_zsmul, ← mixedWord_map_of ℝ G v,
    ← mixedWord_cons, h.component_mixed]
  change koszul _ • applyDecalage G l (l (slotInputs G u) :: slotInputs G v) = _
  rw [h.toMultilinearLaw.applyDecalage_cons _ _ (h.slot u), ← mul_smul]
  have hs := decalage_insertion (slotDegrees u) (slotDegrees v)
  simp only [slotDegrees, List.length_map] at hs
  simp only [slotDegrees, List.map_append, hs]

end GlobalResolutions.Kernel.CE
