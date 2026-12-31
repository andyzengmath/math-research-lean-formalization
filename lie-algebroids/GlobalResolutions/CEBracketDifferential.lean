module

public import GlobalResolutions.CEBracketCoderivation

@[expose] public section

/-!
# The unary bracket and the homological differential
-/

open scoped TensorProduct DirectSum

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable (G : ℕ → Type*) [∀ i, AddCommGroup (G i)] [∀ i, Module ℝ (G i)]

variable {G} {l : List (⨁ i, G i) → ⨁ i, G i}

/-- The homological differential is minus the unary bracket. -/
def BracketLaw.differential (h : BracketLaw G l) : Module.End ℝ (⨁ i, G i) :=
  -(h.component.comp (linearPart ℝ G))

theorem BracketLaw.unary (h : BracketLaw G l) (x : ⨁ i, G i) :
    l [x] = -h.differential x := by
  rw [differential, LinearMap.neg_apply, LinearMap.comp_apply, h.component_letter, neg_neg]

theorem BracketLaw.differential_eq (h : BracketLaw G l) (d : Module.End ℝ (⨁ i, G i))
    (hu : ∀ x, l [x] = -d x) : h.differential = d :=
  LinearMap.ext fun x => neg_injective ((h.unary x).symm.trans (hu x))

/-- In particular the differential vanishes on slot zero. -/
theorem BracketLaw.differential_slot (h : BracketLaw G l)
    (i j : ℕ) (x : G i) (hj : j + 1 ≠ i) :
    h.differential (DirectSum.of G i x) j = 0 := by
  have hn : (j : ℤ) ≠ (slotDegrees ([⟨i, x⟩] : List (Σ i, G i))).sum + 1 - 2 := by
    simp only [slotDegrees, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega
  have he := h.slot [⟨i, x⟩] j hn
  rw [slotInputs, List.map_cons, List.map_nil, h.unary] at he
  change DirectSum.component ℝ ℕ G j (-h.differential (DirectSum.of G i x)) = 0 at he
  rw [map_neg, neg_eq_zero] at he
  exact he

end GlobalResolutions.Kernel.CE
