module

public import GlobalResolutions.CEPieceProjection
public import GlobalResolutions.CECogenerators

@[expose] public section

/-!
# The weight of a finite sum of letters
-/

open scoped TensorProduct DirectSum

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable (G : ℕ → Type*) [∀ i, AddCommGroup (G i)] [∀ i, Module ℝ (G i)]

theorem projectPiece_linearPart (i : ℕ) (v : ⨁ j, G j) :
    (projectPiece ℝ G (degree i) (linearPart ℝ G v)).val = symbol ℝ G i (v i) := by
  induction v using DirectSum.induction_on with
  | zero =>
    rw [map_zero, map_zero, DirectSum.zero_apply, map_zero]
    rfl
  | of j x =>
    rw [linearPart_of]
    by_cases h : i = j
    · subst j
      rw [DirectSum.of_eq_same]
      exact congrArg Subtype.val (projectPiece_self ℝ G (d := degree i)
        ⟨_, (mem_piece ℝ G).mpr (.gen i x)⟩)
    · have hn : degree j ≠ degree i := by
        unfold degree
        omega
      rw [projectPiece_other ℝ G (.gen j x) hn, DirectSum.of_eq_of_ne _ _ _ h, map_zero]
      rfl
  | add x y hx hy =>
    rw [map_add, map_add, Submodule.coe_add, hx, hy, DirectSum.add_apply, map_add]

/-- At weight `d` only the slot `i + 1 = d` can be nonzero. This also
describes the zero and negative weight spaces. -/
theorem homogeneous_linearPart_iff (d : ℤ) (v : ⨁ i, G i) :
    Homogeneous ℝ G d (linearPart ℝ G v) ↔ ∀ i, degree i ≠ d → v i = 0 := by
  constructor
  · intro hv i hi
    apply symbol_injective ℝ G i
    rw [← projectPiece_linearPart, projectPiece_other ℝ G hv hi.symm, map_zero]
    rfl
  · intro hv
    by_cases hd : ∃ i, degree i = d
    · obtain ⟨i, rfl⟩ := hd
      have h : v = DirectSum.of G i (v i) := by
        apply DirectSum.ext
        intro j
        by_cases hj : j = i
        · subst j
          rw [DirectSum.of_eq_same]
        have hn : degree j ≠ degree i := by
          unfold degree
          omega
        rw [DirectSum.of_eq_of_ne _ _ _ hj, hv j hn]
      rw [h, linearPart_of]
      exact .gen i _
    · have h : v = 0 := by
        apply DirectSum.ext
        intro i
        exact hv i (fun he => hd ⟨i, he⟩)
      rw [h, map_zero]
      exact .zero _

end GlobalResolutions.Kernel.CE
