module

public import GlobalResolutions.CECoderivationCriterion
public import GlobalResolutions.CECoderivationComponents

@[expose] public section

/-!
# The degree minus one test in Section 2
-/

open scoped TensorProduct DirectSum

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable (G : ℕ → Type*) [∀ i, AddCommGroup (G i)] [∀ i, Module ℝ (G i)]

variable (F : Split ℝ G →ₗ[ℝ] (⨁ i, G i))

/-- Suspended input weight `d` can only contribute to the slot `i + 1 = d - 1`.
In particular, there is no component of arity zero. -/
theorem minus_one_coderivation
    (hd : ∀ (w : List (Σ i, G i)) i, degree i ≠ inputWeight w - 1 → F (wordValue ℝ w) i = 0) :
    let D := coderivationLift G F
    HasWeightShift G (-1) D ∧ CoderivationLaw G (-1) D ∧ D 1 = 0 ∧
      (∀ z, cogeneratorProjection ℝ G (D z) = F z) ∧
      (D ^ 2 = 0 ↔ ∀ (n : ℕ) (w : Fin n → Σ i, G i),
        (∑ c : Fin n → Bool, koszul (cross w c) •
          F (linearPart ℝ G (F (leftWord ℝ w c)) * rightWord ℝ w c)) = 0) := by
  have hF : HasWeightShift G (-1) ((linearPart ℝ G).comp F) :=
    (component_degree_iff G (-1) F).mpr hd
  have hD := hasWeightShift_coderivationLift G F hF
  exact ⟨hD, coderivationLaw_coderivationLift G F hF, hD.map_one_of_neg (by decide),
    cogeneratorProjection_coderivationLift G F, coderivationLift_sq_eq_zero_iff G F hF
      (Int.odd_iff.mpr (by decide))⟩

end GlobalResolutions.Kernel.CE
