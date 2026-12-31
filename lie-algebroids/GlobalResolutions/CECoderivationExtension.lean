module

public import GlobalResolutions.CECoderivationCoproduct
public import GlobalResolutions.CECoderivationProjection
public import GlobalResolutions.CECoderivationWeight

@[expose] public section

/-!
# Extension from the cogenerator component

The calculation before the final graded interchange holds for any
linear component. Homogeneity supplies exactly the sign for a
coderivation of degree `a`.
-/

open scoped TensorProduct DirectSum

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable (G : ℕ → Type*) [∀ i, AddCommGroup (G i)] [∀ i, Module ℝ (G i)]

variable (F : Split ℝ G →ₗ[ℝ] (⨁ i, G i)) {a : ℤ}

theorem coderivationLaw_coderivationLift (hF : HasWeightShift G a ((linearPart ℝ G).comp F)) :
    CoderivationLaw G a (coderivationLift G F) := by
  intro z
  rw [coproduct_coderivationLift,
    coderivationTensor_coproduct G (hasWeightShift_coderivationLift G F hF)]

theorem coderivationLift_one_eq_zero_iff :
    coderivationLift G F 1 = 0 ↔ F 1 = 0 := by
  rw [coderivationLift_one, map_eq_zero_iff _ (linearPart_injective ℝ G)]

/-- It suffices to check the degree of the multilinear component on words. -/
theorem hasWeightShift_coderivationLift_iff (a : ℤ) :
    HasWeightShift G a (coderivationLift G F) ↔
      ∀ w : List (Σ i, G i),
        Homogeneous ℝ G (inputWeight w + a) (linearPart ℝ G (F (wordValue ℝ w))) := by
  constructor
  · intro h w
    have e := h.cogenerators (wordValue_homogeneous ℝ w)
    rw [LinearMap.comp_apply, LinearMap.comp_apply, cogeneratorProjection_coderivationLift] at e
    exact e
  · intro h
    exact hasWeightShift_coderivationLift G F ((hasWeightShift_iff_wordValue G a _).mpr h)

end GlobalResolutions.Kernel.CE
