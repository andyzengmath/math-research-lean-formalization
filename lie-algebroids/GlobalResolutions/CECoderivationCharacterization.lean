module

public import GlobalResolutions.CECoderivationExtension
public import GlobalResolutions.CECoderivationUnique

@[expose] public section

/-!
# Reconstruction and uniqueness of a coderivation
-/

open scoped TensorProduct DirectSum

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable (G : ℕ → Type*) [∀ i, AddCommGroup (G i)] [∀ i, Module ℝ (G i)]

theorem coderivationLaw_zero (a : ℤ) : CoderivationLaw G a 0 := by
  intro z
  simp [coderivationTensor]

/-- Positive arity means that the prescribed linear component kills the empty word. -/
theorem existsUnique_coderivation {a : ℤ} (F : Split ℝ G →ₗ[ℝ] (⨁ i, G i))
    (hF : HasWeightShift G a ((linearPart ℝ G).comp F)) (h₀ : F 1 = 0) :
    ∃! D : Module.End ℝ (Split ℝ G), HasWeightShift G a D ∧ CoderivationLaw G a D ∧
      D 1 = 0 ∧ ∀ z, cogeneratorProjection ℝ G (D z) = F z := by
  have h := coderivationLaw_coderivationLift G F hF
  refine ⟨coderivationLift G F, ⟨hasWeightShift_coderivationLift G F hF, h,
    (coderivationLift_one_eq_zero_iff G F).mpr h₀, cogeneratorProjection_coderivationLift G F⟩,
    ?_⟩
  rintro E ⟨_, hE, _, he⟩
  exact hE.ext h fun z => (he z).trans (cogeneratorProjection_coderivationLift G F z).symm

variable {G} {a : ℤ} {D : Module.End ℝ (Split ℝ G)}

theorem CoderivationLaw.eq_lift (h : CoderivationLaw G a D) (hD : HasWeightShift G a D) :
    D = coderivationLift G ((cogeneratorProjection ℝ G).comp D) := by
  apply h.ext (coderivationLaw_coderivationLift G _ hD.cogenerators)
  intro z
  rw [cogeneratorProjection_coderivationLift, LinearMap.comp_apply]

theorem CoderivationLaw.eq_zero_iff (h : CoderivationLaw G a D) :
    D = 0 ↔ ∀ z, cogeneratorProjection ℝ G (D z) = 0 := by
  constructor
  · rintro rfl z
    rw [LinearMap.zero_apply, map_zero]
  · intro he
    apply h.ext (coderivationLaw_zero G a)
    intro z
    rw [he, LinearMap.zero_apply, map_zero]

end GlobalResolutions.Kernel.CE
