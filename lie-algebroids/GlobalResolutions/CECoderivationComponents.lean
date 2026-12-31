module

public import GlobalResolutions.CECoderivationCharacterization
public import GlobalResolutions.CECogeneratorWeight

@[expose] public section

/-!
# Which word components extend to a coderivation?

The conditions use ordinary multilinearity, the suspended interchange
law and the slot of the output. No relation on the square is required.
-/

open scoped TensorProduct DirectSum

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable (G : ℕ → Type*) [∀ i, AddCommGroup (G i)] [∀ i, Module ℝ (G i)]

theorem component_degree_iff (a : ℤ) (F : Split ℝ G →ₗ[ℝ] (⨁ i, G i)) :
    HasWeightShift G a ((linearPart ℝ G).comp F) ↔
      ∀ (w : List (Σ i, G i)) i, degree i ≠ inputWeight w + a → F (wordValue ℝ w) i = 0 := by
  rw [hasWeightShift_iff_wordValue]
  simp only [LinearMap.comp_apply, homogeneous_linearPart_iff]

theorem existsUnique_coderivation_iff (a : ℤ) (f : List (Σ i, G i) → ⨁ i, G i) :
    (∃! D : Module.End ℝ (Split ℝ G), HasWeightShift G a D ∧ CoderivationLaw G a D ∧
      D 1 = 0 ∧ ∀ w, cogeneratorProjection ℝ G (D (wordValue ℝ w)) = f w) ↔
    WordLaw ℝ G (⨁ i, G i) f ∧ f [] = 0 ∧
      ∀ w i, degree i ≠ inputWeight w + a → f w i = 0 := by
  constructor
  · rintro ⟨D, ⟨hd, _, h₀, hf⟩, _⟩
    rw [← funext hf]
    refine ⟨wordLaw_of_linear ℝ G _ ((cogeneratorProjection ℝ G).comp D), ?_,
      (component_degree_iff G a _).mp hd.cogenerators⟩
    simp only [wordValue_nil, h₀, map_zero]
  · rintro ⟨hl, h₀, hd⟩
    let F := extendWords ℝ G (⨁ i, G i) ⟨f, hl⟩
    have he (w) : F (wordValue ℝ w) = f w := extendWords_apply ℝ G _ ⟨f, hl⟩ w
    have hF : HasWeightShift G a ((linearPart ℝ G).comp F) :=
      (component_degree_iff G a F).mpr fun w => by
        rw [he]
        exact hd w
    obtain ⟨D, ⟨hD, h, h₁, hc⟩, uniq⟩ :=
      existsUnique_coderivation G F hF ((he []).trans h₀)
    refine ⟨D, ⟨hD, h, h₁, fun w => (hc _).trans (he w)⟩, ?_⟩
    rintro E ⟨hE, h', h₂, hc'⟩
    have he' : (cogeneratorProjection ℝ G).comp E = F :=
      word_ext ℝ G _ fun w => (hc' w).trans (he w).symm
    exact uniq E ⟨hE, h', h₂, fun z => LinearMap.congr_fun he' z⟩

end GlobalResolutions.Kernel.CE
