module

public import GlobalResolutions.CEComponentSquare
public import GlobalResolutions.CECoderivationCharacterization
public import GlobalResolutions.CECoderivationSquare

@[expose] public section

/-!
# Detecting the square by its cogenerator component
-/

open scoped TensorProduct DirectSum

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable (G : ℕ → Type*) [∀ i, AddCommGroup (G i)] [∀ i, Module ℝ (G i)]

variable {G} {a : ℤ} {D : Module.End ℝ (Split ℝ G)}

theorem CoderivationLaw.sq_eq_zero_iff (h : CoderivationLaw G a D)
    (hD : HasWeightShift G a D) (ha : Odd a) :
    D ^ 2 = 0 ↔ ∀ z, cogeneratorProjection ℝ G (D (D z)) = 0 := by
  rw [pow_two]
  exact (h.square hD ha).eq_zero_iff

theorem CoderivationLaw.sq_eq_zero_iff_word (h : CoderivationLaw G a D)
    (hD : HasWeightShift G a D) (ha : Odd a) :
    D ^ 2 = 0 ↔ ∀ (n : ℕ) (w : Fin n → Σ i, G i),
      cogeneratorProjection ℝ G ((D ^ 2) (word ℝ w)) = 0 := by
  constructor
  · intro he n w
    rw [he, LinearMap.zero_apply, map_zero]
  · intro hw
    have hh : (cogeneratorProjection ℝ G).comp (D ^ 2) = 0 := by
      apply word_ext ℝ G (⨁ i, G i)
      intro w
      rw [LinearMap.comp_apply, LinearMap.zero_apply, ← word_get ℝ w]
      exact hw _ _
    rw [pow_two] at hh
    exact (h.sq_eq_zero_iff hD ha).mpr fun z => LinearMap.congr_fun hh z

variable (G) (F : Split ℝ G →ₗ[ℝ] (⨁ i, G i))

theorem coderivationLift_sq_eq_zero_iff (hF : HasWeightShift G a ((linearPart ℝ G).comp F))
    (ha : Odd a) :
    coderivationLift G F ^ 2 = 0 ↔ ∀ (n : ℕ) (w : Fin n → Σ i, G i),
      (∑ c : Fin n → Bool, koszul (cross w c) •
        F (linearPart ℝ G (F (leftWord ℝ w c)) * rightWord ℝ w c)) = 0 := by
  rw [(coderivationLaw_coderivationLift G F hF).sq_eq_zero_iff_word
    (hasWeightShift_coderivationLift G F hF) ha]
  simp only [cogeneratorProjection_coderivationLift_sq_word]

end GlobalResolutions.Kernel.CE
