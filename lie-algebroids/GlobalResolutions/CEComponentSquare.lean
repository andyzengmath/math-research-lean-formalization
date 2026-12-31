module

public import GlobalResolutions.CECoderivationWords
public import GlobalResolutions.CECoderivationProjection

@[expose] public section

/-!
# The component of the square on ordered words
-/

open scoped TensorProduct DirectSum

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable (G : ℕ → Type*) [∀ i, AddCommGroup (G i)] [∀ i, Module ℝ (G i)]

variable (F : Split ℝ G →ₗ[ℝ] (⨁ i, G i))

theorem cogeneratorProjection_coderivationLift_sq (z : Split ℝ G) :
    cogeneratorProjection ℝ G ((coderivationLift G F ^ 2) z) =
      F (coderivationLift G F z) := by
  rw [pow_two]
  exact cogeneratorProjection_coderivationLift G F _

/-- The signed insertion sum. The all-false cut contributes zero whenever
the component vanishes on the empty word. -/
theorem cogeneratorProjection_coderivationLift_sq_word {n : ℕ} (w : Fin n → Σ i, G i) :
    cogeneratorProjection ℝ G ((coderivationLift G F ^ 2) (word ℝ w)) =
      ∑ c : Fin n → Bool, koszul (cross w c) •
        F (linearPart ℝ G (F (leftWord ℝ w c)) * rightWord ℝ w c) := by
  rw [cogeneratorProjection_coderivationLift_sq, coderivationLift_word]
  simp only [map_sum, map_zsmul]

/-- With positive-arity components the inner insertion chooses at
least one position. This also gives the empty sum when `n = 0`. -/
theorem cogeneratorProjection_coderivationLift_sq_positive (h₀ : F 1 = 0)
    {n : ℕ} (w : Fin n → Σ i, G i) :
    cogeneratorProjection ℝ G ((coderivationLift G F ^ 2) (word ℝ w)) =
      ∑ c ∈ (Finset.univ : Finset (Fin n → Bool)).erase (fun _ => false),
        koszul (cross w c) • F (linearPart ℝ G (F (leftWord ℝ w c)) * rightWord ℝ w c) := by
  rw [cogeneratorProjection_coderivationLift_sq_word]
  symm
  refine Finset.sum_subset (Finset.erase_subset _ _) ?_
  intro c hc he
  obtain rfl : c = fun _ => false := by_contra fun h => he (Finset.mem_erase.mpr ⟨h, hc⟩)
  have hl : leftWord ℝ w (fun _ => false) = 1 := by simp [leftWord]
  rw [hl, h₀, map_zero, zero_mul, map_zero, smul_zero]

end GlobalResolutions.Kernel.CE
