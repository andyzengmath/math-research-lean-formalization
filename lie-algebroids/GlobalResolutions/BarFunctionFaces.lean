module

public import GlobalResolutions.BarFunctionWords
public import GlobalResolutions.BarEdgeEquations

@[expose] public section

/-!
# The remaining face equations

The original form degrees are fixed before the bar differential.
On a triangle the remaining assignments consist entirely of one-forms.
-/

open GlobalResolutions.Kernel.Twist

namespace GlobalResolutions.Kernel.Bar

variable {p k : ℕ} {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] {P : Set E} {x : E}
    (m : Fin k → ℤ) (f : Input k → Forms E A p)

/-- Reduction on all injective faces, including the whole simplex. -/
theorem faceWordIdentities_iff_positive (hf : ∀ i, SmoothForms P (f i)) (hx : x ∈ P) :
    FaceWordIdentities m f x ↔
      ∀ {q : ℕ} (e : Face p q), 2 ≤ q → ∀ z : ExpansionIndex q k, Contributing z →
        (∀ i, z.2 i ≠ 0) →
        outputWord m (fun i => e.pull (f i)) z x = inputWord m (fun i => e.pull (f i)) z x := by
  rw [faceWordIdentities_iff_higher m f hf hx]
  refine ⟨fun h _ e he z hz _ => h e he z hz, ?_⟩
  intro h q e hq z hz
  by_cases ha : ∀ i, z.2 i ≠ 0
  · exact h e hq z hz ha
  · push Not at ha
    obtain ⟨i, hi⟩ := ha
    exact function_word m _ (fun b => (hf b).pull e) hx (by omega) z i hi

/-- The excess form degree over the number of slots is the dimension minus two. -/
theorem Contributing.excess {z : ExpansionIndex p k} (h : Contributing z)
    (ha : ∀ i, z.2 i ≠ 0) :
    (∑ i, ((z.2 i).val - 1)) + 2 = p := by
  have he : (∑ i, ((z.2 i).val - 1)) + (blocks z.1).length = ∑ i, (z.2 i).val := by
    calc
      _ = (∑ i, ((z.2 i).val - 1)) + ∑ _ : Fin (blocks z.1).length, 1 := by simp
      _ = _ := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel
          (Nat.one_le_iff_ne_zero.mpr (fun hi => ha i (Fin.ext hi)))
  have := h.2.1
  omega

theorem Contributing.triangle {z : ExpansionIndex 2 k} (h : Contributing z)
    (ha : ∀ i, z.2 i ≠ 0) (i : Fin (blocks z.1).length) : z.2 i = 1 := by
  have he := h.excess ha
  have hle := Finset.single_le_sum (f := fun j => (z.2 j).val - 1)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have hn : (z.2 i).val ≠ 0 := fun e => ha i (Fin.ext e)
  apply Fin.ext
  rw [Fin.val_one]
  omega

end GlobalResolutions.Kernel.Bar
