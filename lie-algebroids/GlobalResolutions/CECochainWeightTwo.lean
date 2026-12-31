module

public import GlobalResolutions.CECochainDegree
public import GlobalResolutions.CEWordBounds
public import GlobalResolutions.CELinearPart

@[expose] public section

/-!
# Testing a cochain of weight two on short words
-/

open scoped TensorProduct DirectSum

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable (G : ℕ → Type*) [∀ i, AddCommGroup (G i)] [∀ i, Module ℝ (G i)]

variable {G} {V : Type*} [AddCommGroup V] [Module ℝ V]
    {f : Split ℝ G →ₗ[ℝ] V}

/-- Only one letter from slot one or two letters from slot zero can
have weight two. Testing every linear part allows mixed unary inputs. -/
theorem CochainDegree.two_eq_zero (hf : CochainDegree G 2 f) :
    f = 0 ↔
      (∀ x, f (linearPart ℝ G x) = 0) ∧
      ∀ x y, f (symbol ℝ G 0 x * symbol ℝ G 0 y) = 0 := by
  constructor
  · rintro rfl
    exact ⟨fun _ => rfl, fun _ _ => rfl⟩
  rintro ⟨h₁, h₂⟩
  apply LinearMap.ext
  intro z
  change f z = 0
  induction z using word_induction ℝ G with
  | smul a hx => rw [map_smul, hx, smul_zero]
  | add hx hy => rw [map_add, hx, hy, add_zero]
  | words w =>
    by_cases e : (2 : ℤ) = inputWeight w
    · have hlen := inputWeight_ge_length w
      rcases w with _ | ⟨⟨i, x⟩, _ | ⟨⟨j, y⟩, w⟩⟩
      · simp [inputWeight] at e
      · rw [wordValue_cons, wordValue_nil, mul_one, ← linearPart_of]
        exact h₁ _
      · simp only [List.length_cons] at hlen
        have hw : w = [] := List.length_eq_zero_iff.mp (by omega)
        subst w
        simp only [inputWeight, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          degree] at e
        have hi : i = 0 := by omega
        have hj : j = 0 := by omega
        subst i
        subst j
        rw [wordValue_cons, wordValue_cons, wordValue_nil, mul_one, h₂]
    · exact hf (wordValue_homogeneous ℝ w) e

end GlobalResolutions.Kernel.CE
