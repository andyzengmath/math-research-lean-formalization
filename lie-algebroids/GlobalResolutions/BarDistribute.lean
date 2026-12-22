module

public import GlobalResolutions.BarSeries
public import GlobalResolutions.BarLinearity

@[expose] public section

/-!
# A marked finite sum in every simplex dimension

At a vertex only the unary word survives, and the marked input is its
single letter. In positive dimension the same expansion holds inside
each signed integral with its given assignment of form degrees.
-/

open GlobalResolutions.Kernel.Twist

namespace GlobalResolutions.Kernel.Bar

variable {B E A : Type*} [Fintype B] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedRing A] [NormedAlgebra ℝ A] {p k : ℕ} {P : Set E} {x : E}

theorem word_sum_input (m : Fin k → ℤ) (j : Counts k) (a : Fin k)
    (f : Input k → Forms E A p) (g : B → Input k → Forms E A p)
    (hg : ∀ s i, SmoothForms P (g s i)) (he : ∀ i, i ≠ .inr a → ∀ s, g s i = f i)
    (hs : f (.inr a) = ∑ s, g s (.inr a))
    (hu : ∃! r, input j r = .inr a) (hx : x ∈ P) :
    word m f j x = ∑ s, word m (g s) j x := by
  cases p with
  | zero =>
    by_cases h : (blocks j).length = 1
    · have hmark (r : Fin (blocks j).length) : input j r = .inr a := by
        obtain ⟨s, hs'⟩ := hu.exists
        rw [show r = s by omega, hs']
      simp only [word_zero, vertexTerm, dite_eq_left h, hmark, hs, Finset.sum_apply,
        sum_apply, Finset.smul_sum]
    · simp only [word_zero, vertexTerm, dite_eq_right h, Finset.sum_const_zero]
  | succ d =>
    exact blockTerm_sum_input m j a f g (fun s => smooth_positive (hg s)) he hs hu hx

theorem expanded_sum_input (m : Fin k → ℤ) (j : Counts k) (a : Fin k)
    (b : Fin (blocks j).length → Fin (p + 1))
    (f : Input k → Forms E A p) (g : B → Input k → Forms E A p)
    (hg : ∀ s i, SmoothForms P (g s i)) (he : ∀ i, i ≠ .inr a → ∀ s, g s i = f i)
    (hs : f (.inr a) = ∑ s, g s (.inr a))
    (hu : ∃! r, input j r = .inr a) (hx : x ∈ P) :
    expanded m f ⟨j, b⟩ x = ∑ s, expanded m (g s) ⟨j, b⟩ x := by
  cases p with
  | zero => exact word_sum_input m j a f g hg he hs hu hx
  | succ d =>
    have hn : 0 < (blocks j).length := hu.exists.choose.pos
    simp only [expanded_succ, contribution, ite_eq_left hn]
    exact rawTerm_sum_input (input j) (slotDegree j m) (chi j m) (.inr a) b f g
      (fun s => smooth_positive (hg s)) he hs hu hx

end GlobalResolutions.Kernel.Bar
