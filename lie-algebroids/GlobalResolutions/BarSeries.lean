module

public import GlobalResolutions.BarCuts
public import GlobalResolutions.BarFaces
public import GlobalResolutions.BarNormal
public import GlobalResolutions.TwistExpansion
public import GlobalResolutions.TwistVertices

@[expose] public section

/-!
# Inserted words in every simplex dimension

A vertex evaluates a unary zero-form. In positive dimension the kernel
integrates the signed homogeneous components. Both cases allow arbitrary
finite partial sums before or after grouping the choices of form degree.
-/

open GlobalResolutions.Kernel.Twist
open Set

noncomputable section

namespace GlobalResolutions.Kernel.Bar

variable {p k : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    (m : Fin k → ℤ) (f : Input k → Forms E A p)

/-- One inserted word, with the empty word assigned zero in all dimensions. -/
def word : Counts k → E → A :=
  match p, f with
  | 0, g => vertexTerm m (fun i x => g i 0 (x, 0) ![])
  | _ + 1, g => blockTerm m g

theorem word_zero (f : Input k → Forms E A 0) :
    word m f = vertexTerm m (fun i x => f i 0 (x, 0) ![]) := rfl

theorem word_succ (f : Input k → Forms E A (p + 1)) :
    word m f = blockTerm m f := rfl

theorem word_empty (j : Counts k) (hj : (blocks j).length = 0) : word m f j = 0 := by
  funext x
  cases p with
  | zero => rw [word_zero, vertexTerm, dite_eq_right (by omega)]; rfl
  | succ p => rw [word_succ, blockTerm, fullWord, ite_eq_right (by omega)]; rfl

/-- The unsuspended Taylor series before adding the object edge unit. -/
def series (x : E) : A := ∑' j, word m f j x

/-- Independent form degrees, including zero, for every slot in the word. -/
abbrev ExpansionIndex (p k : ℕ) :=
  Σ j : Counts k, Fin (blocks j).length → Fin (p + 1)

/-- At a vertex there is a unique assignment of form degrees. -/
def expanded : ExpansionIndex p k → E → A :=
  match p, f with
  | 0, g => fun z => word m g z.1
  | _ + 1, g => contribution m g

theorem expanded_zero (f : Input k → Forms E A 0) (z : ExpansionIndex 0 k) :
    expanded m f z = word m f z.1 := rfl

theorem expanded_succ (f : Input k → Forms E A (p + 1)) :
    expanded m f = contribution m f := rfl

theorem word_eq_sum (j : Counts k) (x : E) :
    word m f j x = ∑ a : Fin (blocks j).length → Fin (p + 1), expanded m f ⟨j, a⟩ x := by
  cases p with
  | zero =>
    exact (Fintype.sum_unique
      (fun a : Fin (blocks j).length → Fin 1 => expanded m f ⟨j, a⟩ x)).symm
  | succ p =>
    by_cases h : 0 < (blocks j).length <;>
      simp only [word_succ, blockTerm, fullWord, expanded_succ, contribution, h, ↓reduceIte,
        Finset.sum_const_zero]

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [CompleteSpace A] {P : Set E} (hf : ∀ i, SmoothForms P (f i)) (hP : UniqueDiffOn ℝ P)

include hf hP

theorem normal_series : Normal P (word m f) (series m f) := by
  cases p with
  | zero =>
    let g := fun i x => f i 0 (x, 0) ![]
    obtain ⟨V, h⟩ : ∃ V, Normal P (vertexTerm m g) V := by
      rcases k with _ | _ | k
      · exact ⟨_, normal_vertex_object m g (hf (.inl 0)).at_zero⟩
      · exact ⟨_, normal_vertex_unary m g (hf (.inr 0)).at_zero⟩
      · exact ⟨_, normal_vertex_higher m g (by omega)⟩
    exact h.congr_total h.eqOn_tsum
  | succ p => exact normal_taylor m f (smooth_positive hf) hP

/-- Both sides of a cut can be restricted to nonempty words. -/
theorem normal_nonempty :
    Normal P (fun j : NonemptyCounts k => word m f j.val) (series m f) :=
  (normal_series m f hf hP).subtype (fun j => 0 < (blocks j).length)
    (fun j h => word_empty m f j (Nat.eq_zero_of_not_pos h))

/-- Normal convergence before dropping zero terms or grouping components. -/
theorem normal_expanded : Normal P (expanded m f) (series m f) := by
  cases p with
  | zero =>
    exact (normal_series m f hf hP).reindex
      (Equiv.sigmaUnique (Counts k) (fun j => Fin (blocks j).length → Fin 1))
      (expanded m f) (fun _ => rfl)
  | succ p => exact normal_expansion m f (smooth_positive hf) hP

end GlobalResolutions.Kernel.Bar
