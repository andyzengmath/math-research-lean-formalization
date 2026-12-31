module

public import GlobalResolutions.InsertedPositive
public import GlobalResolutions.InsertedVertex
public import GlobalResolutions.BarSimplexEquations

@[expose] public section

/-!
# The graded inserted word identity in every dimension

The finite equality holds for all assignments. Normal convergence permits
summation. Flatness is used only in the passage to the cochain equation.
-/

open GlobalResolutions.Kernel.Twist

namespace GlobalResolutions.Kernel.Bar

variable {p q k : ℕ} {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    {P : Set E} {x : E} (m : Fin k → ℤ) (f : Input k → Forms E A p)
    (hf : ∀ i, SmoothForms P (f i)) (hx : x ∈ P)

include hf hx

/-- The two homogeneous expressions agree for every choice of insertion counts
and ordinary degrees, before summing and without a flatness hypothesis. -/
theorem inserted_word (z : ExpansionIndex p k) :
    outputWord m f z x = inputWord m f z x := by
  cases p with
  | zero => exact Inserted.vertex_word m f x z
  | succ d =>
    by_cases hc : Contributing z
    · by_cases ha : ∀ i, z.2 i ≠ 0
      · exact Inserted.positive_word m f z.1 z.2 hf hx hc ha
      · push Not at ha
        obtain ⟨i, hi⟩ := ha
        exact function_word m f hf hx (Nat.succ_pos d) z i hi
    · exact (not_ne_iff.mp (mt (outputWord_support m f z (Nat.succ_pos d)) hc)).trans
        (not_ne_iff.mp (mt (inputWord_support m f z (Nat.succ_pos d)) hc)).symm

theorem faceWordIdentities : FaceWordIdentities m f x :=
  fun e _ z _ => inserted_word m _ (fun i => (hf i).pull e) hx z

/-- Sum the homogeneous identities first over the degrees at fixed counts. -/
theorem groups_eq (j : Counts k) : outputGroup m f j x = inputGroup m f j x := by
  rw [outputGroup_eq_sum, inputGroup_eq_sum m f hf j hx]
  exact Finset.sum_congr rfl fun _ _ => inserted_word m f hf hx _

variable [FiniteDimensional ℝ E] (hP : UniqueDiffOn ℝ P) (hflat : FlatAt f x)

include hP

/-- Pass to the two normally convergent insertion series. -/
theorem sums_eq : outputSum m f x = inputSum m f x :=
  sums_eq_of_words m f hf hP hx (inserted_word m f hf hx)

include hflat

/-- Flatness of the inserted objects leaves just the Hom and composition terms. -/
theorem cochain_equation_of_flat :
    targetCochain m f x = homCochain m f x + compositionCochain m f x :=
  cochain_equation m f hf hP hx hflat (faceWordIdentities m f hf hx)

/-- Evaluation along an arbitrary simplex operator, including a repeated vertex. -/
theorem simplex_equation_of_flat (σ : SimplexMap p q) :
    outputSum m (fun i => σ.pull (f i)) x =
      homTerms m (fun i => σ.pull (f i)) x + compositionTerms m (fun i => σ.pull (f i)) x :=
  FaceWordIdentities.equation (faceWordIdentities m f hf hx) hf hP hx hflat σ

end GlobalResolutions.Kernel.Bar
