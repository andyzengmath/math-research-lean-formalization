module

public import GlobalResolutions.InsertedScalar
public import GlobalResolutions.InsertedInputTerms

@[expose] public section

/-!
# Positive ordinary degrees with arbitrary insertions

Keep the total degree of each occurrence throughout. Factoring out the
bare suspension sign and the common crossing sign reduces the equality
to the scalar equation for the selected components.
-/

open GlobalResolutions.Kernel.Twist GlobalResolutions.Kernel.TimeShuffle

namespace GlobalResolutions.Kernel.Bar.Inserted

open FunctionWord

variable {d k : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    (m : Fin k → ℤ) (f : Input k → Forms E A (d + 1)) (j : Counts k)
    (a : Fin (blocks j).length → Fin (d + 2))

/-- Both changes of the word have the same common sign. -/
theorem input_expanded (x : E)
    (hr : ∀ i, (a i).val + 1 ≤ d + 1)
    (hj : ∀ i : Fin ((blocks j).length - 1), (a (first i)).val + (a (second i)).val ≤ d + 1) :
    inputWord m f ⟨j, a⟩ x =
      (-1 : ℝ) ^ bare m • (-1 : ℝ) ^ crossing (degrees (letters m f j a)) •
        scalarInput (table m f j a) x hr hj := by
  simp only [inputWord, neg_add, Operation.originalGroup, ← Finset.sum_neg_distrib,
    scalarInput, smul_add, Finset.smul_sum]
  exact congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun i _ => unary_term m f j a x i (hr i))
    (Finset.sum_congr rfl fun i _ => binary_term m f j a x i (hj i))

/-- Full faces and ordered products carry that same sign. -/
theorem output_expanded (x : E) (hn : 0 < (blocks j).length) :
    outputWord m f ⟨j, a⟩ x =
      (-1 : ℝ) ^ bare m • (-1 : ℝ) ^ crossing (degrees (letters m f j a)) •
        scalarOutput (table m f j a) x := by
  rw [outputWord, sub_eq_add_neg, fullFace_expanded m f j a hn x, cuts_expanded,
    scalarOutput, smul_add, smul_add]
  rfl

variable [CompleteSpace A] [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E} {x : E}

/-- Match the two actual finite sums before summing the insertions. -/
theorem positive_word (hf : ∀ i, SmoothForms P (f i)) (hx : x ∈ P)
    (hc : Contributing (p := d + 1) ⟨j, a⟩) (ha : ∀ i, a i ≠ 0) :
    outputWord m f ⟨j, a⟩ x = inputWord m f ⟨j, a⟩ x := by
  have hs (i) : SmoothForm P (chosen (table m f j a i)) := hf (input j i) (a i)
  rw [output_expanded m f j a x hc.1, input_expanded m f j a x (raise_bound hc ha)
    (join_bound hc ha), scalar_equation _ hc.1 hs hx (raise_bound hc ha) (join_bound hc ha)]

end GlobalResolutions.Kernel.Bar.Inserted
