module

public import GlobalResolutions.FunctionOriginal
public import GlobalResolutions.BarEdgeWords

@[expose] public section

/-!
# The finite bar identity for every word containing a function

The selected slot can be a structure insertion or a morphism. The
identity holds before any flatness or convergence argument.
-/

open GlobalResolutions.Kernel.Twist

namespace GlobalResolutions.Kernel.Bar

open FunctionWord

/-- A marked zero-form suffices, with no uniqueness or support assumption. -/
theorem function_word {p k : ℕ} {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] {P : Set E} {x : E}
    (m : Fin k → ℤ) (f : Input k → Forms E A p) (hf : ∀ j, SmoothForms P (f j)) (hx : x ∈ P)
    (hp : 0 < p) (z : ExpansionIndex p k) (i : Fin (blocks z.1).length) (hi : z.2 i = 0) :
    outputWord m f z x = inputWord m f z x := by
  cases p with
  | zero => omega
  | succ d =>
    by_cases hd : 0 < d
    · by_cases hc : Contributing z
      · exact supported_function_word m f z.1 z.2 i hi hc hf hx hd
      · exact (not_ne_iff.mp (mt (outputWord_support m f z hp) hc)).trans
          (not_ne_iff.mp (mt (inputWord_support m f z hp) hc)).symm
    have he : d = 0 := by omega
    subst d
    exact edge_word m f hf hx z

variable {d p k : ℕ} {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] {P : Set E} {x : E} (m : Fin k → ℤ)

open Operation in
/-- The same equality with the original signed traces in place of the unary group. -/
theorem function_word_boundary (f : Input k → Forms E A (d + 1)) (hf : ∀ j, SmoothForms P (f j))
    (hx : x ∈ P) (z : ExpansionIndex (d + 1) k) (i : Fin (blocks z.1).length) (hi : z.2 i = 0) :
    outputWord m f z x = -(unaryBoundary m f ⟨⟨z.1, i⟩, z.2⟩ x + binary.originalGroup m f z x) := by
  rw [function_word m f hf hx (Nat.succ_pos d) z i hi, inputWord,
    originalGroup_unary_boundary m f hf hx z i hi]

/-- Only words of strictly positive ordinary degrees in dimension at least two remain. -/
theorem sums_eq_of_positive [FiniteDimensional ℝ E] (f : Input k → Forms E A p)
    (hf : ∀ j, SmoothForms P (f j)) (hP : UniqueDiffOn ℝ P) (hx : x ∈ P)
    (hw : 2 ≤ p → ∀ z : ExpansionIndex p k, Contributing z → (∀ i, z.2 i ≠ 0) →
      outputWord m f z x = inputWord m f z x) :
    outputSum m f x = inputSum m f x := by
  apply sums_eq_of_contributing m f hf hP hx
  intro hp z hz
  by_cases hi : ∀ i, z.2 i ≠ 0
  · apply hw _ z hz hi
    by_contra! h
    have he : p = 1 := by omega
    subst p
    obtain ⟨i, hzero, _⟩ := hz.edge
    exact hi i hzero
  · push Not at hi
    obtain ⟨i, he⟩ := hi
    exact function_word m f hf hx hp z i he

end GlobalResolutions.Kernel.Bar
