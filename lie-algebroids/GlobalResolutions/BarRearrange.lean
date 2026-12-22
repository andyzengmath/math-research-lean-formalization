module

public import GlobalResolutions.BarSurplus
public import GlobalResolutions.BarOutputDegree
public import GlobalResolutions.BarVertexCuts
public import GlobalResolutions.BarSums

@[expose] public section

/-!
# Reduction to the contributing homogeneous words

The bar equation at a vertex follows by finite evaluation. In positive
dimension one needs the finite identity only on nonempty words with
the required degree and at most one zero-form. Both sides at all
other assignments vanish separately.
-/

open GlobalResolutions.Kernel.Twist

namespace GlobalResolutions.Kernel.Bar

variable {k p : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    (m : Fin k → ℤ)

theorem sums_eq_vertex (f : Input k → Forms E A 0) (x : E) :
    outputSum m f x = inputSum m f x := by
  rw [outputSum, inputSum, Operation.unary_total_vertex, allCuts_vertex_eq_binary_total]
  simp [fullFaces]

/-- Necessary conditions on the original word before applying any operation. -/
def Contributing (z : ExpansionIndex p k) : Prop :=
  0 < (blocks z.1).length ∧
  (∑ i, (z.2 i).val) + 2 = (blocks z.1).length + p ∧
  (List.ofFn z.2).count 0 ≤ 1

variable (f : Input k → Forms E A p) (z : ExpansionIndex p k) {x : E}

theorem Operation.originalGroup_support (o : Operation) (hp : 0 < p)
    (h : o.originalGroup m f z x ≠ 0) : Contributing z := by
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hdeg := o.original_support m f ⟨⟨z.1, i⟩, z.2⟩ hi
  exact ⟨lt_of_lt_of_le i.pos (Nat.sub_le _ _), hdeg.1, hdeg.2.2 hp⟩

theorem inputWord_support (hp : 0 < p) (h : inputWord m f z x ≠ 0) : Contributing z := by
  by_cases hu : Operation.unary.originalGroup m f z x = 0
  · rw [inputWord, hu, zero_add, neg_ne_zero] at h
    exact Operation.binary.originalGroup_support m f z hp h
  · exact Operation.unary.originalGroup_support m f z hp hu

private theorem face_nonempty {r : ℕ} (f : Input k → Forms E A (r + 1))
    (i : Fin (r + 2)) (z : ExpansionIndex (r + 1) k)
    (h : originalFaceTerm m f (i, z) x ≠ 0) : 0 < (blocks z.1).length := by
  by_contra! he
  have hn : (blocks z.1).length = 0 := Nat.eq_zero_of_le_zero he
  cases r <;> simp [originalFaceTerm, Face.originalExpanded, hn] at h

theorem outputWord_support (hp : 0 < p) (h : outputWord m f z x ≠ 0) : Contributing z := by
  by_cases hc : cutOriginalGroup m f z x = 0
  · rw [outputWord, hc, sub_zero] at h
    obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    cases p with
    | zero => omega
    | succ r =>
      have hs := originalFaceTerm_support m f (i, z) hi
      refine ⟨face_nonempty m f i z hi, hs.1, ?_⟩
      simp only [hs.2.2]
      split <;> omega
  · have hs := cutOriginalGroup_support m f z hc
    obtain ⟨r, _, hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
    obtain ⟨i, _, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hr
    exact ⟨lt_of_lt_of_le i.pos (Nat.sub_le _ _), hs.1, hs.2.2 hp⟩

/-- The remaining finite-dimensional identity suffices for the signed
equation of the two actual sums. -/
theorem sums_eq_of_contributing [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace A] {P : Set E} (hf : ∀ i, SmoothForms P (f i))
    (hP : UniqueDiffOn ℝ P) (hx : x ∈ P)
    (hw : 0 < p → ∀ z, Contributing z → outputWord m f z x = inputWord m f z x) :
    outputSum m f x = inputSum m f x := by
  by_cases hp : 0 < p
  · apply sums_eq_of_words m f hf hP hx
    intro u
    by_cases hu : Contributing u
    · exact hw hp u hu
    · exact (not_ne_iff.mp (mt (outputWord_support m f u hp) hu)).trans
        (not_ne_iff.mp (mt (inputWord_support m f u hp) hu)).symm
  · have : p = 0 := by omega
    subst p
    exact sums_eq_vertex m f x

end GlobalResolutions.Kernel.Bar
