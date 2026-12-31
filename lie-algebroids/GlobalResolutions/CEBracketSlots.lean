module

public import GlobalResolutions.CEBracketInputs

@[expose] public section

/-!
# Homogeneous tests for a family on the full direct sum
-/

open scoped TensorProduct DirectSum

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable (G : ℕ → Type*) [∀ i, AddCommGroup (G i)] [∀ i, Module ℝ (G i)]

variable {G} {l : List (⨁ i, G i) → ⨁ i, G i}

private theorem MultilinearLaw.extend_block (h : MultilinearLaw G l)
    (s : ℤ) (a b c d : List (⨁ i, G i))
    (he : ∀ w, l (a ++ (slotInputs G w ++ b)) = s • l (c ++ (slotInputs G w ++ d)))
    (v : List (⨁ i, G i)) :
    l (a ++ (v ++ b)) = s • l (c ++ (v ++ d)) := by
  suffices aux : ∀ u, l ((a ++ slotInputs G u) ++ (v ++ b)) =
      s • l ((c ++ slotInputs G u) ++ (v ++ d)) by
    simpa only [slotInputs, List.map_nil, List.append_nil] using aux []
  induction v with
  | nil =>
    intro u
    simpa only [List.append_assoc, List.nil_append] using he u
  | cons x v ih =>
    intro u
    induction x using DirectSum.induction_on with
    | zero => rw [List.cons_append, List.cons_append, h.zero, h.zero, smul_zero]
    | of i x =>
      have hi := ih (u ++ [⟨i, x⟩])
      rw [slotInputs, List.map_append, List.map_cons, List.map_nil] at hi
      simpa only [slotInputs, List.append_assoc, List.cons_append, List.nil_append] using hi
    | add x y hx hy =>
      simp only [List.cons_append, h.add, smul_add] at hx hy ⊢
      rw [hx, hy]

/-- It suffices to test interchange and output degree on homogeneous
tuples. The output condition at length zero forces the empty value. -/
theorem MultilinearLaw.bracketLaw_of_slots (h : MultilinearLaw G l)
    (hs : ∀ (u v : List (Σ i, G i)) i j (x : G i) (y : G j),
      l (slotInputs G (u ++ ⟨i, x⟩ :: ⟨j, y⟩ :: v)) =
        -koszul ((i : ℤ) * j) • l (slotInputs G (u ++ ⟨j, y⟩ :: ⟨i, x⟩ :: v)))
    (hd : ∀ (w : List (Σ i, G i)) (i : ℕ), (i : ℤ) ≠ (slotDegrees w).sum + w.length - 2 →
      l (slotInputs G w) i = 0) :
    BracketLaw G l := by
  refine ⟨h, ?_, ?_, hd⟩
  · apply DirectSum.ext
    intro i
    exact hd [] i (by
      simp only [slotDegrees, List.map_nil, List.sum_nil, List.length_nil, Nat.cast_zero]
      omega)
  · intro a b i j x y
    refine h.extend_block (-koszul ((i : ℤ) * j)) []
      (DirectSum.of G i x :: DirectSum.of G j y :: b) []
      (DirectSum.of G j y :: DirectSum.of G i x :: b) ?_ a
    intro u
    have he := h.extend_block (-koszul ((i : ℤ) * j))
      (slotInputs G u ++ [DirectSum.of G i x, DirectSum.of G j y]) []
      (slotInputs G u ++ [DirectSum.of G j y, DirectSum.of G i x]) []
    simp only [slotInputs, List.append_nil, List.append_assoc, List.cons_append,
      List.nil_append] at he
    apply he
    intro v
    simpa only [slotInputs, List.map_append, List.map_cons] using hs u v i j x y

end GlobalResolutions.Kernel.CE
