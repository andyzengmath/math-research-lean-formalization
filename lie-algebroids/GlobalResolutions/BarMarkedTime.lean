module

public import GlobalResolutions.MarkedTerm

@[expose] public section

/-!
# The only differential that can contribute in a word containing a function

Operating away from a degree-zero slot leaves that slot in the new
word. Its time direction then forces vanishing. This applies to
mergers as well as differentials.
-/

open GlobalResolutions.Kernel.Twist

namespace GlobalResolutions.Kernel.Bar.Operation

variable {k d : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    (m : Fin k → ℤ) (f : Input k → Forms E A (d + 1))

/-- A retained zero-form cannot contribute in positive simplex dimension. -/
theorem original_zero_of_outside (o : Operation) (u : Original (d + 1) k o.removed)
    (i : Fin (blocks u.1.1).length) (hi : u.2 i = 0)
    (hout : i.val < u.1.2.val ∨ u.1.2.val + o.removed < i.val) (x : E) :
    o.original m f u x = 0 := by
  refine Finset.sum_eq_zero fun a _ => ?_
  let r := u.1.assignments (Fin (d + 2)) (u.2, a)
  have hz : (0 : Fin (d + 2)) ∈ List.ofFn r.1 := by
    unfold r
    rw [u.1.assignments_result u.2 a]
    rcases hout with h | h
    · refine List.mem_append_left _ (List.mem_take_iff_getElem.mpr
        ⟨i.val, by rw [List.length_ofFn]; omega, ?_⟩)
      rw [List.getElem_ofFn]
      exact hi
    · let b := u.1.2.val + (o.removed + 1)
      refine List.mem_append_right _ (List.mem_cons_of_mem a
        (List.mem_drop_iff_getElem.mpr ⟨i.val - b, by rw [List.length_ofFn]; dsimp [b]; omega, ?_⟩))
      rw [List.getElem_ofFn]
      exact (congrArg u.2 (Fin.ext (by dsimp [b]; omega) :
        (⟨b + (i.val - b), by dsimp [b]; omega⟩ : Fin (blocks u.1.1).length) = i)).trans hi
  obtain ⟨j, hj⟩ := List.mem_ofFn.mp hz
  by_contra hn
  have hs := expanded_support (o.newDegrees m u.1.change)
    (o.pieceInputs m f u.1.change r.2) ⟨u.1.result, r.1⟩ (x := x) (by
      intro h
      exact hn ((congrArg ((-1 : ℝ) ^ o.sign m u.1.change • ·) h).trans (smul_zero _)))
  exact hs.2.2 (Nat.succ_pos d) j hj

/-- All positions of the differential sum, with the input degrees fixed
before the operation. No support or uniqueness premise is needed. -/
theorem originalGroup_unary_boundary [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace A]
    {P : Set E} {x : E} (hf : ∀ j, SmoothForms P (f j)) (hx : x ∈ P)
    (z : ExpansionIndex (d + 1) k) (i : Fin (blocks z.1).length) (h : z.2 i = 0) :
    unary.originalGroup m f z x = unaryBoundary m f ⟨⟨z.1, i⟩, z.2⟩ x := by
  let j : Fin ((blocks z.1).length - unary.removed) := i
  let u : Original (d + 1) k unary.removed := ⟨⟨z.1, j⟩, z.2⟩
  trans unary.original m f u x
  · refine Fintype.sum_eq_single j fun l hl => ?_
    apply original_zero_of_outside m f unary _ i h
    have hn : l.val ≠ i.val := fun e => hl (Fin.ext e)
    change i.val < l.val ∨ l.val + 0 < i.val
    omega
  · apply original_unary_boundary m f hf hx
    have he := getElem_congr (unary.operandDegrees_list u) (rfl : 0 = 0)
      (by rw [List.length_ofFn]; decide)
    rw [List.getElem_ofFn, List.getElem_take, List.getElem_drop, List.getElem_ofFn] at he
    exact he.trans h

end GlobalResolutions.Kernel.Bar.Operation
