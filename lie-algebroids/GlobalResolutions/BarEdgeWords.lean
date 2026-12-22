module

public import GlobalResolutions.BarEdgeBoundary
public import GlobalResolutions.BarEdgeDerivative
public import GlobalResolutions.BarEdgeInput
public import GlobalResolutions.BarEdgeOutput
public import GlobalResolutions.BarRearrange

@[expose] public section

/-!
# The signed finite word identity in dimension one

On the original homogeneous assignment exactly one slot has degree zero.
The ordered boundary formula identifies the differential and its two
neighboring mergers with the endpoint terms. This precedes flatness.
-/

open GlobalResolutions.Kernel.Twist

namespace GlobalResolutions.Kernel.Bar

variable {k : ℕ}

/-- For an edge the degree equation alone selects the function slot. -/
theorem Contributing.edge {z : ExpansionIndex 1 k} (h : Contributing z) :
    ∃ i, z.2 i = 0 ∧ ∀ b, b ≠ i → z.2 b = 1 := by
  have hsum : ∑ i, ((z.2 i).val + if z.2 i = 0 then 1 else 0) = (blocks z.1).length := by
    calc
      _ = ∑ _i : Fin (blocks z.1).length, 1 :=
        Finset.sum_congr rfl fun i _ => by
          by_cases he : z.2 i = 0
          · simp [he]
          · rw [ite_eq_right he, Fin.eq_one_of_ne_zero _ he]
            rfl
      _ = _ := by simp
  rw [Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id] at hsum
  have hcard : (Finset.univ.filter fun i => z.2 i = 0).card = 1 := by
    have := h.2.1
    omega
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hcard
  have hzero (b) : z.2 b = 0 ↔ b = i := by
    simpa using Finset.ext_iff.mp hi b
  exact ⟨i, (hzero i).mpr rfl, fun b hb => Fin.eq_one_of_ne_zero _ (mt (hzero b).mp hb)⟩

variable {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    {P : Set E} {x : E} (m : Fin k → ℤ) (f : Input k → Forms E A 1)
    (hf : ∀ i, SmoothForms P (f i)) (hx : x ∈ P)

include hf hx

open Edge in
/-- Every original homogeneous assignment, including the empty and vanishing cases. -/
theorem edge_word (z : ExpansionIndex 1 k) :
    outputWord m f z x = inputWord m f z x := by
  by_cases h : Contributing z
  · obtain ⟨i, hi, ha⟩ := h.edge
    rw [outputWord_edge m f z.1 z.2 i hi ha, inputWord_edge m f z.1 z.2 i hi ha]
    exact congrArg ((-1 : ℝ) ^ (bare m + prefixDegree m z.1 i.val) • ·)
      (integral_boundary _ _ _ _ (fun v hv =>
        continuousOn_letters hf hx z.1 v (List.mem_of_mem_take hv)) (fun v hv =>
        continuousOn_letters hf hx z.1 v (List.mem_of_mem_drop hv))
          (continuousOn_factor ((hf _).differentialPiece 0) hx)
          (hasDerivWithinAt_value (hf _) hx)).symm
  · exact (not_ne_iff.mp (mt (outputWord_support m f z Nat.zero_lt_one) h)).trans
      (not_ne_iff.mp (mt (inputWord_support m f z Nat.zero_lt_one) h)).symm

/-- Sum over all insertion histories and form degrees, before using flatness. -/
theorem edge_sums [FiniteDimensional ℝ E] (hP : UniqueDiffOn ℝ P) :
    outputSum m f x = inputSum m f x :=
  sums_eq_of_words m f hf hP hx (edge_word m f hf hx)

end GlobalResolutions.Kernel.Bar
