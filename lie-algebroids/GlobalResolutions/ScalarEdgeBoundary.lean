module

public import GlobalResolutions.ScalarEdgeSigns
public import GlobalResolutions.ScalarEdgeEnds
public import GlobalResolutions.BarEdgeBoundary

@[expose] public section

/-!
# The signed source sum on an edge

Apply the ordered integral identity at each slot. Reindexing the
two neighboring terms recovers the signed sum of adjacent wedges.
-/

open Set

namespace GlobalResolutions.Kernel.TimeShuffle.Raw.Edge

variable {n : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {q : Fin (n + 1) → ℕ}

theorem differentiated_integral (f : ∀ i, Coefficient E A 0 (q i)) (x : E)
    (i : Fin (n + 1)) :
    wordIntegral (differentiated f i) x = Bar.Edge.integral
      (before (factors f x) i ++
        one (Bar.exteriorDerivative (f i)) x :: after (factors f x) i) := by
  rw [wordIntegral_eq, replace_list (factors f x) _ i (fun _ h => factors_differentiated_ne f x h),
    factors_differentiated]

variable [CompleteSpace A] [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E} {x : E}
    {f : ∀ i, Coefficient E A 0 (q i)} (hf : ∀ i, Bar.SmoothForm P (f i)) (hx : x ∈ P)

include hf hx

/-- Ordered integration by parts at one slot, with its two adjacent products. -/
theorem slot_boundary (i : Fin (n + 1)) :
    wordIntegral (differentiated f i) x + (upper f x i - lower f x i) = ends f x i := by
  have hc (u : ℝ → A) (hu : u ∈ List.ofFn (factors f x)) : ContinuousOn u (Icc 0 1) := by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hu
    exact continuous_one (hf j) hx
  rw [differentiated_integral, ← add_sub_assoc]
  exact Bar.Edge.integral_boundary _ (value (f i) x) _ _
    (fun u hu => hc u (List.mem_of_mem_take hu))
    (fun u hu => hc u (List.mem_of_mem_drop hu))
    (continuous_one (hf i).exteriorDerivative hx) (derivative_value (hf i) hx)

/-- After summation only the two outside ends remain. -/
theorem source :
    (∑ i, (-1 : ℝ) ^ suspendedPrefix q i • wordIntegral (differentiated f i) x) +
      (∑ i : Fin n, (-1 : ℝ) ^ suspendedPrefix q i.succ • wordIntegral (mergedWord f i) x) =
    -Endpoint.firstProduct f x +
      (-1 : ℝ) ^ suspendedPrefix q (Fin.last n) • Endpoint.lastProduct f x := by
  rw [sum_mergers, ← Finset.sum_add_distrib, ← sum_ends]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← smul_add, slot_boundary hf hx]

end GlobalResolutions.Kernel.TimeShuffle.Raw.Edge
