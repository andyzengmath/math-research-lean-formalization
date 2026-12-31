module

public import GlobalResolutions.CollisionRefinement

@[expose] public section

/-!
# Inversions at a collision

Folding adjacent rows preserves every comparison except the one between
those two rows. Their crossings supply exactly the local wedge sign.
-/

namespace GlobalResolutions.Kernel.TimeShuffle.Raw.Refines

private theorem sum_rows {N m : ℕ} {q : Fin N → ℕ} (e : Assignment q m)
    (p : Fin N → Fin N → Prop) [DecidableRel p] :
    (∑ j, ∑ k, if p j k then rowCrossings e j k else 0) =
      ∑ x : Σ j, Fin (q j), ∑ y : Σ k, Fin (q k),
        if p x.1 y.1 ∧ finSumFinEquiv (e y) < finSumFinEquiv (e x) then 1 else 0 := by
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp_rw [Fintype.sum_sigma]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hp : p j k
  · simp only [hp, true_and, ite_true]
    rfl
  · simp [hp]

variable {n m : ℕ} {q : Fin (n + 1) → ℕ} {i : Fin n} {e : Assignment q m}
    {u : Assignment (mergedDegree q i) (m + 1)}
    {s : Bar.BlockShuffle (q i.castSucc) (q i.succ)}
    (h : Refines i e u s)

include h

private theorem folded_sum (hu : Increasing u) :
    inversions u =
      ∑ j, ∑ k, if foldSlot i j < foldSlot i k then rowCrossings e j k else 0 := by
  rw [inversions_eq_sum_rowCrossings hu]
  simp_rw [← Finset.filter_lt_eq_Ioi, Finset.sum_filter]
  rw [sum_rows u (· < ·), sum_rows e (fun j k => foldSlot i j < foldSlot i k)]
  symm
  refine Fintype.sum_equiv (mergeArgEquiv q i s) _ _ fun x =>
    Fintype.sum_equiv (mergeArgEquiv q i s) _ _ fun y => ?_
  simp only [mergeArgEquiv_slot, ← h x, ← h y, faceAxis_lt_iff]

/-- Merging removes exactly the inversions of the two-block shuffle. -/
theorem inversion_count (he : Increasing e) (hu : Increasing u) :
    inversions e = inversions u + s.inversions := by
  have split (j k : Fin (n + 1)) :
      (if j < k then rowCrossings e j k else 0) =
        (if foldSlot i j < foldSlot i k then rowCrossings e j k else 0) +
          (if j = i.castSucc ∧ k = i.succ then rowCrossings e j k else 0) := by
    by_cases hp : j = i.castSucc ∧ k = i.succ
    · obtain ⟨rfl, rfl⟩ := hp
      simp
    · simp [lt_iff_foldSlot i, hp]
  rw [inversions_eq_sum_rowCrossings he, h.folded_sum hu, ← h.crossings hu]
  simp_rw [← Finset.filter_lt_eq_Ioi, Finset.sum_filter, split, Finset.sum_add_distrib]
  simp [ite_and, Finset.sum_ite_irrel]

theorem weight (he : Increasing e) (hu : Increasing u) (r : ℕ) :
    shuffleWeight r e = shuffleWeight r u * (-1 : ℝ) ^ s.inversions := by
  rw [shuffleWeight, ite_eq_left he, shuffleWeight, ite_eq_left hu, h.inversion_count he hu,
    ← add_assoc, pow_add]

end GlobalResolutions.Kernel.TimeShuffle.Raw.Refines
