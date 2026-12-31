module

public import GlobalResolutions.CollisionRefinement

@[expose] public section

/-!
# Increasing rows before and after a merger

The two subrows inherit strict increase from the merged row. For the
inverse construction it suffices to sort their concatenated labels.
-/

namespace GlobalResolutions.Kernel.TimeShuffle.Raw.Refines

variable {n m : ℕ} {q : Fin (n + 1) → ℕ} {i : Fin n}
    {e : Assignment q m} {u : Assignment (mergedDegree q i) (m + 1)}
    {s : Bar.BlockShuffle (q i.castSucc) (q i.succ)}
    (h : Refines i e u s)

include h

private theorem retain_iff {j : Fin n} (hj : j ≠ i) :
    StrictMono (label e (i.succ.succAbove j)) ↔ StrictMono (label u j) := by
  let v := Fin.cast (mergedDegree_ne q hj).symm
  have hv : StrictMono v := Fin.cast_strictMono _
  have hs : Function.Surjective v := (finCongr (mergedDegree_ne q hj).symm).surjective
  have he (a b : Fin (q (i.succ.succAbove j))) :
      label e (i.succ.succAbove j) a < label e (i.succ.succAbove j) b ↔
      label u j (v a) < label u j (v b) := by
    rw [label, label, ← faceAxis_lt_iff, h.retain hj, h.retain hj]
    rfl
  constructor
  · intro hc a b
    obtain ⟨a, rfl⟩ := hs a
    obtain ⟨b, rfl⟩ := hs b
    exact fun hab => (he a b).mp (hc (hv.lt_iff_lt.mp hab))
  · exact fun hc a b hab => (he a b).mpr (hc (hv hab))

/-- Splitting an increasing row by a shuffle produces two increasing rows. -/
theorem increasing (hu : Increasing u) : Increasing e := by
  intro k
  rcases i.succ.eq_self_or_eq_succAbove k with hk | ⟨j, hk⟩
  · subst k
    intro a b hab
    rw [← faceAxis_lt_iff, h.right, h.right]
    exact hu i (strictMono_mergedPos q i (s.property.2 hab))
  · by_cases hj : j = i
    · subst j
      rw [Fin.succAbove_succ_self] at hk
      subst k
      intro a b hab
      rw [← faceAxis_lt_iff, h.left, h.left]
      exact hu i (strictMono_mergedPos q i (s.property.1 hab))
    · subst k
      exact (h.retain_iff hj).mpr (hu j)

/-- The inverse shuffle sorts the two original rows. This is the only
ordering condition needed in addition to the original row orders. -/
theorem merged_increasing (he : Increasing e)
    (hs : StrictMono (Fin.append (label e i.castSucc) (label e i.succ) ∘ s.val.symm)) :
    Increasing u := by
  intro j
  by_cases hj : j = i
  · subst j
    exact h.sorted_iff.mp hs
  exact (h.retain_iff hj).mp (he _)

end GlobalResolutions.Kernel.TimeShuffle.Raw.Refines
