module

public import GlobalResolutions.BlockShuffleEquiv

@[expose] public section

/-!
# The increasing union of two rows

Sorting all labels gives the arguments of a merged letter. The inverse
permutation recovers the two rows without disturbing their orders.
-/

namespace GlobalResolutions.Kernel.Bar.BlockShuffle

variable {a b : ℕ} {α : Type*} [LinearOrder α]

/-- The unique permutation sorting two increasing, disjoint rows is the
inverse of a block shuffle. -/
theorem existsUnique_merge {x : Fin a → α} {y : Fin b → α}
    (hx : StrictMono x) (hy : StrictMono y) (hd : ∀ i j, x i ≠ y j) :
    ∃! s : BlockShuffle a b, StrictMono (Fin.append x y ∘ s.val.symm) := by
  have hin : Function.Injective (Fin.append x y) := by
    intro i j
    cases i using Fin.addCases <;> cases j using Fin.addCases <;>
      simp only [Fin.append_left, Fin.append_right]
    · exact fun h => congrArg (Fin.castAdd b) (hx.injective h)
    · exact fun h => (hd _ _ h).elim
    · exact fun h => (hd _ _ h.symm).elim
    · exact fun h => congrArg (Fin.natAdd a) (hy.injective h)
  obtain ⟨p, hp, hu⟩ := existsUnique_sort hin
  have left : StrictMono (fun i : Fin a => p.symm (Fin.castAdd b i)) := by
    intro i j h
    apply hp.lt_iff_lt.mp
    simpa using hx h
  have right : StrictMono (fun j : Fin b => p.symm (Fin.natAdd a j)) := by
    intro i j h
    apply hp.lt_iff_lt.mp
    simpa using hy h
  refine ⟨⟨p.symm, left, right⟩, hp, fun s hs => ?_⟩
  exact Subtype.ext (Equiv.symm_bijective.1 (hu s.val.symm hs))

/-- Reading two increasing rows through their sorted union preserves
all comparisons between a label in the first row and one in the second. -/
theorem inversions_merge (s : BlockShuffle a b) {x : Fin a → α} {y : Fin b → α}
    (hs : StrictMono (Fin.append x y ∘ s.val.symm)) :
    s.inversions = ∑ i, ∑ j, if y j < x i then 1 else 0 := by
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  refine if_congr ?_ rfl rfl
  simpa [first, second] using
    (hs.lt_iff_lt (a := s.second j) (b := s.first i)).symm

end GlobalResolutions.Kernel.Bar.BlockShuffle
