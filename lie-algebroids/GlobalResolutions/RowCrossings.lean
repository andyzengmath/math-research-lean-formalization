module

public import GlobalResolutions.BlockShuffleRows
public import GlobalResolutions.RaisedArguments

@[expose] public section

/-!
# Crossing numbers in the time-first order

The labels are the time axes followed by the height axes. Each pair
of rows contributes the inversion count of its unique block shuffle.
-/

namespace GlobalResolutions.Kernel.TimeShuffle.Raw

variable {N m : ℕ} {q : Fin N → ℕ} {e : Assignment q m}

/-- Number of labels of row `j` that precede labels of row `i`, counted by pairs. -/
def rowCrossings (e : Assignment q m) (i j : Fin N) : ℕ :=
  ∑ a : Fin (q i), ∑ b : Fin (q j), if label e j b < label e i a then 1 else 0

/-- Increasing assignments have no within-row inversions. -/
theorem inversions_eq_sum_rowCrossings (he : Increasing e) :
    inversions e = ∑ i, ∑ j ∈ Finset.Ioi i, rowCrossings e i j := by
  unfold inversions
  rw [Finset.card_filter, Fintype.sum_prod_type, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp_rw [Fintype.sum_sigma]
  rw [Finset.sum_comm]
  conv_rhs => rw [← Finset.sum_ite_mem_eq]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : i < j
  · rw [ite_eq_left (Finset.mem_Ioi.mpr hij)]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    refine if_congr ?_ rfl rfl
    exact and_iff_right (Sigma.Lex.left _ _ hij)
  · rw [ite_eq_right (mt Finset.mem_Ioi.mp hij)]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    apply ite_eq_right
    rintro ⟨h, h'⟩
    cases h with
    | left _ _ hlt => exact hij hlt
    | right _ _ hlt => exact (he _ hlt).not_gt h'

/-- The shuffle sorting the two rows of a collision accounts for exactly
their contribution to the inversion count. -/
theorem existsUnique_rowShuffle (he : Increasing e) {i j : Fin N} (hij : i < j) :
    ∃! s : Bar.BlockShuffle (q i) (q j),
      StrictMono (Fin.append (label e i) (label e j) ∘ s.val.symm) ∧
      rowCrossings e i j = s.inversions := by
  have disjoint (a : Fin (q i)) (b : Fin (q j)) : label e i a ≠ label e j b :=
    fun h => hij.ne (congrArg Sigma.fst (e.injective (finSumFinEquiv.injective h)))
  obtain ⟨s, hs, hu⟩ := Bar.BlockShuffle.existsUnique_merge
    (x := label e i) (y := label e j) (he i) (he j) disjoint
  exact ⟨s, ⟨hs, (s.inversions_merge hs).symm⟩, fun t ht => hu t ht.1⟩

end GlobalResolutions.Kernel.TimeShuffle.Raw
