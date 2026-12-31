module

public import GlobalResolutions.MarkedAssignment

@[expose] public section

/-!
# The shuffle sign of a marked time

The inversions lost on deletion count arguments on opposite sides
of the mark in the source and target orders. Adding the two initial
segment sizes counts their intersection twice.
-/

open scoped Classical

noncomputable section

namespace GlobalResolutions.Kernel.TimeShuffle.Raw

variable {N n d : ℕ}

section Pairs

variable {q : Fin N → ℕ}

/-- The inversion indicator between two distinct slots. -/
private def crossing (e : Assignment q d) (x y : Σ i, Fin (q i)) : ℕ :=
  if x.1 < y.1 ∧ finSumFinEquiv (e y) < finSumFinEquiv (e x) then 1 else 0

private theorem inversion_sum {e : Assignment q d} (he : Increasing e) :
    inversions e = ∑ x, ∑ y, crossing e x y := by
  dsimp only [inversions]
  rw [Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ⟨i, a⟩ _ => Finset.sum_congr rfl fun ⟨j, b⟩ _ => ?_
  unfold crossing
  refine if_congr ?_ rfl rfl
  constructor
  · rintro ⟨h, h'⟩
    cases h with
    | left _ _ hij => exact ⟨hij, h'⟩
    | right _ _ hab => exact ((he _ hab).not_gt h').elim
  · exact fun h => ⟨Sigma.Lex.left _ _ h.1, h.2⟩

end Pairs

variable {q : Fin (n + 1) → ℕ}

private theorem split_inversions (i : Fin (n + 1)) (hi : q i = 1) (a : Fin (q i))
    (e : {e : Assignment q d // TakesOwnTime e i}) (he : Increasing e.val) :
    inversions e.val =
      (∑ x, (crossing e.val ⟨i, a⟩ x + crossing e.val x ⟨i, a⟩)) +
        inversions (markedEquiv d i hi e) := by
  have row (x : Σ k, Fin (q (i.succAbove k))) :
      ∑ y, crossing e.val ⟨i.succAbove x.1, x.2⟩ y =
        crossing e.val ⟨i.succAbove x.1, x.2⟩ ⟨i, a⟩ +
          ∑ y, crossing (markedEquiv d i hi e) x y := by
    rw [sum_markedArgument i hi a]
    refine congrArg (_ + ·) (Finset.sum_congr rfl fun y _ => ?_)
    simp only [crossing, markedEquiv_apply i hi e, liftAxis_lt_iff, Fin.succAbove_lt_succAbove_iff]
    rfl
  have col := sum_markedArgument i hi a (fun x => crossing e.val x ⟨i, a⟩)
  rw [show crossing e.val ⟨i, a⟩ ⟨i, a⟩ = 0 by simp [crossing], zero_add] at col
  rw [inversion_sum he, inversion_sum ((marked_increasing i hi e).mp he),
    sum_markedArgument i hi a (fun x => ∑ y, crossing e.val x y), Finset.sum_add_distrib, col]
  simp_rw [row]
  rw [Finset.sum_add_distrib, add_assoc]
  rfl

private theorem source_count (q : Fin (n + 1) → ℕ) (i : Fin (n + 1)) :
    (∑ x : Σ j, Fin (q j), if x.1 < i then 1 else 0) = ∑ k ∈ Finset.Iio i, q k := by
  rw [Fintype.sum_sigma, ← Finset.filter_gt_eq_Iio, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : k < i <;> simp [hk]

private theorem target_count (e : Assignment q d) (i : Fin (n + 1)) :
    (∑ x, if finSumFinEquiv (e x) < Fin.castAdd d i then 1 else 0) = i.val := by
  calc
    _ = ∑ k, if k < Fin.castAdd d i then 1 else 0 :=
      (e.trans finSumFinEquiv).sum_comp (fun k => if k < Fin.castAdd d i then 1 else 0)
    _ = _ := by
      rw [← Finset.card_filter, Finset.filter_gt_eq_Iio, Fin.card_Iio]
      rfl

private def overlap (e : Assignment q d) (i : Fin (n + 1)) (x : Σ j, Fin (q j)) : ℕ :=
  if x.1 < i ∧ finSumFinEquiv (e x) < Fin.castAdd d i then 1 else 0

private theorem crossing_balance (i : Fin (n + 1)) (hi : q i = 1) (a : Fin (q i))
    (e : Assignment q d) (ha : e ⟨i, a⟩ = .inl i) (x : Σ j, Fin (q j)) :
    crossing e ⟨i, a⟩ x + crossing e x ⟨i, a⟩ + 2 * overlap e i x =
      (if x.1 < i then 1 else 0) + (if finSumFinEquiv (e x) < Fin.castAdd d i then 1 else 0) := by
  have hp : finSumFinEquiv (e ⟨i, a⟩) = Fin.castAdd d i := by rw [ha, finSumFinEquiv_apply_left]
  by_cases h : x.1 = i
  · obtain ⟨j, b⟩ := x
    change j = i at h
    subst j
    have hb : b = a := Fin.ext (by omega)
    subst b
    simp [crossing, overlap, hp]
  have hn : finSumFinEquiv (e x) ≠ Fin.castAdd d i := by
    intro he
    exact h (congrArg Sigma.fst (e.injective (finSumFinEquiv.injective (he.trans hp.symm))))
  rcases lt_or_gt_of_ne h with hs | hs <;> rcases lt_or_gt_of_ne hn with ht | ht <;>
    simp [crossing, overlap, hp, hs, ht, hs.not_gt, ht.not_gt]

/-- The two ranks give the sign correction, with twice the overlap removed. -/
private theorem inversion_balance (i : Fin (n + 1)) (hi : q i = 1)
    (e : {e : Assignment q d // TakesOwnTime e i}) (he : Increasing e.val) :
    ∃ k : ℕ, inversions e.val + (k + k) =
      (i.val + ∑ j ∈ Finset.Iio i, q j) + inversions (markedEquiv d i hi e) := by
  obtain ⟨a, ha⟩ := e.property
  refine ⟨∑ x, overlap e.val i x, ?_⟩
  have h := Finset.sum_congr (s₁ := Finset.univ) rfl (fun x _ => crossing_balance i hi a e.val ha x)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h
  have hr := Finset.sum_add_distrib (s := Finset.univ)
    (f := fun x : Σ j, Fin (q j) => if x.1 < i then 1 else 0)
    (g := fun x => if finSumFinEquiv (e.val x) < Fin.castAdd d i then 1 else 0)
  rw [hr, source_count, target_count] at h
  rw [split_inversions i hi a e he]
  omega

/-- Delete the marked argument and time while retaining the scalar sign exponent. -/
theorem marked_weight (i : Fin (n + 1)) (hi : q i = 1)
    (e : {e : Assignment q d // TakesOwnTime e i}) (b : ℕ) :
    shuffleWeight b e.val =
      (-1 : ℝ) ^ (i.val + ∑ k ∈ Finset.Iio i, q k) * shuffleWeight b (markedEquiv d i hi e) := by
  have hm := marked_increasing i hi e
  by_cases h : Increasing e.val
  · obtain ⟨k, hk⟩ := inversion_balance i hi e h
    rw [shuffleWeight, ite_eq_left h, shuffleWeight, ite_eq_left (hm.mp h), ← pow_add]
    have hp : (-1 : ℝ) ^ (b + inversions e.val) =
        (-1 : ℝ) ^ (b + inversions e.val + (k + k)) := by
      rw [pow_add _ _ (k + k), (Even.add_self k).neg_one_pow, mul_one]
    rw [hp]
    congr 1
    omega
  · rw [shuffleWeight, ite_eq_right h, shuffleWeight, ite_eq_right (mt hm.mpr h), mul_zero]

end GlobalResolutions.Kernel.TimeShuffle.Raw
