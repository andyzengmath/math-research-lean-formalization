module

public import GlobalResolutions.InsertPositions

@[expose] public section

/-!
# Inversions created by inserting a differentiated argument

The new argument has a rank in the lexicographic order of arguments
and a rank in the list of axes. Their sum counts each new inversion
once and each argument preceding the mark in both orders twice.
-/

namespace GlobalResolutions.Kernel.TimeShuffle.Raw.Inserts

variable {N m : ℕ} {q : Fin N → ℕ}

private abbrev earlier (x y : Σ j, Fin (q j)) : Prop :=
  Sigma.Lex (· < ·) (fun _ => (· < ·)) x y

private def crossing (e : Assignment q m) (x y : Σ j, Fin (q j)) : ℕ :=
  if earlier x y ∧ label e y.1 y.2 < label e x.1 x.2 then 1 else 0

private theorem inversion_sum (e : Assignment q m) :
    inversions e = ∑ x, ∑ y, crossing e x y := by
  dsimp only [inversions]
  rw [Finset.card_filter, Fintype.sum_prod_type]
  rfl

private def overlap (e : Assignment q m) (z x : Σ j, Fin (q j)) : ℕ :=
  if earlier x z ∧ label e x.1 x.2 < label e z.1 z.2 then 1 else 0

private theorem pair_count (e : Assignment q m) (z x : Σ j, Fin (q j)) :
    crossing e z x + crossing e x z + 2 * overlap e z x =
      (if earlier x z then 1 else 0) +
      (if label e x.1 x.2 < label e z.1 z.2 then 1 else 0) := by
  by_cases h : x = z
  · subst x
    simp [crossing, overlap, show ¬ earlier z z from irrefl z]
  have hn : label e x.1 x.2 ≠ label e z.1 z.2 :=
    fun he => h (e.injective (finSumFinEquiv.injective he))
  rcases trichotomous_of earlier x z with hs | hs | hs
  · rcases lt_or_gt_of_ne hn with ht | ht <;>
      simp [crossing, overlap, hs, asymm hs, ht, ht.not_gt]
  · exact (h hs).elim
  · rcases lt_or_gt_of_ne hn with ht | ht <;>
      simp [crossing, overlap, hs, asymm hs, ht, ht.not_gt]

private theorem target_count (e : Assignment q m) (a : Fin (N + m)) :
    (∑ x : Σ j, Fin (q j), if label e x.1 x.2 < a then 1 else 0) = a.val := by
  calc
    _ = ∑ k, if k < a then 1 else 0 :=
      (e.trans finSumFinEquiv).sum_comp (fun k => if k < a then 1 else 0)
    _ = _ := by rw [← Finset.card_filter, Finset.filter_gt_eq_Iio, Fin.card_Iio]

private theorem source_count (q : Fin N → ℕ) (i : Fin N) (h : Fin (q i + 1)) :
    (∑ x : Σ j, Fin (raised q i j), if earlier x ⟨i, raisedPos q i h⟩ then 1 else 0) =
      (∑ j ∈ Finset.Iio i, q j) + h.val := by
  have row (j : Fin N) :
      (∑ b : Fin (raised q i j), if earlier ⟨j, b⟩ ⟨i, raisedPos q i h⟩ then 1 else 0) =
        (if j < i then q j else 0) + (if j = i then h.val else 0) := by
    by_cases hj : j = i
    · subst j
      simp only [earlier, Sigma.lex_iff, lt_self_iff_false, false_or, exists_prop_of_true,
        ite_false, ite_true, zero_add]
      rw [← Finset.card_filter, Finset.filter_gt_eq_Iio, Fin.card_Iio]
      rfl
    · by_cases hj' : j < i <;> simp [earlier, Sigma.lex_iff, hj, hj', raised_ne q hj]
  rw [Fintype.sum_sigma]
  simp_rw [row]
  rw [Finset.sum_add_distrib, ← Finset.filter_gt_eq_Iio, Finset.sum_filter]
  simp

private def retained (i : Fin N) (h : Fin (q i + 1)) (x : Σ j, Fin (q j)) :
    Σ j, Fin (raised q i j) :=
  ⟨x.1, retainPos q i h x.1 x.2⟩

private theorem sum_arguments (i : Fin N) (h : Fin (q i + 1))
    (g : (Σ j, Fin (raised q i j)) → ℕ) :
    ∑ y, g y = g ⟨i, raisedPos q i h⟩ + ∑ x, g (retained i h x) := by
  rw [← (raisedArgumentEquiv q i h).sum_comp g, Fintype.sum_option]
  rfl

private theorem retained_order (i : Fin N) (h : Fin (q i + 1)) (x y : Σ j, Fin (q j)) :
    earlier (retained i h x) (retained i h y) ↔ earlier x y := by
  obtain ⟨j, b⟩ := x
  obtain ⟨k, c⟩ := y
  by_cases he : j = k
  · subst k
    simp [earlier, Sigma.lex_iff, retained, (strictMono_retainPos q i h j).lt_iff_lt]
  · simp [earlier, Sigma.lex_iff, retained, he]

variable {i : Fin N} {a : Fin (N + m + 1)} {e : Assignment q m}
    {u : Assignment (raised q i) (m + 1)} {h : Fin (q i + 1)}
    (ins : Inserts i a e u h)

include ins

private theorem retained_crossing (x y : Σ j, Fin (q j)) :
    crossing u (retained i h x) (retained i h y) = crossing e x y := by
  have hl (t : Σ j, Fin (q j)) :
      label u (retained i h t).1 (retained i h t).2 = a.succAbove (label e t.1 t.2) :=
    ins.2 t.1 t.2
  simp only [crossing, retained_order, hl, Fin.succAbove_lt_succAbove_iff]

private theorem split_inversions :
    let z : Σ j, Fin (raised q i j) := ⟨i, raisedPos q i h⟩
    inversions u = (∑ x, (crossing u z x + crossing u x z)) + inversions e := by
  intro z
  have row (x : Σ j, Fin (q j)) :
      ∑ y, crossing u (retained i h x) y =
        crossing u (retained i h x) z + ∑ y, crossing e x y := by
    rw [sum_arguments i h]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun y _ => retained_crossing ins x y)
  have col := sum_arguments i h (fun x => crossing u x z)
  rw [show crossing u ⟨i, raisedPos q i h⟩ z = 0 by
    simp [crossing, z], zero_add] at col
  rw [inversion_sum, inversion_sum, sum_arguments i h (fun x => ∑ y, crossing u x y),
    Finset.sum_add_distrib, col]
  simp_rw [row]
  rw [Finset.sum_add_distrib, add_assoc]

/-- Inserting an argument at position h of row i adds the two ranks
minus twice the number of arguments preceding it in both orders. -/
theorem inversion_balance :
    ∃ c : ℕ, inversions u + (c + c) =
      inversions e + (∑ j ∈ Finset.Iio i, q j) + h.val + a.val := by
  let z : Σ j, Fin (raised q i j) := ⟨i, raisedPos q i h⟩
  refine ⟨∑ x, overlap u z x, ?_⟩
  have hc := Finset.sum_congr (s₁ := Finset.univ) rfl (fun x _ => pair_count u z x)
  have hr := Finset.sum_add_distrib (s := Finset.univ)
    (f := fun x => if earlier x z then 1 else 0)
    (g := fun x => if label u x.1 x.2 < label u z.1 z.2 then 1 else 0)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hr, source_count q i h,
    target_count, show label u z.1 z.2 = a from ins.1] at hc
  rw [split_inversions ins, ← two_mul, add_right_comm, hc, add_comm]
  simp only [add_assoc]

/-- The omitted-axis sign equals the prefix sign and the local
exterior-derivative sign after insertion into an increasing shuffle. -/
theorem weight (he : Increasing e) (hu : Increasing u) (r : ℕ) :
    (-1 : ℝ) ^ a.val * shuffleWeight r e =
      ((-1 : ℝ) ^ (∑ j ∈ Finset.Iio i, q j) * shuffleWeight r u) * (-1 : ℝ) ^ h.val := by
  obtain ⟨c, hc⟩ := inversion_balance ins
  rw [shuffleWeight, ite_eq_left he, shuffleWeight, ite_eq_left hu, ← pow_add,
    ← pow_add, ← pow_add]
  have hp : (a.val + (r + inversions e)) % 2 =
      ((∑ j ∈ Finset.Iio i, q j) + (r + inversions u) + h.val) % 2 := by omega
  simp only [neg_one_pow_eq_ite, Nat.even_iff, hp]

end GlobalResolutions.Kernel.TimeShuffle.Raw.Inserts
