module

public import GlobalResolutions.WordCount

@[expose] public section

/-!
# Letters and cube directions of a kernel word

Each letter takes one time direction. Its remaining arguments are indexed
by its surplus degree. Together these positions account for all `p - 1`
cube directions.
-/

noncomputable section

namespace GlobalResolutions.NormalSeries.WordCount.Word

variable {I L : Type*} {formDegree : L → ℕ} {p k a n : ℕ}
    (w : Word L formDegree p k a n) (c : Fin (n + w.higher + k) → I)

/-- The marked labels override the connection choices at their positions. -/
def letter : Fin (n + w.higher + k) → I ⊕ L :=
  Function.extend (fun j => (w.mark j).1) (fun j => Sum.inr (w.mark j).2)
    (fun i => Sum.inl (c i))

@[simp] theorem letter_mark (j : Fin (w.higher + k)) :
    w.letter c (w.mark j).1 = Sum.inr (w.mark j).2 :=
  w.distinct.extend_apply _ _ j

theorem letter_unmarked {i : Fin (n + w.higher + k)} (hi : ∀ j, (w.mark j).1 ≠ i) :
    w.letter c i = Sum.inl (c i) :=
  Function.extend_apply' _ _ i (not_exists.mpr hi)

/-- Number of arguments in addition to the letter's own time direction. -/
@[simp] def extra (formDegree : L → ℕ) : I ⊕ L → ℕ
  | .inl _ => 0
  | .inr l => formDegree l - 1

theorem sum_extra : ∑ i, extra formDegree (w.letter c i) = p - 1 := by
  let e : Fin (w.higher + k) ↪ Fin (n + w.higher + k) := ⟨fun j => (w.mark j).1, w.distinct⟩
  calc
    _ = ∑ i ∈ Finset.univ.map e, extra formDegree (w.letter c i) := by
      refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
      intro i _ hi
      have h : ∀ j, (w.mark j).1 ≠ i := fun j hj =>
        hi (Finset.mem_map.mpr ⟨j, Finset.mem_univ _, hj⟩)
      rw [w.letter_unmarked c h]
      rfl
    _ = ∑ j, (formDegree (w.mark j).2 - 1) := by
      simp only [Finset.sum_map, e, Function.Embedding.coeFn_mk, letter_mark, extra]
    _ = p - 1 := by
      have hcast (j) : ((formDegree (w.mark j).2 - 1 : ℕ) : ℤ) =
          (formDegree (w.mark j).2 : ℤ) - 1 := by
        rw [Nat.cast_sub (w.positive j), Nat.cast_one]
      have h := w.surplus
      simp_rw [← hcast] at h
      rw [← Nat.cast_sum] at h
      omega

/-- An enumeration of the surplus arguments by the free cube directions. -/
def positions : (Σ i, Fin (extra formDegree (w.letter c i))) ≃ Fin (p - 1) :=
  Fintype.equivFinOfCardEq (by
    simp only [Fintype.card_sigma, Fintype.card_fin]
    exact w.sum_extra c)

end GlobalResolutions.NormalSeries.WordCount.Word
