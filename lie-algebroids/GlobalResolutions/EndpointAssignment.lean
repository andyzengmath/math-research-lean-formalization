module

public import GlobalResolutions.CollisionAxes
public import GlobalResolutions.ZeroFormSlot
import Mathlib.Data.Sigma.Basic

@[expose] public section

/-!
# Deleting a zero-form row on a time face

The row has no arguments. After deletion the same ordered directions
are indexed by one fewer time and one more height. Both orders used
to count inversions are preserved, even for unsorted rows.
-/

noncomputable section

namespace GlobalResolutions.Kernel.TimeShuffle.Raw.Endpoint

variable {n m : ℕ} {q : Fin (n + 1) → ℕ}

/-- The shorter list includes every argument exactly once. -/
def arguments (i : Fin (n + 1)) (hi : q i = 0) :
    (Σ j, Fin (q (i.succAbove j))) ≃ (Σ k, Fin (q k)) := by
  refine Equiv.ofBijective (Sigma.map i.succAbove (fun _ => id)) ⟨?_, ?_⟩
  · exact Fin.succAbove_right_injective.sigma_map (fun _ => Function.injective_id)
  · rintro ⟨j, a⟩
    rcases i.eq_self_or_eq_succAbove j with h | ⟨k, h⟩ <;> subst j
    · exact Fin.elim0 (Fin.cast hi a)
    · exact ⟨⟨k, a⟩, rfl⟩

@[simp] theorem arguments_apply (i : Fin (n + 1)) (hi : q i = 0) (j : Fin n)
    (a : Fin (q (i.succAbove j))) : arguments i hi ⟨j, a⟩ = ⟨i.succAbove j, a⟩ := rfl

/-- Remove the zero-form slot and keep the ordinal labels of the time face. -/
def delete (m : ℕ) (i : Fin (n + 1)) (hi : q i = 0) :
    Assignment q m ≃ Assignment (fun j => q (i.succAbove j)) (m + 1) :=
  (arguments i hi).symm.equivCongr (faceAxis n m)

variable (i : Fin (n + 1)) (hi : q i = 0) (e : Assignment q m)

theorem delete_apply (j : Fin n) (a : Fin (q (i.succAbove j))) :
    delete m i hi e ⟨j, a⟩ = faceAxis n m (e ⟨i.succAbove j, a⟩) := rfl

theorem delete_increasing_iff : Increasing (delete m i hi e) ↔ Increasing e := by
  constructor
  · intro h j a b hab
    rcases i.eq_self_or_eq_succAbove j with hj | ⟨k, hj⟩ <;> subst j
    · exact Fin.elim0 (Fin.cast hi a)
    · have hk := h k hab
      simpa only [delete_apply, faceAxis_lt_iff] using hk
  · intro h j a b hab
    simp only [delete_apply, faceAxis_lt_iff]
    exact h (i.succAbove j) hab

theorem delete_inversions : inversions (delete m i hi e) = inversions e := by
  unfold inversions
  rw [Finset.card_filter, Finset.card_filter, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Fintype.sum_equiv (arguments i hi) _ _ fun ⟨j, a⟩ =>
    Fintype.sum_equiv (arguments i hi) _ _ fun ⟨k, b⟩ => ?_
  refine if_congr ?_ rfl rfl
  simp only [arguments_apply, delete_apply, faceAxis_lt_iff]
  by_cases h : j = k
  · subst k
    simp [Sigma.lex_iff]
  · have h' := i.strictMono_succAbove.injective.ne h
    simp [Sigma.lex_iff, h, h']

theorem delete_weight (r : ℕ) : shuffleWeight r (delete m i hi e) = shuffleWeight r e := by
  classical
  simp only [shuffleWeight, delete_increasing_iff, delete_inversions]

end GlobalResolutions.Kernel.TimeShuffle.Raw.Endpoint
