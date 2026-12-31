module

public import GlobalResolutions.CEUnshufflePerm
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

@[expose] public section

/-!
# Sums over unshuffles with nonempty first block
-/

namespace GlobalResolutions.Kernel.CE

variable {n : ℕ}

/-- At least one position is chosen exactly when the first block is nonempty. -/
theorem unshuffleEquiv_pos_iff (c : Fin n → Bool) :
    0 < (unshuffleEquiv n c).val.1.val ↔ c ≠ (fun _ => false) := by
  rw [unshuffleEquiv_size, List.length_filter_pos_iff, Function.ne_iff]
  simp only [List.mem_finRange, true_and, ne_eq, Bool.not_eq_false]

/-- Group all cuts except the all-false cut by the size of their first block. -/
theorem sum_pos_unshuffles {M : Type*} [AddCommMonoid M]
    (f : Fin (n + 1) → Equiv.Perm (Fin n) → M) :
    (∑ c ∈ (Finset.univ : Finset (Fin n → Bool)).erase (fun _ => false),
      f (unshuffleEquiv n c).val.1 (unshuffleEquiv n c).val.2) =
      ∑ k ∈ (Finset.univ : Finset (Fin (n + 1))).filter (fun k => 0 < k.val),
        ∑ σ ∈ Finset.univ.filter (IsUnshuffle k), f k σ := by
  let cuts := (Finset.univ : Finset (Fin n → Bool)).erase (fun _ => false)
  let pair := Subtype.val ∘ unshuffleEquiv n
  have hinj : Function.Injective pair := Subtype.val_injective.comp (unshuffleEquiv n).injective
  calc
    _ = ∑ p ∈ cuts.image pair, f p.1 p.2 := (Finset.sum_image hinj.injOn).symm
    _ = _ := by
      apply Finset.sum_finset_product'
      intro p
      simp only [cuts, pair, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true,
        Function.comp_apply, ← unshuffleEquiv_pos_iff, Finset.mem_filter, true_and]
      rw [← (unshuffleEquiv n).surjective.exists (p := fun u => 0 < u.val.1.val ∧ u.val = p),
        Subtype.exists]
      simp only [exists_prop, ← and_assoc, exists_eq_right]
      exact and_comm

end GlobalResolutions.Kernel.CE
