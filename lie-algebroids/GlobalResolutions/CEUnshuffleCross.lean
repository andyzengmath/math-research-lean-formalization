module

public import GlobalResolutions.CEWordPermutation

@[expose] public section

/-!
# Unshuffle weights and ordered subwords

Filtering positions preserves the order in each block. The inversions of their
concatenation pair a left letter with an earlier right letter.
-/

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable {ι : Type*} [LinearOrder ι]

private theorem listInversionWeight_append_of_pairwise (d : ι → ℤ) {l : List ι}
    (hl : l.Pairwise (· < ·)) (r : List ι) :
    listInversionWeight d (l ++ r) =
      (l.map fun j => (r.map fun i => if i < j then d j * d i else 0).sum).sum +
        listInversionWeight d r := by
  induction l with
  | nil => simp only [List.nil_append, List.map_nil, List.sum_nil, zero_add]
  | cons j l ih =>
    have hz : (l.map fun i => if i < j then d j * d i else 0).sum = 0 :=
      List.sum_eq_zero (List.forall_mem_map.mpr fun _ hi =>
        ite_eq_right (List.rel_of_pairwise_cons hl hi).not_gt)
    change ((l ++ r).map fun i => if i < j then d j * d i else 0).sum +
      listInversionWeight d (l ++ r) = _
    rw [List.map_append, List.sum_append, hz, zero_add, ih hl.of_cons, List.map_cons,
      List.sum_cons, add_assoc]

private theorem listInversionWeight_of_pairwise (d : ι → ℤ) {l : List ι}
    (hl : l.Pairwise (· < ·)) : listInversionWeight d l = 0 := by
  have h := listInversionWeight_append_of_pairwise d hl []
  simp only [List.append_nil, List.map_nil, List.sum_nil, List.map_const', List.sum_replicate,
    smul_zero, zero_add] at h
  exact h

variable {G : ℕ → Type*} {n : ℕ}

@[to_additive]
private theorem prod_filter_finRange {M : Type*} [Monoid M] (c : Fin n → Bool) (f : Fin n → M) :
    (((List.finRange n).filter c).map f).prod =
      (List.ofFn fun j => if c j = true then f j else 1).prod := by
  rw [List.ofFn_eq_map]
  generalize List.finRange n = l
  induction l with
  | nil => rfl
  | cons j l ih => cases h : c j <;> simp [h, ih]

/-- The cut exponent counts the weighted inversions of the corresponding unshuffle. -/
theorem cross_eq_inversionWeight (w : Fin n → Σ i, G i) (c : Fin n → Bool)
    (σ : Equiv.Perm (Fin n))
    (hσ : List.ofFn σ = (List.finRange n).filter c ++ (List.finRange n).filter (fun j => !(c j))) :
    cross w c = inversionWeight (fun j => degree (w j).1) σ := by
  have hs := List.pairwise_lt_finRange n
  rw [cross, inversionWeight, ← listInversionWeight_ofFn (fun j => degree (w j).1) σ, hσ,
    listInversionWeight_append_of_pairwise _ (hs.filter c),
    listInversionWeight_of_pairwise _ (hs.filter _), add_zero, sum_filter_finRange, Fin.sum_ofFn]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [sum_filter_finRange, Fin.sum_ofFn, Finset.ite_sum_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Bool.not_eq_true', ← ite_and, and_comm, and_assoc, mul_comm]

variable (A : Type*) [CommRing A] [∀ i, AddCommGroup (G i)] [∀ i, Module A (G i)]

/-- Evaluate the left block in the original order of the selected positions. -/
theorem leftWord_eq_wordValue_filter (w : Fin n → Σ i, G i) (c : Fin n → Bool) :
    leftWord A w c = wordValue A (((List.finRange n).filter c).map w) := by
  rw [wordValue, List.map_map, prod_filter_finRange]
  rfl

/-- Evaluate the complementary block in the original order of its positions. -/
theorem rightWord_eq_wordValue_filter (w : Fin n → Σ i, G i) (c : Fin n → Bool) :
    rightWord A w c = wordValue A (((List.finRange n).filter (fun j => !(c j))).map w) := by
  simpa only [leftWord, rightWord, Bool.not_eq_true'] using
    leftWord_eq_wordValue_filter A w (fun j => !(c j))

end GlobalResolutions.Kernel.CE
