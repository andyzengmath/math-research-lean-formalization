module

public import GlobalResolutions.SimplicialPrism

@[expose] public section

/-!
# Inner faces and the signed Alexander–Whitney product

The simplicial identities in Section 7.1 for cochains on a simplicial set.
-/

open CategoryTheory
open scoped Simplicial

universe u

namespace GlobalResolutions.Prism

variable {X : SSet.{u}} {A B C : Type*}
variable [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

/-- Fold the two triangular parts of a rectangular sum onto the same triangle. -/
private lemma sum_face_pairs {p : ℕ} (t : Fin (p + 1) → Fin p → A)
    (anti : ∀ i j : Fin p, i ≤ j → t j.succ i = -t i.castSucc j) :
    ∑ i, ∑ j, t i j = 0 := by
  let a (i j : Fin p) := if i ≤ j then t i.castSucc j else 0
  have column (j : Fin p) : ∑ i, t i j = (∑ i, a i j) + ∑ i, -a j i := by
    let left (i : Fin (p + 1)) := if i ≤ j.castSucc then t i j else 0
    let right (i : Fin (p + 1)) := if j.castSucc < i then t i j else 0
    calc
      ∑ i, t i j = ∑ i, (left i + right i) := by
        refine Fintype.sum_congr _ _ fun i => ?_
        rcases le_or_gt i j.castSucc with h | h
        · simp [left, right, h, h.not_gt]
        · simp [left, right, h, h.not_ge]
      _ = _ := by
        rw [Finset.sum_add_distrib, Fin.sum_univ_castSucc left, Fin.sum_univ_succ right]
        simp only [left, right, (j.castSucc_lt_last).not_ge, ite_false, add_zero,
          (Fin.zero_le j.castSucc).not_gt, zero_add, Fin.castSucc_le_castSucc_iff,
          Fin.castSucc_lt_succ_iff]
        congr 1
        refine Fintype.sum_congr _ _ fun i => ?_
        unfold a
        split
        · exact anti j i ‹_›
        · exact neg_zero.symm
  rw [Finset.sum_comm]
  simp only [column, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  rw [Finset.sum_comm, add_neg_cancel]

/-- The inner-face differential squares to zero in every simplicial degree. -/
theorem innerCochain_sq {p : ℕ} (α : X _⦋p⦌ → A) :
    innerCochain (innerCochain α) = 0 := by
  funext x
  simp only [innerCochain, inner, Finset.smul_sum, Pi.zero_apply]
  apply sum_face_pairs
  intro i j hij
  have e := ConcreteCategory.congr_hom
    (X.δ_comp_δ (i := i.castSucc.succ) (j := j.castSucc.succ) (by simpa)) x
  simp only [types_comp_apply, Fin.succ_castSucc] at e
  simp only [Fin.succ_castSucc, Fin.val_succ, Fin.val_castSucc]
  rw [e, pow_succ (-1 : ℤ) (j.val + 1), mul_neg_one, neg_zsmul,
    smul_comm ((-1 : ℤ) ^ (j.val + 1))]

private lemma succAbove_val {n : ℕ} (i : Fin (n + 2)) (t : Fin (n + 1)) :
    (i.succAbove t).val = if t.val < i.val then t.val else t.val + 1 := by
  by_cases h : t.val < i.val
  · rw [ite_eq_left h, Fin.succAbove_of_castSucc_lt _ _ h, Fin.val_castSucc]
  · rw [ite_eq_right h, Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt h), Fin.val_succ]

/-- A block entirely before the deleted vertex keeps its indices. -/
lemma slice_before_face {n k m : ℕ} (h : k + m ≤ n)
    (i : Fin (n + 2)) (hi : k + m < i.val) (x : X _⦋n + 1⦌) :
    slice k m h (X.δ i x) = slice k m (by omega) x := by
  have e : sliceMap k m h ≫ SimplexCategory.δ i =
      sliceMap k m (by omega : k + m ≤ n + 1) := by
    ext t
    change Fin (m + 1) at t
    change (i.succAbove ⟨k + t.val, by omega⟩).val = k + t.val
    rw [succAbove_val, ite_eq_left (by dsimp; omega)]
  unfold slice SimplicialObject.δ
  rw [← types_comp_apply, ← Functor.map_comp, ← op_comp, e]

/-- A block after the deletion starts one vertex later on the original simplex. -/
lemma slice_after_face {n k m : ℕ} (h : k + m ≤ n)
    (i : Fin (n + 2)) (hi : i.val ≤ k) (x : X _⦋n + 1⦌) :
    slice k m h (X.δ i x) = slice (k + 1) m (by omega) x := by
  have e : sliceMap k m h ≫ SimplexCategory.δ i =
      sliceMap (k + 1) m (by omega : k + 1 + m ≤ n + 1) := by
    ext t
    change Fin (m + 1) at t
    change (i.succAbove ⟨k + t.val, by omega⟩).val = k + 1 + t.val
    rw [succAbove_val, ite_eq_right (by dsimp; omega)]
    dsimp
    omega
  unfold slice SimplicialObject.δ
  rw [← types_comp_apply, ← Functor.map_comp, ← op_comp, e]

/-- Deleting the vertex at offset `j` inside a block is the corresponding face
of the block with one extra vertex. -/
lemma slice_crossing_face {n k m : ℕ} (h : k + m ≤ n)
    (i : Fin (n + 2)) (j : Fin (m + 2)) (hi : i.val = k + j.val) (x : X _⦋n + 1⦌) :
    slice k m h (X.δ i x) = X.δ j (slice k (m + 1) (by omega) x) := by
  have e : sliceMap k m h ≫ SimplexCategory.δ i =
      SimplexCategory.δ j ≫ sliceMap k (m + 1) (by omega : k + (m + 1) ≤ n + 1) := by
    ext t
    change Fin (m + 1) at t
    change (i.succAbove ⟨k + t.val, by omega⟩).val = k + (j.succAbove t).val
    rw [succAbove_val, succAbove_val]
    dsimp
    split_ifs <;> omega
  unfold slice SimplicialObject.δ
  rw [← types_comp_apply, ← Functor.map_comp, ← op_comp, e,
    op_comp, Functor.map_comp, types_comp_apply]

/-- The inner differential is a graded derivation for the signed product.
The total degree of the first factor is `p+q`, with no restriction on `q : ℤ`. -/
theorem innerCochain_product {p r n : ℕ} (q : ℤ) (μ : A →+ B →+ C)
    (α : X _⦋p⦌ → A) (β : X _⦋r⦌ → B) (h : p + r = n) :
    innerCochain (cochainProduct q μ α β h) =
      cochainProduct (n := n + 1) q μ (innerCochain α) β (by omega) +
      koszul (p + q) • cochainProduct (n := n + 1) q μ α (innerCochain β) (by omega) := by
  subst n
  funext x
  simp only [innerCochain, cochainProduct, Pi.add_apply, Pi.smul_apply, inner]
  rw [Fin.sum_univ_add]
  congr 1
  · let atEnd := μ.flip (β (slice (p + 1) r (by omega) x))
    change _ = koszul (q * r) • atEnd _
    simp only [map_sum, map_zsmul, Finset.smul_sum]
    refine Fintype.sum_congr _ _ fun i => ?_
    let j := (Fin.castAdd r i).castSucc.succ
    rw [slice_crossing_face (k := 0) (m := p) (by omega) j i.castSucc.succ (by simp [j]),
      slice_after_face (k := p) (m := r) (by omega) j (by simp [j]; omega),
      Fin.val_castAdd, smul_comm]
    rfl
  · have hs : koszul (p + q) * koszul (q * ((r + 1 : ℕ) : ℤ)) =
        koszul p * koszul (q * r) := by
      rw [koszul_add, Nat.cast_succ, mul_add, mul_one, add_comm (q * r), koszul_add,
        ← mul_assoc, mul_assoc (koszul p), koszul_sq, mul_one]
    simp only [map_sum, map_zsmul, Finset.smul_sum]
    refine Fintype.sum_congr _ _ fun i => ?_
    let j := (Fin.natAdd p i).castSucc.succ
    rw [slice_before_face (k := 0) (m := p) (by omega) j (by simp [j]; omega),
      slice_crossing_face (k := p) (m := r) (by omega) j i.castSucc.succ
        (by simp [j, Nat.add_assoc]),
      Fin.val_natAdd, Nat.add_assoc, pow_add, ← koszul_natCast p,
      smul_smul (koszul (p + q)), hs, mul_smul, mul_smul,
      smul_comm ((-1 : ℤ) ^ (i.val + 1)) (koszul _)]

end GlobalResolutions.Prism
