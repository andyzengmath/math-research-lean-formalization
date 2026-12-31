module

public import GlobalResolutions.CEGradedComm
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.List.FinRange

@[expose] public section

/-!
# Koszul signs of arbitrary permutations

Each inversion contributes the product of the degrees of the two
crossing entries. Multiplying an ordered product by this sign makes it
invariant under adjacent swaps and hence under permutations.
-/

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable {n : ℕ}

/-- Weighted inversions of the tuple read in the order given by σ. -/
def inversionWeight (d : Fin n → ℤ) (σ : Equiv.Perm (Fin n)) : ℤ :=
  ∑ i, ∑ j, if i < j ∧ σ j < σ i then d (σ i) * d (σ j) else 0

variable {ι : Type*} [LinearOrder ι]

/-- Count the inversions involving the head, then the inversions in the tail. -/
def listInversionWeight (d : ι → ℤ) : List ι → ℤ :=
  List.rec (motive := fun _ => ℤ) 0 fun i l s =>
    (l.map fun j => if j < i then d i * d j else 0).sum + s

private theorem listInversionWeight_cons (d : ι → ℤ) (i : ι) (l : List ι) :
    listInversionWeight d (i :: l) =
      (l.map fun j => if j < i then d i * d j else 0).sum + listInversionWeight d l := rfl

theorem listInversionWeight_ofFn (d : ι → ℤ) (w : Fin n → ι) :
    listInversionWeight d (List.ofFn w) =
      ∑ i, ∑ j, if i < j ∧ w j < w i then d (w i) * d (w j) else 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ, listInversionWeight_cons, List.map_ofFn, Fin.sum_ofFn, ih]
    simp only [Fin.sum_univ_succ, Fin.succ_lt_succ_iff, Fin.succ_pos, Fin.not_lt_zero,
      false_and, true_and, ite_false, zero_add, Function.comp_apply]

variable (A : Type*) [CommRing A] (G : ℕ → Type*)
    [∀ i, AddCommGroup (G i)] [∀ i, Module A (G i)]

private theorem signed_prod_map_swap (v : ι → Split A G) (d : ι → ℤ)
    (hv : ∀ i, Homogeneous A G (d i) (v i)) {i j : ι} (hij : i < j) (l : List ι) :
    koszul (listInversionWeight d (j :: i :: l)) • ((j :: i :: l).map v).prod =
      koszul (listInversionWeight d (i :: j :: l)) • ((i :: j :: l).map v).prod := by
  have hw : listInversionWeight d (j :: i :: l) =
      listInversionWeight d (i :: j :: l) + d i * d j := by
    simp only [listInversionWeight_cons, List.map_cons, List.sum_cons, ite_eq_left hij,
      ite_eq_right hij.not_gt, zero_add, mul_comm (d j) (d i)]
    ac_rfl
  simp only [hw, koszul_add, mul_smul, List.map_cons, List.prod_cons]
  rw [← mul_assoc, ← mul_assoc, homogeneous_comm A G (hv i) (hv j), smul_mul_assoc]

/-- The signed ordered product depends only on the multiset of indices. -/
theorem signed_prod_map_perm (v : ι → Split A G) (d : ι → ℤ)
    (hv : ∀ i, Homogeneous A G (d i) (v i)) {l r : List ι} (h : l.Perm r) :
    koszul (listInversionWeight d l) • (l.map v).prod =
      koszul (listInversionWeight d r) • (r.map v).prod := by
  induction h with
  | nil => rfl
  | cons i p ih =>
    have hm := (p.map fun j => if j < i then d i * d j else 0).sum_eq
    simp only [listInversionWeight_cons, hm, koszul_add, mul_smul, List.map_cons,
      List.prod_cons, ← mul_smul_comm, ih]
  | swap i j l =>
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact signed_prod_map_swap A G v d hv hij l
    · rfl
    · exact (signed_prod_map_swap A G v d hv hji l).symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Reordering any homogeneous tuple contributes its weighted inversion sign. -/
theorem prod_ofFn_perm (v : Fin n → Split A G) (d : Fin n → ℤ)
    (hv : ∀ i, Homogeneous A G (d i) (v i)) (σ : Equiv.Perm (Fin n)) :
    (List.ofFn (v ∘ σ)).prod = koszul (inversionWeight d σ) • (List.ofFn v).prod := by
  have h := signed_prod_map_perm A G v d hv (σ.ofFn_comp_perm id)
  have hid : listInversionWeight d (List.ofFn id) = 0 := by
    have hn (i j : Fin n) : ¬(i < j ∧ j < i) := fun h => h.1.not_gt h.2
    simp only [listInversionWeight_ofFn, id, hn, ite_false, Finset.sum_const_zero]
  have hσ : listInversionWeight d (List.ofFn (id ∘ σ)) = inversionWeight d σ :=
    listInversionWeight_ofFn d (id ∘ σ)
  rw [hid, hσ, koszul_zero, one_smul, List.map_ofFn, List.map_ofFn] at h
  change koszul (inversionWeight d σ) • (List.ofFn (v ∘ σ)).prod = (List.ofFn v).prod at h
  rw [← h, ← mul_smul, koszul_sq, one_smul]

end GlobalResolutions.Kernel.CE
