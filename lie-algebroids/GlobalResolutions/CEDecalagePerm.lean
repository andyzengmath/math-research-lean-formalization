module

public import GlobalResolutions.CEDecalage
public import Mathlib.GroupTheory.Perm.Fin

@[expose] public section

/-!
# Décalage for arbitrary permutations

The shifted and unshifted inversion weights differ by a constant
contribution for every inversion and by the two crossing degrees.
The latter contribution cancels the change in the décalage sign.
-/

namespace GlobalResolutions.Kernel.CE

private theorem koszul_sum {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    koszul (∑ i ∈ s, f i) = ∏ i ∈ s, koszul (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.prod_empty, koszul_zero]
  | insert i s hi ih => rw [Finset.sum_insert hi, koszul_add, ih, Finset.prod_insert hi]

/-- With every input in degree one, the Koszul sign is the ordinary permutation sign. -/
theorem koszul_inversionWeight_one {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    koszul (inversionWeight (fun _ => 1) σ) = (σ.sign : ℤ) := by
  rw [inversionWeight, koszul_sum, σ.sign_eq_prod_prod_Ioi, Units.coe_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [koszul_sum, Units.coe_prod, ← Finset.filter_lt_eq_Ioi, Finset.prod_filter]
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases h : i < j
  · rcases lt_or_gt_of_ne (σ.injective.ne h.ne) with hσ | hσ <;> simp [h, hσ, hσ.not_gt]
  · simp [h]

section

variable {ι : Type*} [LinearOrder ι]

-- Making an adjacent pair into an inversion adds twice the degree of the larger index.
private noncomputable def decalageCorrection (d : ι → ℤ) (l : List ι) : ℤ :=
  listInversionWeight (fun i => d i + 1) l + decalage (l.map d) -
    (listInversionWeight (fun _ => 1) l + listInversionWeight d l)

private theorem decalageCorrection_swap (d : ι → ℤ) {i j : ι} (h : i < j) (l : List ι) :
    koszul (decalageCorrection d (j :: i :: l)) = koszul (decalageCorrection d (i :: j :: l)) := by
  have hw : decalageCorrection d (j :: i :: l) =
      decalageCorrection d (i :: j :: l) + (d j + d j) := by
    simp only [decalageCorrection, listInversionWeight, List.map_cons, List.sum_cons,
      ite_eq_left h, ite_eq_right h.not_gt, decalage, List.length_cons, Nat.cast_succ]
    ring
  rw [hw, koszul_add, koszul_add, koszul_sq, mul_one]

private theorem decalageCorrection_perm (d : ι → ℤ) {l r : List ι} (h : l.Perm r) :
    koszul (decalageCorrection d l) = koszul (decalageCorrection d r) := by
  induction h with
  | nil => rfl
  | @cons i l r p ih =>
    have hm (f : ι → ℤ) := (p.map f).sum_eq
    suffices decalageCorrection d (i :: l) =
        decalageCorrection d (i :: r) - decalageCorrection d r + decalageCorrection d l by
      rw [this, koszul_add, ih, ← koszul_add, sub_add_cancel]
    simp only [decalageCorrection, listInversionWeight, List.map_cons, decalage, List.length_map,
      p.length_eq, hm]
    ring
  | swap i j l =>
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact decalageCorrection_swap d hij l
    · rfl
    · exact (decalageCorrection_swap d hji l).symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end

private theorem listInversionWeight_id {n : ℕ} (d : Fin n → ℤ) :
    listInversionWeight d (List.ofFn id) = 0 := by
  have hn (i j : Fin n) : ¬(i < j ∧ j < i) := fun h => h.1.not_gt h.2
  simp only [listInversionWeight_ofFn, id, hn, ite_false, Finset.sum_const_zero]

/-- Décalage turns the graded alternating sign into the shifted symmetric sign. -/
theorem decalage_perm {n : ℕ} (d : Fin n → ℤ) (σ : Equiv.Perm (Fin n)) :
    koszul (inversionWeight (fun i => d i + 1) σ) * koszul (decalage (List.ofFn (d ∘ σ))) =
      koszul (decalage (List.ofFn d)) * (σ.sign : ℤ) * koszul (inversionWeight d σ) := by
  have h := decalageCorrection_perm d (σ.ofFn_comp_perm id)
  have hσ (a : Fin n → ℤ) :
      listInversionWeight a (List.ofFn σ) = inversionWeight a σ :=
    listInversionWeight_ofFn a σ
  simp only [decalageCorrection, hσ, listInversionWeight_id, List.map_ofFn, zero_add, sub_zero,
    Function.comp_id, Function.id_comp] at h
  rw [← koszul_add, ← koszul_inversionWeight_one, mul_assoc, ← koszul_add, ← h,
    ← koszul_add, sub_add_cancel]

end GlobalResolutions.Kernel.CE
