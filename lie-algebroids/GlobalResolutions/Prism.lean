module

public import GlobalResolutions.Sign
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.GroupWithZero.Action

@[expose] public section

/-!
# The alternating sums of the normalized prism

Pointwise identities for the inner differential and the Alexander–Whitney product
in Lemma 8.1. The sums take values in a single additive group, e.g. a Hom group
between the fibers at the two endpoints of the simplex.
-/

namespace GlobalResolutions.Prism

variable {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

/-- Alternating prism evaluations in simplicial degree `p`. -/
def prism {p : ℕ} (a : Fin p → A) : A :=
  ∑ i, (-1 : ℤ) ^ i.val • a i

/-- The `p` inner faces are indexed by `j : Fin p`, representing deletion of vertex `j+1`. -/
def inner {p : ℕ} (a : Fin p → A) : A :=
  ∑ j, (-1 : ℤ) ^ (j.val + 1) • a j

@[simp] theorem prism_zero (a : Fin 0 → A) : prism a = 0 := rfl

@[simp] theorem prism_one (a : Fin 1 → A) : prism a = a 0 := by
  simp [prism]

@[simp] theorem inner_zero (a : Fin 0 → A) : inner a = 0 := rfl

/-- An additive change of coefficients, such as restriction, commutes with the prism. -/
theorem map_prism {p : ℕ} (f : A →+ B) (a : Fin p → A) :
    f (prism a) = prism (fun i => f (a i)) := by
  simp only [prism, map_sum, map_zsmul]

/-- The zero-degree case has no inner faces on either side. -/
theorem inner_prism_zero (hd : Fin 0 → Fin 0 → A) (dh : Fin 1 → Fin 0 → A) :
    inner (fun j => prism (fun i => hd i j)) + prism (fun i => inner (dh i)) = 0 := by
  simp

/-- The pointwise inner prism identity in degree `p = n+1`.
Here `hd i j` evaluates on `hᵢ dⱼ₊₁` and `dh i j` on `dⱼ₊₁ hᵢ`.
The hypotheses are the two face relations and the seam relation. -/
theorem inner_prism {n : ℕ} (hd : Fin (n + 1) → Fin n → A)
    (dh : Fin (n + 2) → Fin (n + 1) → A)
    (before : ∀ (i : Fin (n + 1)) (j : Fin n), j.castSucc < i → dh i.succ j.castSucc = hd i j)
    (after : ∀ (i : Fin (n + 1)) (j : Fin n), i ≤ j.castSucc → dh i.castSucc j.succ = hd i j)
    (seam : ∀ i : Fin (n + 1), dh i.succ i = dh i.castSucc i) :
    inner (fun j => prism (fun i => hd i j)) + prism (fun i => inner (dh i)) = 0 := by
  let a (i : Fin (n + 1)) (j : Fin n) :=
    (-1 : ℤ) ^ i.val • (-1 : ℤ) ^ (j.val + 1) • hd i j
  let b (i : Fin (n + 2)) (j : Fin (n + 1)) :=
    (-1 : ℤ) ^ i.val • (-1 : ℤ) ^ (j.val + 1) • dh i j
  -- Compress the two adjacent seam entries in column j to a single zero.
  let c (i j : Fin (n + 1)) := if i = j then 0 else b (j.castSucc.succAbove i) j
  have column (j : Fin (n + 1)) : ∑ i, b i j = ∑ i, c i j := by
    rw [Fin.sum_univ_succAbove _ j.castSucc, Fin.sum_univ_succAbove _ j,
      Fin.sum_univ_succAbove (fun i => c i j) j]
    simp [c, b, seam, pow_succ, Fin.succAbove_ne]
  -- Skipping the diagonal in row i now gives exactly the negatives of the first sum.
  have row (i : Fin (n + 1)) : ∑ j, c i j = -∑ j, a i j := by
    rw [Fin.sum_univ_succAbove _ i, show c i i = 0 from ite_eq_left rfl, zero_add,
      ← Finset.sum_neg_distrib]
    refine Fintype.sum_congr _ _ fun j => ?_
    simp only [c, ite_eq_right (Fin.ne_succAbove i j)]
    rcases lt_or_ge j.castSucc i with hj | hj
    · rw [Fin.succAbove_of_castSucc_lt _ _ hj, Fin.succAbove_castSucc_of_le _ _ hj.le]
      simp [a, b, before i j hj, pow_succ]
    · rw [Fin.succAbove_of_le_castSucc _ _ hj,
        Fin.succAbove_castSucc_of_lt _ _ (Fin.le_castSucc_iff.mp hj)]
      simp [a, b, after i j hj, pow_succ]
  have h₁ : inner (fun j => prism (fun i => hd i j)) = ∑ i, ∑ j, a i j := by
    simp only [inner, prism, a, Finset.smul_sum]
    rw [Finset.sum_comm]
    exact Fintype.sum_congr _ _ fun i => Fintype.sum_congr _ _ fun j => smul_comm _ _ _
  have h₂ : prism (fun i => inner (dh i)) = ∑ j, ∑ i, b i j := by
    simp only [inner, prism, b, Finset.smul_sum]
    rw [Finset.sum_comm]
  rw [h₁, h₂, Fintype.sum_congr _ _ column, Finset.sum_comm (f := fun j i => c i j),
    Fintype.sum_congr _ _ row, Finset.sum_neg_distrib, add_neg_cancel]

/-- The pointwise Alexander–Whitney product rule for the prism.
`v` is the unsigned composition on each prism simplex. In the first block
`left` composes with the fixed back factor at time one. In the second,
`right` composes with the fixed front factor at time zero. Allowing distinct
domains accommodates different intermediate fibers at the two cuts.
The front internal degree `q` is an arbitrary integer. -/
theorem prism_product {p r : ℕ} (q : ℤ) (left : A →+ C) (right : B →+ C)
    (α : Fin p → A) (β : Fin r → B) (v : Fin (p + r) → C)
    (front : ∀ i : Fin p, v (Fin.castAdd r i) = left (α i))
    (back : ∀ i : Fin r, v (Fin.natAdd p i) = right (β i)) :
    prism (fun i => koszul (q * r) • v i) =
      koszul (q * r) • left (prism α) +
      koszul (p + q) • koszul (q * ((r - 1 : ℕ) : ℤ)) • right (prism β) := by
  simp only [prism, map_sum, map_zsmul, Finset.smul_sum]
  rw [Fin.sum_univ_add]
  congr 1
  · refine Fintype.sum_congr _ _ fun i => ?_
    rw [Fin.val_castAdd, front, smul_comm]
  · refine Fintype.sum_congr _ _ fun i => ?_
    have hr : 1 ≤ r := Nat.zero_lt_of_lt i.isLt
    have hs : koszul (p + q) * koszul (q * ((r - 1 : ℕ) : ℤ)) =
        koszul p * koszul (q * r) := by
      rw [← koszul_add, ← koszul_add, Nat.cast_sub hr, Nat.cast_one, mul_sub, mul_one]
      congr 1
      omega
    rw [Fin.val_natAdd, back, pow_add, ← koszul_natCast p,
      smul_smul (koszul (p + q)), hs, mul_smul, mul_smul,
      smul_comm ((-1 : ℤ) ^ i.val) (koszul _)]

end GlobalResolutions.Prism
