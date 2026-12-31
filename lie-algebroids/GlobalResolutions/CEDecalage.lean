module

public import GlobalResolutions.CEPermutation

@[expose] public section

/-!
# The décalage exponent on ordered degrees
-/

namespace GlobalResolutions.Kernel.CE

/-- Each original degree occurs once for every input to its right. -/
noncomputable def decalage : List ℤ → ℤ
  | [] => 0
  | d :: ds => (ds.length : ℤ) * d + decalage ds

theorem decalage_ofFn {n : ℕ} (d : Fin n → ℤ) :
    decalage (List.ofFn d) = ∑ i, ((n : ℤ) - i.val - 1) * d i := by
  induction n with
  | zero => simp [decalage]
  | succ n ih =>
    rw [List.ofFn_succ, decalage, List.length_ofFn, ih, Fin.sum_univ_succ]
    congr 1
    · simp
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Fin.val_succ, Nat.cast_succ]
      ring

theorem decalage_append (u v : List ℤ) :
    decalage (u ++ v) = decalage u + v.length * u.sum + decalage v := by
  induction u with
  | nil => simp [decalage]
  | cons d u ih =>
    rw [List.cons_append, decalage, decalage, ih, List.sum_cons,
      List.length_append, Nat.cast_add]
    ring

/-- The first argument of the outer bracket has the degree of the
inner bracket. The two signs leave the insertion exponent i(j−1). -/
theorem decalage_insertion (u v : List ℤ) :
    koszul (decalage u) *
        koszul (decalage ((u.sum + u.length - 2) :: v)) =
      koszul (decalage (u ++ v)) * koszul ((u.length : ℤ) * v.length) := by
  rw [← koszul_add, decalage_append, decalage]
  have h : decalage u + (v.length * (u.sum + u.length - 2) + decalage v) =
      (decalage u + v.length * u.sum + decalage v + u.length * (v.length : ℤ)) -
        (v.length + (v.length : ℤ)) := by ring
  rw [h, koszul_sub, koszul_add (v.length : ℤ), koszul_sq, mul_one, koszul_add]

end GlobalResolutions.Kernel.CE
