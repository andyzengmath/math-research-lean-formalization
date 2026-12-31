module

public import GlobalResolutions.ClosedSlotProduct
public import GlobalResolutions.GaugeShuffle

@[expose] public section

/-!
# Multiplication by the differential of a function

Only ordinary degree one contributes. On the right the internal crossing
and the one-form shuffle together give the negative of the deletion sign.
-/

namespace GlobalResolutions.Kernel.Bar

variable {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {p : ℕ}
    {g : Forms E A p} {x : E} {t : Times p}

/-- Vanishing of the other components holds up to every face of the simplex. -/
theorem ZeroFormAt.differential_off (hz : ZeroFormAt g x) (d : Fin (p + 1))
    (hd : d.val ≠ 1) (ht : t ∈ ordered p) : differential g d (x, t) = 0 := by
  cases d using Fin.cases with
  | zero => rfl
  | succ i =>
    have hi : i.castSucc ≠ 0 := by
      intro h
      simp [Fin.ext_iff] at h
      exact hd (by simp [h])
    have he : Set.EqOn (fun s => g i.castSucc (x, s)) 0 (ordered p) :=
      fun s hs => hz _ hi s hs
    rw [differential_succ, exteriorDerivative, extDerivWithin, fderivWithin_congr' he ht,
      fderivWithin_zero]
    apply ContinuousAlternatingMap.ext
    intro v
    simp [ContinuousAlternatingMap.alternatizeUncurryFin_apply]

private theorem right_sign {b : ℕ} (i : Fin (b + 1)) :
    (-1 : ℝ) ^ (1 - (b : ℤ)) * (-1 : ℝ) ^ (b - i.val) = -((-1 : ℝ) ^ i.val) := by
  have hn : (-1 : ℝ) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  rw [← zpow_natCast, ← zpow_add₀ hn,
    show 1 - (b : ℤ) + ((b - i.val : ℕ) : ℤ) = 1 - (i.val : ℤ) by omega,
    zpow_sub₀ hn, zpow_one, zpow_natCast, div_eq_mul_inv, ← inv_pow, inv_neg_one, neg_one_mul]

/-- On the left the derivative takes one argument with the usual deletion sign. -/
theorem ZeroFormAt.product_differential_left (hz : ZeroFormAt g x) (f : Forms E A p)
    (i : Fin p) (ht : t ∈ ordered p) (v : Fin (i.val + 1) → Times p) :
    product 1 (differential g) f i.succ (x, t) v =
      ∑ j : Fin (i.val + 1), (-1 : ℝ) ^ j.val •
        (fderivWithin ℝ (fun s => g 0 (x, s) ![]) (ordered p) t (v j) *
          f i.castSucc (x, t) (j.removeNth v)) := by
  let a : Fin (p + 1) := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_of_lt i.isLt)⟩
  rw [product_eval, Fintype.sum_eq_single ⟨(a, i.castSucc), Nat.add_comm 1 i.val⟩]
  · change (-1 : ℝ) ^ ((1 - (1 : ℤ)) * i.val) •
      wedge (exteriorDerivative (g 0)) (f i.castSucc) (x, t)
        (fun j => v (Fin.cast (Nat.add_comm 1 i.val) j)) = _
    rw [sub_self, zero_mul, zpow_zero, one_smul]
    erw [wedge_one_left (exteriorDerivative (g 0)) (f i.castSucc) (x, t) v,
      exteriorDerivative_zero_form _ _ ht]
    rfl
  · intro s hs
    have hne : s.val.1.val ≠ 1 := by
      intro h
      have he : s.val.1.val + s.val.2.val = i.val + 1 := s.property
      have h' : s.val.2.val = i.val := by omega
      exact hs (Subtype.ext (Prod.ext (Fin.ext h) (Fin.ext h')))
    rw [wedge_apply]
    simp [hz.differential_off _ hne ht]

/-- The right one-form crosses the internal degree of the left input of total degree one. -/
theorem ZeroFormAt.product_differential_right (hz : ZeroFormAt g x) (f : Forms E A p)
    (i : Fin p) (ht : t ∈ ordered p) (v : Fin (i.val + 1) → Times p) :
    product 1 f (differential g) i.succ (x, t) v =
      -∑ j : Fin (i.val + 1), (-1 : ℝ) ^ j.val •
        (f i.castSucc (x, t) (j.removeNth v) *
          fderivWithin ℝ (fun s => g 0 (x, s) ![]) (ordered p) t (v j)) := by
  let a : Fin (p + 1) := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_of_lt i.isLt)⟩
  rw [product_eval, Fintype.sum_eq_single ⟨(i.castSucc, a), rfl⟩]
  · change (-1 : ℝ) ^ ((1 - (i.val : ℤ)) * 1) •
      wedge (f i.castSucc) (exteriorDerivative (g 0)) (x, t) v = _
    rw [mul_one]
    erw [wedge_one_right (f i.castSucc) (exteriorDerivative (g 0)) (x, t) v,
      exteriorDerivative_zero_form _ _ ht,
      Finset.smul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    erw [smul_smul, right_sign j, neg_smul]
    rfl
  · intro s hs
    have hne : s.val.2.val ≠ 1 := by
      intro h
      have he : s.val.1.val + s.val.2.val = i.val + 1 := s.property
      have h' : s.val.1.val = i.val := by omega
      exact hs (Subtype.ext (Prod.ext (Fin.ext h') (Fin.ext h)))
    rw [wedge_apply]
    simp [hz.differential_off _ hne ht]

end GlobalResolutions.Kernel.Bar
