module

public import GlobalResolutions.ScalarCut

@[expose] public section

/-!
# Choosing the vertex for a proper cut

The desired simplex degree is an integer. When it is an actual
vertex label, use the two faces meeting at that vertex. Summing
over every possible label gives the same product.
-/

noncomputable section

namespace GlobalResolutions.Kernel.TimeShuffle.Raw.Scalar

variable {n p : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {q : Fin (n + 1) → ℕ} (f : ∀ i, Bar.Form E A p (q i)) (x : E) (i : Fin n)

/-- The ordered cup term before applying the suspended prefix sign. -/
def orderedCup : A :=
  if h : 0 ≤ 1 + suspendedPrefix q i.succ ∧ 1 + suspendedPrefix q i.succ ≤ (p : ℤ) then
    cutAt f x i ⟨(1 + suspendedPrefix q i.succ).toNat, by omega⟩
  else 0

theorem orderedCup_at (v : Fin (p + 1)) (hv : 1 + suspendedPrefix q i.succ = (v.val : ℤ)) :
    orderedCup f x i = cutAt f x i v := by
  rw [orderedCup, dite_eq_left (by omega)]
  congr 1
  exact Fin.ext (by simp [hv])

theorem orderedCup_outside (h : 1 + suspendedPrefix q i.succ < 0 ∨
    (p : ℤ) < 1 + suspendedPrefix q i.succ) : orderedCup f x i = 0 := by
  rw [orderedCup, dite_eq_right (by omega)]

theorem orderedCup_sum : orderedCup f x i = ∑ v, cutAt f x i v := by
  rw [orderedCup]
  split
  · rename_i h
    let v : Fin (p + 1) := ⟨(1 + suspendedPrefix q i.succ).toNat, by omega⟩
    symm
    refine Fintype.sum_eq_single v fun j hj => ?_
    by_contra hn
    apply hj
    exact Fin.ext (by simp [v, (cutAt_support f x hn).1])
  · symm
    refine Finset.sum_eq_zero fun j _ => ?_
    by_contra hn
    have hv := (cutAt_support f x hn).1
    omega

theorem orderedCup_degree (h : orderedCup f x i ≠ 0) :
    2 + Cut.surplus q = (p : ℤ) := by
  rw [orderedCup] at h
  split at h
  · obtain ⟨hl, hr⟩ := cutAt_support f x h
    omega
  · exact (h rfl).elim

end GlobalResolutions.Kernel.TimeShuffle.Raw.Scalar
