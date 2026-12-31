module

public import GlobalResolutions.ScalarCup
public import GlobalResolutions.ScalarVertices
public import GlobalResolutions.ScalarInterior
public import GlobalResolutions.EndpointCup

@[expose] public section

/-!
# The component product at a proper cut

Sum over the common vertex. The interior vertices give exactly
the positive-dimensional part. The first and last vertex products
come from the two time faces.
-/

namespace GlobalResolutions.Kernel.TimeShuffle.Raw.Scalar

variable {n m : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {q : Fin (n + 1) → ℕ} (f : ∀ i, Coefficient E A (m + 1) (q i)) (x : E) (i : Fin n)

theorem positiveCup_eq_sum :
    positiveCup f x i = ∑ j, faceProduct f x j i.succ.castSucc := by
  have support (j : Fin (m + 1)) (h : faceProduct f x j i.succ.castSucc ≠ 0) :
      suspendedPrefix q i.succ = (j.val : ℤ) := by
    simpa only [Fin.val_castSucc, Cut.prefixSurplus_val] using (faceProduct_support f x h).1
  rw [positiveCup]
  split
  · rename_i h
    let v : Fin (m + 1) := ⟨(suspendedPrefix q i.succ).toNat, by omega⟩
    symm
    refine Fintype.sum_eq_single v fun j hj => ?_
    by_contra hn
    exact hj (Fin.ext (by simp [v, support j hn]))
  · symm
    refine Finset.sum_eq_zero fun j _ => ?_
    by_contra hn
    have hj := support j hn
    omega

theorem orderedCup_eq_cup : orderedCup f x i = Endpoint.cup f x i := by
  rw [orderedCup_sum, Fin.sum_univ_castSucc, Fin.sum_univ_succ, Endpoint.cup,
    positiveCup_eq_sum]
  simp only [Fin.castSucc_zero, cutAt_first, cutAt_interior, cutAt_last]
  rw [add_comm (if i.val = 0 then Endpoint.firstProduct f x else 0)]

theorem orderedCup_positive (hq : ∀ j, 0 < q j) :
    orderedCup f x i = positiveCup f x i := by
  rw [orderedCup_eq_cup, Endpoint.cup, Endpoint.firstProduct_zero f x (hq 0),
    Endpoint.lastProduct_zero f x (hq (Fin.last n))]
  simp

theorem orderedCup_prefixHeight (hq : ∀ j, 0 < q j) (hm : Cut.surplus q = (m : ℤ)) :
    orderedCup f x i = faceProduct f x (Cut.prefixHeight hq hm i.succ.castSucc) i.succ.castSucc :=
  (orderedCup_positive f x i hq).trans (positiveCup_prefixHeight f x hq hm i)

end GlobalResolutions.Kernel.TimeShuffle.Raw.Scalar
