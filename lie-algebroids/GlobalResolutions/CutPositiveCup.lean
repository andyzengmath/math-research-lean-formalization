module

public import GlobalResolutions.CutHeightSum

@[expose] public section

/-!
# Proper cuts on two positive-dimensional faces

For the cut immediately before slot i+1 the front cochain has degree
one plus the suspended prefix. This gives a pair of positive-dimensional
faces exactly for a prefix in the range from zero through m. Products
with vertex evaluation are handled by the time endpoints.
-/

noncomputable section

namespace GlobalResolutions.Kernel.TimeShuffle.Raw

open Cut

variable {n m : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {q : Fin (n + 1) → ℕ} (f : ∀ i, Coefficient E A (m + 1) (q i)) (x : E)

/-- The part of the ordered cup term in which both face dimensions are positive. -/
def positiveCup (i : Fin n) : A :=
  if h : 0 ≤ suspendedPrefix q i.succ ∧ suspendedPrefix q i.succ ≤ (m : ℤ) then
    faceProduct f x ⟨(suspendedPrefix q i.succ).toNat, by omega⟩ i.succ.castSucc
  else 0

theorem positiveCup_at (i : Fin n) (j : Fin (m + 1))
    (hj : suspendedPrefix q i.succ = (j.val : ℤ)) :
    positiveCup f x i = faceProduct f x j i.succ.castSucc := by
  rw [positiveCup, dite_eq_left (by omega)]
  congr 1
  exact Fin.ext (by simp [hj])

theorem positiveCup_outside (i : Fin n)
    (h : suspendedPrefix q i.succ < 0 ∨ (m : ℤ) < suspendedPrefix q i.succ) :
    positiveCup f x i = 0 := by
  rw [positiveCup, dite_eq_right (by omega)]

theorem positiveCup_prefixHeight (hq : ∀ i, 0 < q i) (hm : surplus q = (m : ℤ)) (i : Fin n) :
    positiveCup f x i = faceProduct f x (prefixHeight hq hm i.succ.castSucc) i.succ.castSucc := by
  apply positiveCup_at
  rw [prefixHeight_val, Fin.val_castSucc, prefixSurplus_val]

theorem heightSum_proper (i : Fin n) :
    heightSum f x i.succ.castSucc = (-1 : ℝ) ^ suspendedPrefix q i.succ • positiveCup f x i := by
  by_cases h : 0 ≤ suspendedPrefix q i.succ ∧ suspendedPrefix q i.succ ≤ (m : ℤ)
  · let j : Fin (m + 1) := ⟨(suspendedPrefix q i.succ).toNat, by omega⟩
    have hj : suspendedPrefix q i.succ = (j.val : ℤ) := (Int.toNat_of_nonneg h.1).symm
    rw [positiveCup_at f x i j hj, heightSum_at f x _ j (by
      rw [Fin.val_castSucc, prefixSurplus_val, hj]), Fin.val_castSucc, prefixSurplus_val]
  · rw [positiveCup_outside f x i (by omega), smul_zero]
    apply heightSum_zero
    rw [Fin.val_castSucc, prefixSurplus_val]
    omega

end GlobalResolutions.Kernel.TimeShuffle.Raw
