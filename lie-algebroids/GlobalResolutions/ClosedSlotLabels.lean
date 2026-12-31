module

public import GlobalResolutions.ClosedSlotPairs

@[expose] public section

/-!
# Labels after composing a degree-zero slot with either neighbor
-/

open GlobalResolutions.Kernel.Twist

namespace GlobalResolutions.Kernel.Bar.ClosedSlot

variable {p k : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    (m : Fin (k + 2) → ℤ) (f : Input (k + 2) → Forms E A p) (x : E)

/-- When one of the two morphisms has total degree zero, compose in the
original order, delete its degree and omit the intermediate object. -/
theorem pairSeries_at (a : Fin (k + 1)) (i : Fin (k + 2)) (hm : m i = 0)
    (ha : i = a.castSucc ∨ i = a.succ) :
    pairSeries m f x a =
      faceSeries (m ∘ i.succAbove)
        (Sum.elim (fun j => f (.inl (a.succ.castSucc.succAbove j)))
          (Function.update (fun j => f (.inr (i.succAbove j))) a
            (product (m a.succ) (f (.inr a.succ)) (f (.inr a.castSucc))))) x := by
  have outside (j : Fin (k + 1)) (hj : j ≠ a) : a.succ.succAbove j = i.succAbove j := by
    rcases ha with rfl | rfl
    · simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
      split_ifs <;> omega
    · rfl
  have hd : Function.update (m ∘ a.succ.succAbove) a (m a.succ + m a.castSucc) =
      m ∘ i.succAbove := by
    funext j
    by_cases hj : j = a
    · subst j
      rcases ha with rfl | rfl <;> simp [hm]
    · rw [Function.update_of_ne hj, Function.comp_apply, outside j hj]
      rfl
  dsimp only [pairSeries]
  rw [Change.mapPair_degrees, Change.mapPair_replace, hd]
  congr 2
  funext j
  by_cases hj : j = a
  · subst j
    simp only [Function.update_self]
  · rw [Function.update_of_ne hj, Function.update_of_ne hj, outside j hj]

end GlobalResolutions.Kernel.Bar.ClosedSlot
