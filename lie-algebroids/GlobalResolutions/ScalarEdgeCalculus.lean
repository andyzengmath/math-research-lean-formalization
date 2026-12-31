module

public import GlobalResolutions.ScalarEdgeFactor
public import GlobalResolutions.BarEdgeDerivative
import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# The derivative of an edge slot

At a function the relative derivative supplies the one-form in
the marked integral. In every positive degree both sides vanish.
-/

open Set

namespace GlobalResolutions.Kernel.TimeShuffle.Raw.Edge

variable {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {k : ℕ}

theorem value_zero (g : Coefficient E A 0 k) (x : E) (hk : 0 < k) : value g x = 0 := by
  funext s
  exact ContinuousAlternatingMap.map_coord_zero _ ⟨0, hk⟩ rfl

theorem one_zero (g : Coefficient E A 0 k) (x : E) (hk : k ≠ 1) : one g x = 0 := by
  funext s
  exact ite_eq_right hk

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E} {x : E}
    {g : Coefficient E A 0 k}

theorem continuous_one (hg : Bar.SmoothForm P g) (hx : x ∈ P) :
    ContinuousOn (one g x) (Icc 0 1) := by
  by_cases h : k = 1
  · subst k
    let G : Bar.Forms E A 1 :=
      Fin.cases (motive := fun i => Bar.Form E A 1 i.val) 0
        (Fin.cases (motive := fun i => Bar.Form E A 1 i.succ.val) g (fun i => Fin.elim0 i))
    have hG : Bar.SmoothForms P G := by
      intro i
      fin_cases i
      · exact Bar.smoothForm_zero
      · exact hg
    exact Bar.Edge.continuousOn_factor hG hx
  · rw [one_zero g x h]
    exact continuousOn_const

/-- The edge path is traversed from coordinate one to zero. -/
theorem derivative_value (hg : Bar.SmoothForm P g) (hx : x ∈ P)
    (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (value g x) (-one (Bar.exteriorDerivative g) x s) (Icc 0 1) s := by
  cases k with
  | zero =>
    let G : Bar.Forms E A 1 :=
      Fin.cases (motive := fun i => Bar.Form E A 1 i.val) g (fun _ => 0)
    have hG : Bar.SmoothForms P G := by
      intro i
      fin_cases i
      · exact hg
      · exact Bar.smoothForm_zero
    exact Bar.Edge.hasDerivWithinAt_value hG hx s hs
  | succ k =>
    rw [value_zero g x (Nat.succ_pos k), one_zero _ _ (by omega), Pi.zero_apply, neg_zero]
    exact (hasDerivAt_const s (0 : A)).hasDerivWithinAt

end GlobalResolutions.Kernel.TimeShuffle.Raw.Edge
