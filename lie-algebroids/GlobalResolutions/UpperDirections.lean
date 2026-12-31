module

public import GlobalResolutions.UpperTangent
public import GlobalResolutions.AssignedProduct
import Mathlib.Algebra.GroupWithZero.Action.Pi

@[expose] public section

/-!
# Basic directions in the upper-face chart

Each block contributes its time axes and height axes to the two
corresponding coordinate ranges in the target.
-/

namespace GlobalResolutions.Kernel.Upper

open TimeShuffle (direction)

variable {l r a b : ℕ}

private theorem append_zero (l r : ℕ) :
    Fin.append (0 : Times l) (0 : Times r) = 0 := by
  funext k
  cases k using Fin.addCases <;> simp

private theorem castAdd_ne_natAdd (i : Fin l) (j : Fin r) : i.castAdd r ≠ j.natAdd l :=
  finSumFinEquiv.injective.ne (Sum.inl_ne_inr (a := i) (b := j))

private theorem append_single_left (r : ℕ) (i : Fin l) (s : ℝ) :
    Fin.append (Pi.single i s : Times l) (0 : Times r) = Pi.single (i.castAdd r) s := by
  funext k
  cases k using Fin.addCases with
  | left j => simp [Pi.single_apply]
  | right j =>
    simp [Pi.single_eq_of_ne (castAdd_ne_natAdd i j).symm]

private theorem append_single_right (l : ℕ) (j : Fin r) (s : ℝ) :
    Fin.append (0 : Times l) (Pi.single j s : Times r) = Pi.single (j.natAdd l) s := by
  funext k
  cases k using Fin.addCases with
  | left i =>
    simp [Pi.single_eq_of_ne (castAdd_ne_natAdd i j)]
  | right i => simp [Pi.single_apply]

theorem chartTangent_front_time (c : ℝ) (i : Fin l) :
    chartTangent l r a b c (direction (.inl i), 0) =
      (1 - c) • direction (.inl (i.castAdd r)) := by
  simp [chartTangent_apply, direction, append_zero, append_single_left, ← Pi.single_smul']

theorem chartTangent_back_time (c : ℝ) (j : Fin r) :
    chartTangent l r a b c (0, direction (.inl j)) =
      c • direction (.inl (j.natAdd l)) := by
  simp [chartTangent_apply, direction, append_zero, append_single_right, ← Pi.single_smul']

theorem chartTangent_front_height (c : ℝ) (i : Fin a) :
    chartTangent l r a b c (direction (.inr i), 0) = direction (.inr (i.castAdd b)) := by
  simp [chartTangent_apply, direction, append_zero, append_single_left]

theorem chartTangent_back_height (c : ℝ) (j : Fin b) :
    chartTangent l r a b c (0, direction (.inr j)) = direction (.inr (j.natAdd a)) := by
  simp [chartTangent_apply, direction, append_zero, append_single_right]

end GlobalResolutions.Kernel.Upper
