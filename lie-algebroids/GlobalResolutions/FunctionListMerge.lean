module

public import GlobalResolutions.FunctionMergeIntegrals
public import GlobalResolutions.FunctionSegment

@[expose] public section

/-!
# The two adjacent products as traces

The left product appends the zero-form inside a block. The right
product prepends it and incurs the forms-first crossing.
-/

open MeasureTheory
open GlobalResolutions.Kernel.Twist GlobalResolutions.Kernel.TimeShuffle

noncomputable section

namespace GlobalResolutions.Kernel.Bar.FunctionWord

variable {d : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    (l r : List (Letter E A d)) (a : Letter E A d) (t : ℤ) (g : Forms E A (d + 1)) (x : E)

theorem raw_mergeLeft :
    raw (l ++ mergeLeft a t g :: r) x =
      wall (l ++ a :: r) (l.length + 1) (l.length + 1) (g 0) x := by
  obtain ⟨n, i, v, hi, hv, ha, _, hu⟩ := index_slot l r a
  rw [← hu (mergeLeft a t g), raw_ofFn, ← hv, wall_ofFn, ← hi]
  exact rawFin_left v _ i t g (fun _ h => Function.update_of_ne h _ _) x
    (by rw [Function.update_self, ha])

theorem raw_mergeRight :
    raw (l ++ mergeRight a t g :: r) x =
      (-1 : ℝ) ^ (t * (a.2.1.val : ℤ)) •
        wall (l ++ a :: r) l.length (l.length + 1) (g 0) x := by
  obtain ⟨n, i, v, hi, hv, ha, _, hu⟩ := index_slot l r a
  rw [← hu (mergeRight a t g), raw_ofFn, ← hv, wall_ofFn, ← hi]
  have e := rawFin_right v (Function.update v i (mergeRight a t g)) i t g
    (fun _ h => Function.update_of_ne h _ _) x (by rw [Function.update_self, ha])
  rw [ha] at e
  exact e

end GlobalResolutions.Kernel.Bar.FunctionWord
