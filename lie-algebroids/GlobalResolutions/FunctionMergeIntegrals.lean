module

public import GlobalResolutions.FunctionInterpose

@[expose] public section

/-!
# The two interior traces are the zero-form products

Both shortened words have the same ordinary degrees and assignments.
The later merger carries the crossing of the function coefficient
past the form on its right.
-/

open MeasureTheory
open GlobalResolutions.Kernel.Twist GlobalResolutions.Kernel.TimeShuffle

noncomputable section

namespace GlobalResolutions.Kernel.Bar.FunctionWord

variable {n d : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

section Indexed

variable (u v : Fin n → Letter E A d) (i : Fin n) (t : ℤ) (g : Forms E A (d + 1))
    (h : ∀ j, j ≠ i → v j = u j) (x : E)

include h

theorem rawFin_left (hv : v i = mergeLeft (u i) t g) :
    rawFin v x = traceFin u (i.val + 1) (i.val + 1) (g 0) x := by
  rw [rawFin_at u v i h (by rw [hv]; rfl) x]
  unfold traceFin
  refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  unfold Raw.topValue shortTrace
  refine Finset.sum_congr rfl fun e _ => congrArg (Raw.shuffleWeight 0 e • ·) ?_
  unfold Raw.blockProduct orderedProduct
  refine insert_after _ _ ?_ ?_
  · intro j hj
    simp only [Raw.block, h j hj]
  · unfold Raw.block
    simp only [hv, mergeLeft, productPiece_zero_right, IgusaTime.value, neighbor,
      dite_eq_left i.isLt, slotPath, sampleTime]
    erw [Subsingleton.elim (0 : Fin 0 → Times (d + 1)) ![]]
    rfl

theorem rawFin_right (hv : v i = mergeRight (u i) t g) :
    rawFin v x = (-1 : ℝ) ^ (t * ((u i).2.1.val : ℤ)) •
      traceFin u i.val (i.val + 1) (g 0) x := by
  rw [rawFin_at u v i h (by rw [hv]; rfl) x]
  unfold traceFin
  rw [← integral_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  unfold Raw.topValue shortTrace
  simp only [Finset.smul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [smul_comm _ (Raw.shuffleWeight _ _)]
  refine congrArg (Raw.shuffleWeight 0 e • ·) ?_
  unfold Raw.blockProduct orderedProduct
  refine insert_before _ _ ?_ _ ?_
  · intro j hj
    simp only [Raw.block, h j hj]
  · unfold Raw.block
    simp only [hv, mergeRight, productPiece_zero_left, IgusaTime.value, neighbor,
      dite_eq_left i.isLt, slotPath, sampleTime]
    erw [Subsingleton.elim (0 : Fin 0 → Times (d + 1)) ![]]
    rfl

end Indexed

end GlobalResolutions.Kernel.Bar.FunctionWord
