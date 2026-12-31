module

public import GlobalResolutions.ClosedSlotVertex

@[expose] public section

/-!
# The factors at the two outer proper cuts
-/

open GlobalResolutions.Kernel.Twist

namespace GlobalResolutions.Kernel.Bar.ClosedSlot

variable {p k : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {x : E}

private theorem unary_at_length {n : ℕ} (m : Fin n → ℤ) (f : Input n → Forms E A p)
    (hn : n = 1) (g : Forms E A p) (he : ∀ j, f (.inr j) = g) (h : ZeroFormAt g x) :
    faceSeries m f x = atVertices g x := by
  subst n
  rw [← he 0] at h ⊢
  exact faceSeries_unary m h

variable (m : Fin (k + 2) → ℤ) {f : Input (k + 2) → Forms E A p}

theorem back_at_source (h : ZeroFormAt (f (.inr 0)) x) :
    backSeries m f x (0 : Fin (k + 1)).succ.castSucc = atVertices (f (.inr 0)) x := by
  refine unary_at_length _ _ rfl _ ?_ h
  intro j
  change Fin 1 at j
  rw [Fin.eq_zero j]
  rfl

theorem front_at_target (h : ZeroFormAt (f (.inr (Fin.last (k + 1)))) x) :
    frontSeries m f x (Fin.last k).succ.castSucc =
      atVertices (f (.inr (Fin.last (k + 1)))) x := by
  refine unary_at_length _ _ (by simp) _ ?_ h
  intro j
  apply congrArg f
  apply congrArg Sum.inr
  apply Fin.ext
  change j.val + (k + 1) = k + 1
  have hj : j.val < k + 2 - (k + 1) := j.isLt
  omega

/-- Drop the first morphism in source order, together with its source. -/
theorem front_at_source (f : Input (k + 2) → Forms E A p) (x : E) :
    frontSeries m f x (0 : Fin (k + 1)).succ.castSucc =
      faceSeries (m ∘ Fin.succ) (fun i => f (Sum.map Fin.succ Fin.succ i)) x := by
  refine congrArg (fun a => faceSeries (m ∘ Fin.succ) a x) ?_
  funext i
  cases i <;> rfl

/-- Drop the last morphism in source order, together with its target. -/
theorem back_at_target (f : Input (k + 2) → Forms E A p) (x : E) :
    backSeries m f x (Fin.last k).succ.castSucc =
      faceSeries (m ∘ Fin.castSucc) (fun i => f (Sum.map Fin.castSucc Fin.castSucc i)) x := by
  refine congrArg (fun a => faceSeries (m ∘ Fin.castSucc) a x) ?_
  funext i
  cases i <;> rfl

end GlobalResolutions.Kernel.Bar.ClosedSlot
