module

public import GlobalResolutions.ClosedSlotProduct
public import GlobalResolutions.BarAlgebraInputForms

@[expose] public section

/-!
# Transforming relative forms

The factors g send new coordinates to old coordinates, and u sends old
to new. The derivative occurs only in the structure forms.
-/

open GlobalResolutions.Kernel.Twist

noncomputable section

namespace GlobalResolutions.Kernel.Bar.FrameChange

variable {p k : ℕ} {E R : Type*} [NormedRing R] [NormedAlgebra ℝ R]

/-- Apply the two gauge formulas using the full relative forms. -/
def transform (m : Fin k → ℤ) (f : Input k → Forms E R p)
    (g u : Fin (k + 1) → Forms E R p) : Input k → Forms E R p
  | .inl j => product 1 (product 0 (u j) (f (.inl j))) (g j) +
      product 0 (u j) (differential (g j))
  | .inr j => product (m j) (product 0 (u j.succ) (f (.inr j))) (g j.castSucc)

variable {x : E} {g u : Fin (k + 1) → Forms E R p}
    (hz : ∀ j, ZeroFormAt (g j) x) (hzu : ∀ j, ZeroFormAt (u j) x)

include hz hzu

theorem transform_object (m : Fin k → ℤ) (f : Input k → Forms E R p)
    (j : Fin (k + 1)) (d : Fin (p + 1)) (t : Times p) (ht : t ∈ ordered p)
    (v : Fin d.val → Times p) :
    transform m f g u (.inl j) d (x, t) v =
      u j 0 (x, t) ![] * f (.inl j) d (x, t) v * g j 0 (x, t) ![] +
        u j 0 (x, t) ![] * differential (g j) d (x, t) v := by
  rw [transform, Pi.add_apply, Pi.add_apply, add_apply,
    (hz j).product_right _ _ d ht, (hzu j).product_left _ d ht, (hzu j).product_left _ d ht]

theorem transform_arrow (m : Fin k → ℤ) (f : Input k → Forms E R p)
    (j : Fin k) (d : Fin (p + 1)) (t : Times p) (ht : t ∈ ordered p)
    (v : Fin d.val → Times p) :
    transform m f g u (.inr j) d (x, t) v =
      u j.succ 0 (x, t) ![] * f (.inr j) d (x, t) v * g j.castSucc 0 (x, t) ![] := by
  rw [transform, (hz j.castSucc).product_right _ _ d ht, (hzu j.succ).product_left _ d ht]

end GlobalResolutions.Kernel.Bar.FrameChange
