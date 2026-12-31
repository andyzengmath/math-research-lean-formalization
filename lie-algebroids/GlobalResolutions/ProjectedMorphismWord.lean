module

public import GlobalResolutions.ProjectedHomCoordinates

@[expose] public section

/-!
# Words of right-linear morphisms
-/

open GlobalResolutions.Kernel.Twist
open scoped Matrix.Norms.Operator

noncomputable section

namespace GlobalResolutions.Kernel.Bar.Projected

variable {p k l : ℕ} {E R n : Type*} [NormedRing R] [NormedAlgebra ℝ R]
    [Fintype n] [DecidableEq n]

/-- The matrix of each map on the projection of its source. -/
def representatives (P : Fin (k + 1) → Forms E R p)
    (Φ : Fin k → Forms E R p → Forms E R p) (i : Fin k) : Forms E R p :=
  Φ i (P i.castSucc)

/-- Apply each operator or map to its source frame and take target coordinates. -/
def coordinates (D : Fin (k + 1) → Forms E R p → Forms E R p)
    (Φ : Fin k → Forms E R p → Forms E R p)
    (C B : Fin (k + 1) → Forms E R p) : Input k → Forms E R p :=
  Sum.elim (fun j => product 0 (B j) (D j (C j)))
    (fun i => product 0 (B i.succ) (Φ i (C i.castSucc)))

/-- A string of right-linear morphisms, before choosing any image frames. -/
structure MorphismWordAt (obj : n → Fin (l + 1)) (grade : n → ℤ)
    (path : Fin (k + 1) → Fin (l + 1)) (m : Fin k → ℤ)
    (P : Fin (k + 1) → Forms E (Matrix n n ℝ) p)
    (D : Fin (k + 1) → Forms E (Matrix n n ℝ) p → Forms E (Matrix n n ℝ) p)
    (Φ : Fin k → Forms E (Matrix n n ℝ) p → Forms E (Matrix n n ℝ) p) (x : E) : Prop where
  projection : ∀ j, Projection x (P j)
  graded : ∀ j, FramedSlot obj grade (path j) (path j) 0 (P j) x
  operators : ∀ j, Operator obj grade (path j) x (P j) (D j)
  maps : ∀ i, Morphism obj grade (path i.succ) (path i.castSucc) (m i) x
    (P i.succ) (P i.castSucc) (Φ i)

end GlobalResolutions.Kernel.Bar.Projected
