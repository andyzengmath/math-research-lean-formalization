module

public import GlobalResolutions.BarAlgebraInputForms

@[expose] public section

/-!
# Relative connections on a projected summand

For each object, test preservation on the columns of the moving
projection. Flatness is required only after restriction to the image.
-/

open GlobalResolutions.Kernel.Twist

namespace GlobalResolutions.Kernel.Bar.FrameChange

variable {p k : ℕ} {E R : Type*} [NormedRing R] [NormedAlgebra ℝ R]

/-- The relative connection sends the columns of the moving projection into its image.
Only its values over the simplex at the given parameter enter this test. -/
def PreservesImage (P : Fin (k + 1) → Forms E R p) (f : Input k → Forms E R p)
    (x : E) : Prop :=
  ∀ (j : Fin (k + 1)) (d : Fin (p + 1)) (t : Times p), t ∈ ordered p →
    ∀ v : Fin d.val → Times p,
      P j 0 (x, t) ![] *
          (differential (P j) d (x, t) v + f (.inl j) d (x, t) v * P j 0 (x, t) ![]) =
        differential (P j) d (x, t) v + f (.inl j) d (x, t) v * P j 0 (x, t) ![]

/-- The curvature of each structure form annihilates its own image summand. -/
def FlatOnImage (P : Fin (k + 1) → Forms E R p) (f : Input k → Forms E R p)
    (x : E) : Prop :=
  ∀ (j : Fin (k + 1)) (d : Fin (p + 1)) (t : Times p), t ∈ ordered p →
    ∀ v : Fin d.val → Times p, curvature (f (.inl j)) d (x, t) v * P j 0 (x, t) ![] = 0

theorem flatOnImage_of_flat
    {f : Input k → Forms E R p} {x : E} (h : FlatAt f x)
    (P : Fin (k + 1) → Forms E R p) : FlatOnImage P f x := by
  intro j d t ht v
  rw [h j d t ht]
  simp

end GlobalResolutions.Kernel.Bar.FrameChange
