module

public import GlobalResolutions.ImageInputs
public import GlobalResolutions.ImageConnection
public import GlobalResolutions.ImageDifferential
public import GlobalResolutions.GaugeCurvature

@[expose] public section

/-!
# Curvature in a frame of the moving summand

Preservation makes the column map a closed comparison. Curvature
naturality then computes the curvature on the fixed coordinate block
without imposing any equation on the complementary block.
-/

open GlobalResolutions.Kernel.Twist
open scoped Matrix.Norms.Operator

namespace GlobalResolutions.Kernel.Bar.FrameChange.ImageFrame

variable {p k l : ℕ} {n E : Type*} [Fintype n] [DecidableEq n]
    {obj : n → Fin (l + 1)} {grade : n → ℤ} {x : E}
    {path coord : Fin (k + 1) → Fin (l + 1)} {m : Fin k → ℤ}
    {f : Input k → Forms E (Matrix n n ℝ) p}
    {P C D : Fin (k + 1) → Forms E (Matrix n n ℝ) p}
    (F : ImageFrame obj grade path coord P C D x)
    (h : FramedAt obj grade path m f x)
    (hs : ∀ i, SmoothSliceAt (f i) x)
    (hp : ∀ j, ZeroFormAt (P j) x)
    (ha : PreservesImage P f x)
    (hflat : FlatOnImage P f x)

include F hp ha

/-- The columns intertwine the ambient and compressed relative superconnections. -/
theorem closed (j : Fin (k + 1)) :
    ∀ d t, t ∈ ordered p →
      homDifferential 0 (f (.inl j)) (C j) (transform m f C D (.inl j)) d (x, t) = 0 :=
  image_columns_closed (F.projection_smooth hp j) (hp j)
    (F.columns.smooth j) (F.columns.zero j) (F.image_columns j) (F.image j) (ha j)
    (transform_object F.columns.zero F.rows.zero m f j)

include h hs

/-- Curvature restricts to the moving image by applying the rows and columns. -/
theorem curvature_eq (j : Fin (k + 1)) (d : Fin (p + 1)) {t : Times p}
    (ht : t ∈ ordered p) (v : Fin d.val → Times p) :
    curvature (transform m f C D (.inl j)) d (x, t) v =
      D j 0 (x, t) ![] * curvature (f (.inl j)) d (x, t) v * C j 0 (x, t) ![] := by
  have hs' := F.smooth (m := m) hs
  have he := curvature_naturality (hs (.inl j)) (hs' (.inl j))
    (F.columns.smooth j) (F.columns.zero j) (F.closed hp ha j) d ht v
  rw [mul_assoc, ← he, ← mul_assoc, F.retract _ _ ht,
    projector_mul_of_mem_matrixBlock (curvature_mem_block (F.framed h) hs' j d ht v)]

include hflat in
/-- Flatness on the image suffices for the compressed word. -/
theorem flat : FlatAt (transform m f C D) x := by
  intro j d t ht
  apply ContinuousAlternatingMap.ext
  intro v
  have hzero : curvature (f (.inl j)) d (x, t) v * C j 0 (x, t) ![] = 0 := by
    calc
      _ = curvature (f (.inl j)) d (x, t) v * (P j 0 (x, t) ![] * C j 0 (x, t) ![]) :=
        by rw [F.image_columns j t ht]
      _ = 0 := by rw [← mul_assoc, hflat j d t ht v, zero_mul]
  rw [F.curvature_eq h hs hp ha j d ht v, mul_assoc, hzero, mul_zero]
  rfl

end GlobalResolutions.Kernel.Bar.FrameChange.ImageFrame
