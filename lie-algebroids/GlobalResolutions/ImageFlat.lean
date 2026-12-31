module

public import GlobalResolutions.ImageCurvature

@[expose] public section

/-!
# Testing flatness on the image

The curvature of the compressed structure determines the entire
restriction of the ambient curvature to the image.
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

include F hs hp ha

/-- Recover the restriction of the ambient curvature from the coordinate curvature. -/
theorem curvature_on_image (m : Fin k → ℤ) (j : Fin (k + 1)) (d : Fin (p + 1))
    {t : Times p} (ht : t ∈ ordered p) (v : Fin d.val → Times p) :
    curvature (f (.inl j)) d (x, t) v * P j 0 (x, t) ![] =
      C j 0 (x, t) ![] * curvature (transform m f C D (.inl j)) d (x, t) v *
        D j 0 (x, t) ![] := by
  have he := curvature_naturality (hs (.inl j)) (F.smooth (m := m) hs (.inl j))
    (F.columns.smooth j) (F.columns.zero j) (F.closed hp ha j) d ht v
  rw [he, mul_assoc, F.image j t ht]

include h in
/-- In a moving graded frame, vanishing of the compressed curvature is equivalent to
vanishing of the original curvature on the image. -/
theorem flat_iff : FlatOnImage P f x ↔ FlatAt (transform m f C D) x := by
  refine ⟨F.flat h hs hp ha, ?_⟩
  intro hf j d t ht v
  rw [F.curvature_on_image hs hp ha m j d ht v, hf j d t ht]
  simp

end GlobalResolutions.Kernel.Bar.FrameChange.ImageFrame
