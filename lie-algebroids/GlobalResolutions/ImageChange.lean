module

public import GlobalResolutions.ImageTransition
public import GlobalResolutions.ImageDifferential

@[expose] public section

/-!
# Gauge formulas for two frames of a moving image

The first formula differentiates the transition only on the closed
simplex. The second compares the two endpoints of each morphism.
Neither calculation uses curvature.
-/

open GlobalResolutions.Kernel.Twist
open scoped Matrix.Norms.Operator

namespace GlobalResolutions.Kernel.Bar.FrameChange.ImageFrame

variable {p k l : ℕ} {n E : Type*} [Fintype n] [DecidableEq n]
    {obj : n → Fin (l + 1)} {grade : n → ℤ} {x : E}
    {path coord : Fin (k + 1) → Fin (l + 1)} {m : Fin k → ℤ}
    {f : Input k → Forms E (Matrix n n ℝ) p}
    {P C D : Fin (k + 1) → Forms E (Matrix n n ℝ) p}
    {coord' : Fin (k + 1) → Fin (l + 1)}
    {C' D' : Fin (k + 1) → Forms E (Matrix n n ℝ) p}
    (F : ImageFrame obj grade path coord P C D x)
    (F' : ImageFrame obj grade path coord' P C' D' x)

include F F'

/-- Both compressed structures come from the same ambient structure. -/
theorem change_object (j : Fin (k + 1)) :
    ∀ d t, t ∈ ordered p → ∀ v,
      transform m f C' D' (.inl j) d (x, t) v =
        transition D' C j 0 (x, t) ![] * transform m f C D (.inl j) d (x, t) v *
          transition D C' j 0 (x, t) ![] +
        transition D' C j 0 (x, t) ![] * differential (transition D C' j) d (x, t) v :=
  image_change_object (F.columns.smooth j) (F.columns.zero j)
    ((F.transition_function F').smooth j) ((F.transition_function F').zero j)
    (F'.columns.zero j) (fun t ht => (F.columns_transition F' j t ht).symm)
    (fun t ht => (F.rows_transition F' j t ht).symm)
    (fun t ht => (F'.transition_apply F j t ht).symm)
    (transform_object F.columns.zero F.rows.zero m f j)
    (transform_object F'.columns.zero F'.rows.zero m f j)

/-- Each arrow transforms by the transition at its source and the inverse at its target. -/
theorem change_arrow (j : Fin k) :
    ∀ d t, t ∈ ordered p → ∀ v,
      transform m f C' D' (.inr j) d (x, t) v =
        transition D' C j.succ 0 (x, t) ![] * transform m f C D (.inr j) d (x, t) v *
          transition D C' j.castSucc 0 (x, t) ![] := by
  intro d t ht v
  rw [transform_arrow F'.columns.zero F'.rows.zero m f j d t ht,
    transform_arrow F.columns.zero F.rows.zero m f j d t ht,
    ← mul_assoc, ← mul_assoc, F.rows_transition F' j.succ t ht,
    mul_assoc _ (C j.castSucc 0 (x, t) ![]), F.columns_transition F' j.castSucc t ht]

end GlobalResolutions.Kernel.Bar.FrameChange.ImageFrame
