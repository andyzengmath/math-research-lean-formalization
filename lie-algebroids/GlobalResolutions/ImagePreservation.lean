module

public import GlobalResolutions.ImageCurvature

@[expose] public section

/-!
# Image preservation and closed columns

The factorization of the projection on the closed simplex suffices
to recover preservation from the equation for the columns.
-/

open GlobalResolutions.Kernel.Twist
open scoped Matrix.Norms.Operator

namespace GlobalResolutions.Kernel.Bar.FrameChange.ImageFrame

variable {p k l : ℕ} {n E : Type*} [Fintype n] [DecidableEq n]
    {obj : n → Fin (l + 1)} {grade : n → ℤ} {x : E}
    {path coord : Fin (k + 1) → Fin (l + 1)}
    {f : Input k → Forms E (Matrix n n ℝ) p}
    {P C D : Fin (k + 1) → Forms E (Matrix n n ℝ) p}
    (F : ImageFrame obj grade path coord P C D x)

include F

/-- Any structure forms making the columns closed imply preservation of the image. -/
theorem preserves_of_closed (hp : ∀ j, ZeroFormAt (P j) x)
    (B : Fin (k + 1) → Forms E (Matrix n n ℝ) p)
    (hc : ∀ j d t, t ∈ ordered p →
      homDifferential 0 (f (.inl j)) (C j) (B j) d (x, t) = 0) :
    PreservesImage P f x := by
  intro j d t ht v
  have hc' : homDifferential 0 (f (.inl j)) (C j) (B j) d (x, t) v = 0 := by
    rw [hc j d t ht]
    rfl
  simp only [homDifferential, zpow_zero, Pi.smul_apply, one_smul, Pi.sub_apply, Pi.add_apply,
    sub_apply, add_apply, (F.columns.zero j).product_right _ _ d ht,
    (F.columns.zero j).product_left _ d ht, sub_eq_zero] at hc'
  have hd := differential_factor (F.columns.smooth j) (F.columns.zero j)
    (F.rows.smooth j) (F.rows.zero j) (hp j) (fun s hs => (F.image j s hs).symm) d t ht v
  have hfactor :
      differential (P j) d (x, t) v + f (.inl j) d (x, t) v * P j 0 (x, t) ![] =
        C j 0 (x, t) ![] * (B j d (x, t) v * D j 0 (x, t) ![] + differential (D j) d (x, t) v) := by
    rw [hd, ← F.image j t ht, add_right_comm, ← mul_assoc, ← add_mul, hc', mul_assoc, mul_add]
  rw [hfactor, ← mul_assoc, F.image_columns j t ht]

/-- The compressed structure forms give a closed comparison exactly on preserved images. -/
theorem preserves_iff (hp : ∀ j, ZeroFormAt (P j) x) (m : Fin k → ℤ) :
    PreservesImage P f x ↔ ∀ j d t, t ∈ ordered p →
      homDifferential 0 (f (.inl j)) (C j) (transform m f C D (.inl j)) d (x, t) = 0 :=
  ⟨fun ha => F.closed hp ha, F.preserves_of_closed hp (fun j => transform m f C D (.inl j))⟩

end GlobalResolutions.Kernel.Bar.FrameChange.ImageFrame
