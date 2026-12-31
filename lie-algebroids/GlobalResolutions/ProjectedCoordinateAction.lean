module

public import GlobalResolutions.ProjectedCompression
public import GlobalResolutions.ProjectedAssociativity

@[expose] public section

/-!
# Projected differentiation in frame coordinates
-/

open scoped Matrix.Norms.Operator

namespace GlobalResolutions.Kernel.Bar.Projected

open FrameChange

variable {p k l : ℕ} {E n : Type*} [Fintype n] [DecidableEq n]
    {obj : n → Fin (l + 1)} {grade : n → ℤ} {path coord : Fin (k + 1) → Fin (l + 1)}
    {x : E} {P C B : Fin (k + 1) → Forms E (Matrix n n ℝ) p}
    {U : Forms E (Matrix n n ℝ) p}
    {D : Forms E (Matrix n n ℝ) p → Forms E (Matrix n n ℝ) p}
    {b : Fin (l + 1)} {m : ℤ}
    (F : ImageFrame obj grade path coord P C B x) (a : Fin (k + 1))

include F

/-- The frame columns reconstruct a fixed input from its coordinates. -/
theorem reconstruct (hf : Fixed x (P a) U) :
    EqOnSlice x (product 0 (C a) (product 0 (B a) U)) U := by
  intro d t ht
  apply ContinuousAlternatingMap.ext
  intro v
  rw [(F.columns.zero a).product_left _ d ht, (F.rows.zero a).product_left _ d ht,
    ← mul_assoc, F.image a t ht, hf d t ht v]

/-- Differentiating in coordinates uses the original operator on the frame columns. -/
theorem covariant_coordinate (h : Operator obj grade (path a) x (P a) D)
    (hu : SmoothSliceAt U x) (hf : Fixed x (P a) U) (hs : FramedSlot obj grade (path a) b m U x) :
    EqOnSlice x (product 0 (B a) (D U))
      (covariant (product 0 (B a) (D (C a))) (product 0 (B a) U)) := by
  let W := product 0 (B a) U
  have hw : SmoothSliceAt W x := (F.rows.smooth a).product hu 0
  have hl := h.leibniz (F.columns.smooth a) (fixed_columns F a) (F.columns.slot a) hw
  rw [zero_add, zpow_zero, one_smul ℝ (product 0 (C a) (differential W))] at hl
  have he := (h.congr hu hf (reconstruct F a hf).symm).trans hl
  have hd := differential_slot ((F.rows.slot a).product hs) hw
  have ha := product_assoc 0 1 (B a) (D (C a)) W
  rw [zero_add] at ha
  intro d t ht
  apply ContinuousAlternatingMap.ext
  intro v
  rw [covariant, Pi.add_apply, Pi.add_apply, add_apply, ← ha,
    (F.rows.zero a).product_left _ d ht, (F.rows.zero a).product_left _ d ht,
    he d t ht, Pi.add_apply, Pi.add_apply, add_apply, (F.columns.zero a).product_left _ d ht,
    mul_add, ← mul_assoc, F.retract a t ht, projector_mul_of_mem_matrixBlock (hd d t ht v).1,
    add_comm]

end GlobalResolutions.Kernel.Bar.Projected
