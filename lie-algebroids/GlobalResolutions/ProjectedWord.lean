module

public import GlobalResolutions.ProjectedExtension
public import GlobalResolutions.ImageConnection

@[expose] public section

/-!
# Words obtained from projected relative operators
-/

open GlobalResolutions.Kernel.Twist
open scoped Matrix.Norms.Operator

noncomputable section

namespace GlobalResolutions.Kernel.Bar.Projected

open FrameChange

variable {p k l : ℕ} {E R n : Type*} [NormedRing R] [NormedAlgebra ℝ R]
    [Fintype n] [DecidableEq n]

/-- Form the free word from the values of each operator on its projected generators. -/
def word (P : Fin (k + 1) → Forms E R p)
    (D : Fin (k + 1) → Forms E R p → Forms E R p)
    (φ : Fin k → Forms E R p) : Input k → Forms E R p :=
  Sum.elim (fun j => ambient (P j) (D j (P j))) φ

/-- Data on the slice before choosing frame columns and rows. The morphism inputs
are smooth graded matrices on the free blocks. They need not be closed. -/
structure WordAt (obj : n → Fin (l + 1)) (grade : n → ℤ)
    (path : Fin (k + 1) → Fin (l + 1)) (m : Fin k → ℤ)
    (P : Fin (k + 1) → Forms E (Matrix n n ℝ) p)
    (D : Fin (k + 1) → Forms E (Matrix n n ℝ) p → Forms E (Matrix n n ℝ) p)
    (φ : Fin k → Forms E (Matrix n n ℝ) p) (x : E) : Prop where
  projection : ∀ j, Projection x (P j)
  graded : ∀ j, FramedSlot obj grade (path j) (path j) 0 (P j) x
  operators : ∀ j, Operator obj grade (path j) x (P j) (D j)
  regular : ∀ i, SmoothSliceAt (φ i) x
  arrows : ∀ i, FramedSlot obj grade (path i.succ) (path i.castSucc) (m i) (φ i) x

namespace WordAt

variable {obj : n → Fin (l + 1)} {grade : n → ℤ} {path : Fin (k + 1) → Fin (l + 1)}
    {m : Fin k → ℤ} {x : E}
    {P : Fin (k + 1) → Forms E (Matrix n n ℝ) p}
    {D : Fin (k + 1) → Forms E (Matrix n n ℝ) p → Forms E (Matrix n n ℝ) p}
    {φ : Fin k → Forms E (Matrix n n ℝ) p}
    (h : WordAt obj grade path m P D φ x)

include h

theorem smooth : ∀ i, SmoothSliceAt (word P D φ i) x
  | .inl j => smooth_ambient (h.projection j)
      ((h.operators j).maps (h.projection j).smooth (h.projection j).fixed).1
  | .inr i => h.regular i

theorem framed : FramedAt obj grade path m (word P D φ) x := by
  rintro (j | i)
  · exact ((h.operators j).ambient_slot (h.projection j) (h.graded j)).support
  · exact (h.arrows i).support

theorem preserves : PreservesImage P (word P D φ) x := by
  intro j d t ht v
  have hp := h.projection j
  have g := (h.operators j).generators hp (h.graded j)
  simpa only [word, Sum.elim_inl, covariant, Pi.add_apply, add_apply, hp.zero.product_right _ _ d ht]
    using g.preserves hp d t ht v

theorem flat : FlatOnImage P (word P D φ) x :=
  fun j => ((h.operators j).generators (h.projection j) (h.graded j)).flat (h.projection j)

end WordAt

end GlobalResolutions.Kernel.Bar.Projected
