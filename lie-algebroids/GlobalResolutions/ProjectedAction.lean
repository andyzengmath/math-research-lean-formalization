module

public import GlobalResolutions.ProjectedImage
public import GlobalResolutions.ProjectedLinearity
public import GlobalResolutions.GaugeCurvature

@[expose] public section

/-!
# From a projected action to an ambient structure form
-/

noncomputable section

namespace GlobalResolutions.Kernel.Bar.Projected

variable {p : ℕ} {E R : Type*} [NormedRing R] [NormedAlgebra ℝ R]

/-- The action when K contains the derivatives of all projected generators. -/
def action (P K U : Forms E R p) : Forms E R p :=
  product 1 K U + product 0 P (differential U)

/-- Subtract the derivative of the projection from the proposed generator matrix. -/
def ambient (P K : Forms E R p) : Forms E R p :=
  K - differential P

/-- Covariant differentiation on all free columns. -/
def covariant (A U : Forms E R p) : Forms E R p :=
  differential U + product 1 A U

variable {x : E} {P U V : Forms E R p}

/-- This identity holds for every K. When action P K P agrees with K on the slice,
the covariant derivative acts by ordinary differentiation on inputs with PU = 0. -/
theorem covariant_split (h : Projection x P) (K : Forms E R p) (hu : SmoothSliceAt U x) :
    EqOnSlice x (covariant (ambient P K) U)
      (action P K U + (differential U - differential (product 0 P U))) := by
  intro d t ht
  simp only [covariant, ambient, action, product_sub_left, Pi.add_apply, Pi.sub_apply,
    differential_product_left h.smooth h.zero hu d ht]
  abel

/-- On the image the correction cancels, including for inhomogeneous inputs. -/
theorem covariant_ambient (h : Projection x P) (K : Forms E R p)
    (hu : SmoothSliceAt U x) (hf : Fixed x P U) :
    EqOnSlice x (covariant (ambient P K) U) (action P K U) := by
  intro d t ht
  rw [covariant_split h K hu d t ht, Pi.add_apply, Pi.add_apply, Pi.sub_apply, Pi.sub_apply,
    (hf.eq h.zero).differential d t ht, sub_self, add_zero]

theorem smooth_ambient (h : Projection x P) {K : Forms E R p}
    (hk : SmoothSliceAt K x) : SmoothSliceAt (ambient P K) x :=
  hk.sub h.smooth.differential

theorem Fixed.add (hu : Fixed x P U) (hv : Fixed x P V) : Fixed x P (U + V) := by
  intro d t ht w
  rw [Pi.add_apply, Pi.add_apply, add_apply, mul_add, hu d t ht w, hv d t ht w]

theorem Fixed.smul (hu : Fixed x P U) (c : ℝ) : Fixed x P (c • U) := by
  intro d t ht w
  rw [Pi.smul_apply, Pi.smul_apply, smul_apply, mul_smul_comm, hu d t ht w]

theorem covariant_add (A : Forms E R p) (hu : SmoothSliceAt U x)
    (hv : SmoothSliceAt V x) :
    EqOnSlice x (covariant A (U + V)) (covariant A U + covariant A V) := by
  intro d t ht
  have hd := FrameChange.differential_of_sum (A := U + V) hu hv (fun _ _ _ => rfl) d ht
  simp only [covariant, product_add_right, Pi.add_apply, ← hd]
  abel

theorem covariant_smul (x : E) (A U : Forms E R p) (c : ℝ) :
    EqOnSlice x (covariant A (c • U)) (c • covariant A U) := by
  intro d t ht
  rw [covariant, product_smul_right, covariant, smul_add, Pi.add_apply, Pi.add_apply,
    Pi.add_apply, Pi.add_apply, differential_smul U c d ht]
  rfl

end GlobalResolutions.Kernel.Bar.Projected
