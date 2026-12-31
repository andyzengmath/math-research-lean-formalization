module

public import GlobalResolutions.ProjectedLinearity

@[expose] public section

/-!
# Scalar and subtraction rules for representative matrices
-/

namespace GlobalResolutions.Kernel.Bar

variable {p : ℕ} {E R : Type*} [NormedRing R] [NormedAlgebra ℝ R]

theorem product_smul_left (m : ℤ) (U V : Forms E R p) (c : ℝ) :
    product m (c • U) V = c • product m U V := by
  funext d y
  apply ContinuousAlternatingMap.ext
  intro v
  simp only [product_eval, wedge_shuffle, Pi.smul_apply, smul_apply, smul_mul_assoc,
    Finset.smul_sum]
  exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun σ _ => by
    rw [smul_comm c, smul_comm c]

theorem product_sub_right (m : ℤ) (U V W : Forms E R p) :
    product m U (V - W) = product m U V - product m U W := by
  funext d y
  apply ContinuousAlternatingMap.ext
  intro v
  simp only [product_eval, wedge_shuffle, Pi.sub_apply, sub_apply, mul_sub, smul_sub,
    Finset.sum_sub_distrib]

end GlobalResolutions.Kernel.Bar
