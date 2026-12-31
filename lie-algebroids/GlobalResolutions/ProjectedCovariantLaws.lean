module

public import GlobalResolutions.ProjectedLeibniz
public import GlobalResolutions.ProjectedAction

@[expose] public section

/-!
# The covariant derivative on arbitrary relative forms
-/

namespace GlobalResolutions.Kernel.Bar.Projected

variable {p : ℕ} {E R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
    {x : E} {A U V : Forms E R p}

theorem covariant_leibniz (A : Forms E R p) (hu : SmoothSliceAt U x)
    (hv : SmoothSliceAt V x) (m : ℤ) :
    EqOnSlice x (covariant A (product m U V))
      (product (m + 1) (covariant A U) V + (-1 : ℝ) ^ m • product m U (differential V)) := by
  intro d t ht
  rw [covariant, covariant, product_assoc, add_comm (1 : ℤ) m, product_add_left]
  simp only [Pi.add_apply, differential_product hu hv m d t ht]
  exact add_right_comm _ _ _

/-- The second derivative of every smooth input is curvature multiplication. -/
theorem covariant_square (ha : SmoothSliceAt A x) (hu : SmoothSliceAt U x) :
    EqOnSlice x (covariant A (covariant A U)) (product 2 (curvature A) U) := by
  intro d t ht
  have hd := FrameChange.differential_of_sum (A := covariant A U)
    hu.differential (ha.product hu 1) (fun _ _ _ => rfl) d ht
  have he := differential_product ha hu 1 d t ht
  rw [zpow_one, neg_one_smul ℝ (product 1 A (differential U))] at he
  rw [covariant, Pi.add_apply, Pi.add_apply, ← hd, FrameChange.differential_twice hu d ht,
    he, covariant, product_add_right, product_assoc, curvature, product_add_left]
  simp only [Pi.add_apply, Pi.neg_apply, show (1 : ℤ) + 1 = 2 from rfl]
  abel

end GlobalResolutions.Kernel.Bar.Projected
