module

public import GlobalResolutions.ProjectedAssociativity
public import GlobalResolutions.ProjectedCoordinateRule
public import GlobalResolutions.ProjectedEdgeLaws
public import GlobalResolutions.ProjectedProductLinearity

@[expose] public section

/-!
# The graded Leibniz rule on the closed simplex

Differentiate the coefficients one coordinate at a time. In the second
term the coordinate differential crosses the entire first input.
-/

namespace GlobalResolutions.Kernel.Bar.Projected

variable {p : ℕ} {E R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
    {x : E} {U V : Forms E R p}

private theorem sum_left (m : ℤ) (W : Fin p → Forms E R p) (V : Forms E R p) :
    product m (∑ i, W i) V = ∑ i, product m (W i) V :=
  map_sum (AddMonoidHom.mk' (fun A => product m A V) (fun A B => product_add_left m A B V))
    W Finset.univ

private theorem sum_right (m : ℤ) (U : Forms E R p) (W : Fin p → Forms E R p) :
    product m U (∑ i, W i) = ∑ i, product m U (W i) :=
  map_sum (AddMonoidHom.mk' (product m U) (product_add_right m U)) W Finset.univ

private theorem dx_product (i : Fin p) (x : E) (U V : Forms E R p) (m : ℤ) :
    EqOnSlice x (product 1 (dx i) (product m U V))
      ((-1 : ℝ) ^ m • product m U (product 1 (dx i) V)) := by
  rw [product_assoc, product_assoc, add_comm (1 : ℤ) m, ← product_smul_left]
  exact (dx_commute i x U m).product (fun _ _ _ => rfl) (m + 1)

private theorem coordinate_product (hu : SmoothSliceAt U x) (hv : SmoothSliceAt V x)
    (i : Fin p) (m : ℤ) :
    EqOnSlice x (product 1 (dx i) (partialForm i (product m U V)))
      (product (m + 1) (product 1 (dx i) (partialForm i U)) V +
        (-1 : ℝ) ^ m • product m U (product 1 (dx i) (partialForm i V))) := by
  have h := EqOnSlice.product (U := dx i) (U' := dx i)
    (fun _ _ _ => rfl) (partialForm_product hu hv i m) 1
  rw [product_add_right, product_assoc 1 m _ (partialForm i U) V, add_comm (1 : ℤ) m] at h
  intro d t ht
  simp only [h d t ht, Pi.add_apply, dx_product i x U (partialForm i V) m d t ht]

/-- The crossing sign uses the full integer degree of the first input. -/
theorem differential_product (hu : SmoothSliceAt U x) (hv : SmoothSliceAt V x) (m : ℤ) :
    EqOnSlice x (differential (product m U V))
      (product (m + 1) (differential U) V + (-1 : ℝ) ^ m • product m U (differential V)) := by
  have hl := (differential_coordinates x U).product (V := V) (V' := V)
    (fun _ _ _ => rfl) (m + 1)
  have hr := EqOnSlice.product (U := U) (U' := U) (fun _ _ _ => rfl)
    (differential_coordinates x V) m
  rw [sum_left] at hl
  rw [sum_right] at hr
  intro d t ht
  rw [differential_coordinates x _ d t ht, Pi.add_apply, Pi.add_apply,
    Pi.smul_apply, Pi.smul_apply, hl d t ht, hr d t ht]
  simp only [Finset.sum_apply, coordinate_product hu hv _ m d t ht, Pi.add_apply,
    Pi.smul_apply, Finset.sum_add_distrib, Finset.smul_sum]

end GlobalResolutions.Kernel.Bar.Projected
