module

public import GlobalResolutions.ProjectedEdgeLaws
public import GlobalResolutions.ProjectedProductLinearity
public import GlobalResolutions.ProjectedLeibniz

@[expose] public section

/-!
# Restriction of the ambient Hom differential
-/

namespace GlobalResolutions.Kernel.Bar.Projected

variable {p : ℕ} {E R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
    {x : E} {Q Y : Forms E R p}

/-- For any two ambient structure forms, restrict the Hom differential
to the source columns. Differentiating YQ = Y accounts for the term Y dQ. -/
theorem hom_restriction (hq : SmoothSliceAt Q x)
    (hy : SmoothSliceAt Y x) {m : ℤ} (he : EqOnSlice x (product m Y Q) Y)
    (A B : Forms E R p) :
    EqOnSlice x (product (m + 1) (homDifferential m A Y B) Q)
      (covariant A Y - (-1 : ℝ) ^ m • product m Y (covariant B Q)) := by
  have hd := he.differential.symm.trans (differential_product hy hq m)
  have ht : EqOnSlice x (product (m + 1) (product 1 A Y) Q) (product 1 A Y) := by
    rw [add_comm m 1, ← product_assoc]
    exact EqOnSlice.product (fun _ _ _ => rfl) he 1
  intro d t h
  rw [homDifferential, product_sub_left, product_add_left, product_smul_left, covariant,
    covariant, product_add_right, product_assoc m 1]
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, ht d t h]
  rw [hd d t h]
  simp only [Pi.add_apply, Pi.smul_apply, smul_add]
  abel

end GlobalResolutions.Kernel.Bar.Projected
