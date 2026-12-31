module

public import GlobalResolutions.ProjectedEdge

@[expose] public section

/-!
# Associativity of the relative product on an edge

The one-form can occur in any of the three slots. In the final slot it
crosses both preceding coefficients, so the two signs multiply.
-/

namespace GlobalResolutions.Kernel.Bar.Projected

variable {E R : Type*} [NormedRing R] [NormedAlgebra ℝ R]

/-- Parenthesization preserves the order of the coefficients in both degrees. -/
theorem edge_assoc (m b : ℤ) (U V W : Forms E R 1) :
    product m U (product b V W) = product (m + b) (product m U V) W := by
  funext d y
  cases d using Fin.cases with
  | zero =>
    ext v
    change Fin 0 → Times 1 at v
    simp only [product_zero_apply, mul_assoc]
  | succ i =>
    rw [Subsingleton.elim i 0, Fin.succ_zero_eq_one]
    ext v
    change Fin 1 → Times 1 at v
    have hn : (-1 : ℝ) ≠ 0 := neg_ne_zero.mpr one_ne_zero
    simp only [product_one, product_zero_apply, zpow_add₀ hn, mul_add, add_mul, smul_add,
      mul_smul_comm, smul_mul_assoc, smul_smul, mul_assoc, add_assoc]

end GlobalResolutions.Kernel.Bar.Projected
