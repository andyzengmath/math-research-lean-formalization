module

public import GlobalResolutions.BarConstantForm

@[expose] public section

/-!
# Multiplication by a zero-form on the closed simplex

At each point the zero-form has the same components as its constant
value there. The two products keep the corresponding order of factors.
-/

namespace GlobalResolutions.Kernel.Bar.ZeroFormAt

variable {p : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {g : Forms E A p} {x : E} (h : ZeroFormAt g x) {t : Times p}

include h

private theorem at_point (ht : t ∈ ordered p) (d : Fin (p + 1)) :
    g d (x, t) = constantForm E p (g 0 (x, t) ![]) d (x, t) := by
  by_cases hd : d = 0
  · subst d
    ext v
    exact congrArg (g 0 (x, t)) (Subsingleton.elim (α := Fin 0 → Times p) v ![])
  · rw [h d hd t ht, constantForm_of_ne _ hd]
    rfl

/-- A function on the right contributes ordinary degree zero to the crossing. -/
theorem product_right (m : ℤ) (a : Forms E A p) (d : Fin (p + 1))
    (ht : t ∈ ordered p) (v : Fin d.val → Times p) :
    product m a g d (x, t) v = a d (x, t) v * g 0 (x, t) ![] := by
  rw [← product_constantForm (g 0 (x, t) ![]) a d (x, t) v m, product_eval, product_eval]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [wedge, wedge, h.at_point ht s.val.2]

/-- A function of total degree zero on the left has internal degree zero. -/
theorem product_left (a : Forms E A p) (d : Fin (p + 1))
    (ht : t ∈ ordered p) (v : Fin d.val → Times p) :
    product 0 g a d (x, t) v = g 0 (x, t) ![] * a d (x, t) v := by
  rw [← constantForm_product (g 0 (x, t) ![]) a d (x, t) v, product_eval, product_eval]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [wedge, wedge, h.at_point ht s.val.1]

end GlobalResolutions.Kernel.Bar.ZeroFormAt
