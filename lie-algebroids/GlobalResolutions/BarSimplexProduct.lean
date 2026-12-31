module

public import GlobalResolutions.BarSimplexForms
public import GlobalResolutions.BarProduct

@[expose] public section

/-!
# Graded products after a change of simplex dimension

The new degree range may be larger than the ambient one. Every extra
splitting with total degree above the ambient dimension vanishes as
an alternating form before evaluation on the new simplex.
-/

noncomputable section

namespace GlobalResolutions.Kernel.Bar

variable {p q : ℕ} {E A : Type*}

namespace SimplexMap

variable [NormedAddCommGroup A] [NormedSpace ℝ A] (σ : SimplexMap p q)

theorem pull_add (f g : Forms E A p) : σ.pull (f + g) = σ.pull f + σ.pull g := by
  funext b y
  ext v
  simp only [Pi.add_apply, pull, pullForm, formComponent]
  split <;> simp

theorem pull_sub (f g : Forms E A p) : σ.pull (f - g) = σ.pull f - σ.pull g := by
  funext b y
  ext v
  simp only [Pi.sub_apply, pull, pullForm, formComponent]
  split <;> simp

theorem pull_smul (c : ℝ) (f : Forms E A p) : σ.pull (c • f) = c • σ.pull f := by
  funext b y
  ext v
  simp only [Pi.smul_apply, pull, pullForm, formComponent]
  split <;> simp

end SimplexMap

variable [NormedRing A] [NormedAlgebra ℝ A]

/-- When b fits both dimensions, the splittings have the same two degrees. -/
private def splittingEquiv (b : Fin (q + 1)) (hb : b.val < p + 1) :
    {s : Fin (q + 1) × Fin (q + 1) // s.1.val + s.2.val = b.val} ≃
      {s : Fin (p + 1) × Fin (p + 1) // s.1.val + s.2.val = b.val} where
  toFun s := ⟨(⟨s.val.1.val, by have h := s.property; omega⟩,
    ⟨s.val.2.val, by have h := s.property; omega⟩), s.property⟩
  invFun s := ⟨(⟨s.val.1.val, by have h := s.property; omega⟩,
    ⟨s.val.2.val, by have h := s.property; omega⟩), s.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The ambient product evaluated with the splitting indices of any simplex. -/
theorem formComponent_product_eval (m : ℤ) (f g : Forms E A p)
    (b : Fin (q + 1)) (y : E × Times p) (v : Fin b.val → Times p) :
    formComponent (product m f g) b.val y v =
      ∑ s : {s : Fin (q + 1) × Fin (q + 1) // s.1.val + s.2.val = b.val},
        (-1 : ℝ) ^ ((m - s.val.1.val) * s.val.2.val) •
          wedge (formComponent f s.val.1.val) (formComponent g s.val.2.val) y
            (fun i => v (Fin.cast s.property i)) := by
  by_cases hb : b.val < p + 1
  · rw [formComponent, dite_eq_left hb, product_eval]
    symm
    refine Fintype.sum_equiv (splittingEquiv b hb) _ _ fun s => ?_
    have h := s.property
    rw [formComponent, formComponent, dite_eq_left (by omega : s.val.1.val < p + 1),
      dite_eq_left (by omega : s.val.2.val < p + 1)]
    rfl
  · rw [formComponent, dite_eq_right hb]
    symm
    refine Finset.sum_eq_zero fun s _ => ?_
    have h := s.property
    rw [form_above (wedge _ _) (by omega)]
    exact smul_zero _

/-- Pullback preserves both factor order and the internal crossing sign. -/
theorem SimplexMap.pull_product (σ : SimplexMap p q) (m : ℤ) (f g : Forms E A p) :
    σ.pull (product m f g) = product m (σ.pull f) (σ.pull g) := by
  funext b ⟨x,t⟩
  apply ContinuousAlternatingMap.ext
  intro v
  rw [SimplexMap.pull_apply, formComponent_product_eval, product_eval]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [wedge_apply, wedge_apply]
  rfl

end GlobalResolutions.Kernel.Bar
