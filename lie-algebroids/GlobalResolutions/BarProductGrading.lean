module

public import GlobalResolutions.BarProduct
public import GlobalResolutions.TwistGrading

@[expose] public section

/-!
# Matrix shifts for ordered mergers

A relative a-form of total degree m has internal degree m - a.
In every summand of the ordered wedge, the two factors meet at one
intermediate matrix index. Their object shifts and internal degrees add.
-/

open GlobalResolutions.Kernel.Twist.Grading
open scoped Matrix.Norms.Operator

namespace GlobalResolutions.Kernel.Bar

variable {E n : Type*} [Fintype n] {p k : ℕ}

/-- Prescribed shifts of every homogeneous component on the closed simplex
at a fixed parameter, including the zero-form. -/
def HasShift (obj : n → Fin (k + 1)) (grade : n → ℤ) (s m : ℤ)
    (f : Forms E (Matrix n n ℝ) p) (x : E) : Prop :=
  ∀ (a : Fin (p + 1)) (z : Times p), z ∈ ordered p → ∀ v : Fin a.val → Times p,
    f a (x, z) v ∈ shift obj grade s (m - a.val)

variable [DecidableEq n] {obj : n → Fin (k + 1)} {grade : n → ℤ}
    {s m s' m' : ℤ} {f g : Forms E (Matrix n n ℝ) p} {x : E}

theorem HasShift.productPiece (hf : HasShift obj grade s m f x)
    (hg : HasShift obj grade s' m' g x) (a : Fin (p + 1) × Fin (p + 1)) :
    HasShift obj grade (s + s') (m + m') (productPiece m f g a) x := by
  intro c z hz v
  by_cases h : a.1.val + a.2.val = c.val
  · have he : m + m' - c.val = (m - a.1.val) + (m' - a.2.val) := by omega
    rw [productPiece_apply m f g a c h, wedge_apply, he]
    refine Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.sum_mem _ ?_))
    intro σ _
    exact Submodule.smul_of_tower_mem _ (Equiv.Perm.sign σ)
      (mul_mem_shift (hf a.1 z hz _) (hg a.2 z hz _))
  · rw [productPiece_off m f g a c h]
    exact Submodule.zero_mem _

theorem HasShift.product (hf : HasShift obj grade s m f x)
    (hg : HasShift obj grade s' m' g x) :
    HasShift obj grade (s + s') (m + m') (product m f g) x := by
  intro c z hz v
  rw [product_eq_sum, Finset.sum_apply, Finset.sum_apply, sum_apply]
  exact Submodule.sum_mem _ fun a _ => hf.productPiece hg a c z hz v

end GlobalResolutions.Kernel.Bar
