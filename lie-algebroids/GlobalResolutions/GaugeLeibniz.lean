module

public import GlobalResolutions.GaugeOneForm
public import GlobalResolutions.GaugeSlice
public import Mathlib.Analysis.Calculus.FDeriv.Mul

@[expose] public section

/-!
# Relative Leibniz rules for a change of frame

The products are evaluated before differentiation. Agreement on the
closed simplex suffices because the derivatives are taken within it.
-/

namespace GlobalResolutions.Kernel.Bar

variable {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {p : ℕ}
    {g f : Forms E A p} {x : E}

private theorem differential_apply (hf : SmoothSliceAt f x) (i : Fin p) {t : Times p}
    (ht : t ∈ ordered p) (v : Fin (i.val + 1) → Times p) :
    differential f i.succ (x, t) v =
      ∑ j : Fin (i.val + 1), (-1 : ℝ) ^ j.val •
        fderivWithin ℝ (fun s => f i.castSucc (x, s) (j.removeNth v)) (ordered p) t (v j) := by
  rw [differential_succ]
  simpa only [← Int.cast_smul_eq_zsmul ℝ, Int.cast_pow, Int.cast_neg, Int.cast_one]
    using! (hf.freeze i.castSucc).exteriorDerivative_apply (Set.mem_univ (0 : ℝ)) ht v

private theorem derivative_product {h a b : Times p → A} {t : Times p} (ht : t ∈ ordered p)
    (ha : DifferentiableWithinAt ℝ a (ordered p) t)
    (hb : DifferentiableWithinAt ℝ b (ordered p) t)
    (he : Set.EqOn h (fun s => a s * b s) (ordered p)) (w : Times p) :
    fderivWithin ℝ h (ordered p) t w =
      fderivWithin ℝ a (ordered p) t w * b t + a t * fderivWithin ℝ b (ordered p) t w := by
  rw [fderivWithin_congr' he ht, fderivWithin_fun_mul' (uniqueDiffOn_ordered p t ht) ha hb]
  exact add_comm _ _

/-- A function of total degree zero acts on the left without a crossing sign. -/
theorem differential_product_left (hg : SmoothSliceAt g x) (hz : ZeroFormAt g x)
    (hf : SmoothSliceAt f x) (d : Fin (p + 1)) {t : Times p} (ht : t ∈ ordered p) :
    differential (product 0 g f) d (x, t) =
      (product 1 (differential g) f + product 0 g (differential f)) d (x, t) := by
  apply ContinuousAlternatingMap.ext
  intro v
  rw [Pi.add_apply, Pi.add_apply, add_apply]
  cases d using Fin.cases with
  | zero =>
    erw [product_zero_apply, product_zero_apply]
    change (0 : A) = 0 * _ + _ * 0
    simp
  | succ i =>
    rw [differential_apply (hg.product hf 0) i ht v, hz.product_differential_left f i ht v,
      hz.product_left (differential f) i.succ ht v, differential_apply hf i ht v,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_smul_comm, ← smul_add]
    congr 1
    exact derivative_product ht
      ((hg.differentiableWithinAt 0 ht).continuousAlternatingMap_apply_const ![])
      ((hf.differentiableWithinAt i.castSucc ht).continuousAlternatingMap_apply_const
        (j.removeNth v))
      (fun s hs => hz.product_left f i.castSucc hs (j.removeNth v)) (v j)

/-- For a left input of total degree one the second Leibniz term is negative. -/
theorem differential_product_right (hg : SmoothSliceAt g x) (hz : ZeroFormAt g x)
    (hf : SmoothSliceAt f x) (d : Fin (p + 1)) {t : Times p} (ht : t ∈ ordered p) :
    differential (product 1 f g) d (x, t) =
      (product 2 (differential f) g - product 1 f (differential g)) d (x, t) := by
  apply ContinuousAlternatingMap.ext
  intro v
  rw [Pi.sub_apply, Pi.sub_apply, sub_apply]
  cases d using Fin.cases with
  | zero =>
    erw [product_zero_apply, product_zero_apply]
    change (0 : A) = 0 * _ - _ * 0
    simp
  | succ i =>
    rw [differential_apply (hf.product hg 1) i ht v, hz.product_differential_right f i ht v,
      hz.product_right 2 (differential f) i.succ ht v, differential_apply hf i ht v,
      sub_neg_eq_add, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_mul_assoc, ← smul_add]
    congr 1
    exact derivative_product ht
      ((hf.differentiableWithinAt i.castSucc ht).continuousAlternatingMap_apply_const
        (j.removeNth v))
      ((hg.differentiableWithinAt 0 ht).continuousAlternatingMap_apply_const ![])
      (fun s hs => hz.product_right 1 f i.castSucc hs (j.removeNth v)) (v j)

end GlobalResolutions.Kernel.Bar
