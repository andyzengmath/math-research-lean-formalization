module

public import GlobalResolutions.GaugeCurvature

@[expose] public section

/-!
# Curvature on the columns of a zero-form

Two covariant derivatives give curvature acting from the left.
Agreement on the closed simplex suffices.
-/

namespace GlobalResolutions.Kernel.Bar.Projected

variable {p : ℕ} {E R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
    {x : E} {P A K : Forms E R p}

/-- Expand the second factor in each shuffle, keeping the column value on the right. -/
private theorem product_columns {t : Times p}
    (he : ∀ (i : Fin (p + 1)) (w : Fin i.val → Times p),
      differential P i (x, t) w + A i (x, t) w * P 0 (x, t) ![] = K i (x, t) w)
    (d : Fin (p + 1)) (v : Fin d.val → Times p) :
    product 1 A K d (x, t) v =
      product 1 A (differential P) d (x, t) v + product 1 A A d (x, t) v * P 0 (x, t) ![] := by
  simp only [product_eval, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [smul_mul_assoc, ← smul_add]
  apply congrArg
  simp only [wedge_shuffle, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [smul_mul_assoc, ← smul_add]
  apply congrArg
  rw [← he, mul_add, mul_assoc]

/-- If K is the covariant derivative of P, its next derivative is curvature times P. -/
theorem curvature_columns (hP : SmoothSliceAt P x) (hz : ZeroFormAt P x)
    (hA : SmoothSliceAt A x)
    (he : ∀ d t, t ∈ ordered p → ∀ v,
      differential P d (x, t) v + A d (x, t) v * P 0 (x, t) ![] = K d (x, t) v)
    (d : Fin (p + 1)) {t : Times p} (ht : t ∈ ordered p) (v : Fin d.val → Times p) :
    curvature A d (x, t) v * P 0 (x, t) ![] =
      differential K d (x, t) v + product 1 A K d (x, t) v := by
  have sum_eq (i : Fin (p + 1)) (s : Times p) (hs : s ∈ ordered p) :
      differential P i (x, s) + product 1 A P i (x, s) = K i (x, s) := by
    apply ContinuousAlternatingMap.ext
    intro w
    rw [add_apply, hz.product_right _ _ i hs, he i s hs]
  have hd := FrameChange.differential_of_sum hP.differential (hA.product hP 1) sum_eq d ht
  rw [FrameChange.differential_twice hP d ht, zero_add,
    differential_product_right hP hz hA d ht] at hd
  have h := DFunLike.congr_fun hd v
  simp only [Pi.sub_apply, sub_apply, hz.product_right _ _ d ht] at h
  rw [curvature, Pi.add_apply, Pi.add_apply, add_apply, add_mul,
    product_columns (fun i => he i t ht) d v, sub_eq_iff_eq_add.mp h, add_assoc]

end GlobalResolutions.Kernel.Bar.Projected
