module

public import GlobalResolutions.ProjectedGenerators
public import GlobalResolutions.ProjectedCurvature

@[expose] public section

/-!
# Restriction of any ambient superconnection
-/

namespace GlobalResolutions.Kernel.Bar.Projected

variable {p : ℕ} {E R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
    {x : E} {P K A U : Forms E R p}

theorem covariant_columns (hz : ZeroFormAt P x) (he : EqOnSlice x (covariant A P) K)
    (d : Fin (p + 1)) (t : Times p) (ht : t ∈ ordered p) (v : Fin d.val → Times p) :
    differential P d (x, t) v + A d (x, t) v * P 0 (x, t) ![] = K d (x, t) v := by
  rw [← he d t ht, covariant, Pi.add_apply, Pi.add_apply, add_apply, hz.product_right _ _ d ht]

/-- In each shuffle, a fixed right factor only sees the restriction of the left
matrix to the image. This also applies to morphisms of arbitrary degree. -/
theorem product_restrict {B : Forms E R p} (hf : Fixed x P U)
    (he : ∀ d t, t ∈ ordered p → ∀ v, A d (x, t) v * P 0 (x, t) ![] = B d (x, t) v)
    (m : ℤ) : EqOnSlice x (product m A U) (product m B U) := by
  intro d t ht
  apply ContinuousAlternatingMap.ext
  intro v
  simp only [product_eval, wedge_shuffle, ← he _ t ht, mul_assoc, hf _ t ht]

/-- Recover the restriction of any ambient connection from its values on P. -/
theorem covariant_of_columns (hp : Projection x P) (he : EqOnSlice x (covariant A P) K)
    (hu : SmoothSliceAt U x) (hf : Fixed x P U) :
    EqOnSlice x (covariant A U) (action P K U) := by
  have hm : EqOnSlice x (product 1 A U) (product 1 (ambient P K) U) := by
    apply product_restrict hf
    intro d t ht v
    rw [ambient, Pi.sub_apply, Pi.sub_apply, sub_apply, ← covariant_columns hp.zero he d t ht]
    abel
  intro d t ht
  rw [← covariant_ambient hp K hu hf d t ht, covariant, covariant, Pi.add_apply, Pi.add_apply,
    hm d t ht]
  rfl

/-- Curvature times P is exactly the second application to its columns. -/
theorem restricted_curvature (hp : Projection x P) (ha : SmoothSliceAt A x)
    (he : EqOnSlice x (covariant A P) K) (hf : Fixed x P K)
    (d : Fin (p + 1)) {t : Times p} (ht : t ∈ ordered p) (v : Fin d.val → Times p) :
    curvature A d (x, t) v * P 0 (x, t) ![] = action P K K d (x, t) v := by
  have hk := (hp.smooth.differential.add (ha.product hp.smooth 1)).congr he
  rw [curvature_columns hp.smooth hp.zero ha (covariant_columns hp.zero he) d ht,
    ← covariant_of_columns hp he hk hf d t ht, covariant, Pi.add_apply, Pi.add_apply, add_apply]

end GlobalResolutions.Kernel.Bar.Projected
