module

public import GlobalResolutions.ProjectedColumns

@[expose] public section

/-!
# The two image tests from the projected generators
-/

namespace GlobalResolutions.Kernel.Bar.Projected

variable {p : ℕ} {E R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
    {x : E} {P K A : Forms E R p}

/-- For any ambient presentation, the generator equations are equivalent to
preservation of the projected columns and flatness along the image. -/
theorem generators_iff (hp : Projection x P) (ha : SmoothSliceAt A x)
    (he : EqOnSlice x (covariant A P) K) :
    Generators x P K ↔ Fixed x P K ∧
      ∀ d t, t ∈ ordered p → ∀ v, curvature A d (x, t) v * P 0 (x, t) ![] = 0 := by
  constructor
  · intro h
    refine ⟨h.fixed, ?_⟩
    intro d t ht v
    rw [restricted_curvature hp ha he h.fixed d ht, h.square d t ht]
    rfl
  · rintro ⟨hf, hr⟩
    have hk := (hp.smooth.differential.add (ha.product hp.smooth 1)).congr he
    exact ⟨hk, hf, (covariant_of_columns hp he hp.smooth hp.fixed).symm.trans he,
      fun d t ht => ContinuousAlternatingMap.ext fun v =>
        (restricted_curvature hp ha he hf d ht v).symm.trans (hr d t ht v)⟩

namespace Generators

variable (h : Generators x P K) (hp : Projection x P)

include h hp

theorem columns : EqOnSlice x (covariant (ambient P K) P) K :=
  (covariant_ambient hp _ hp.smooth hp.fixed).trans h.retract

/-- The chosen structure form vanishes on the complementary summand. -/
theorem ambient_mul (d : Fin (p + 1)) {t : Times p} (ht : t ∈ ordered p)
    (v : Fin d.val → Times p) :
    ambient P K d (x, t) v * P 0 (x, t) ![] = ambient P K d (x, t) v := by
  exact eq_sub_iff_add_eq'.mpr (covariant_columns hp.zero (h.columns hp) d t ht v)

theorem preserves : Fixed x P (covariant (ambient P K) P) := by
  intro d t ht v
  rw [h.columns hp d t ht, h.fixed d t ht v]

/-- Curvature can act nontrivially on complementary inputs. -/
theorem flat (d : Fin (p + 1)) (t : Times p) (ht : t ∈ ordered p)
    (v : Fin d.val → Times p) :
    curvature (ambient P K) d (x, t) v * P 0 (x, t) ![] = 0 :=
  ((generators_iff hp (smooth_ambient hp h.smooth) (h.columns hp)).mp h).2 d t ht v

end Generators

end GlobalResolutions.Kernel.Bar.Projected
