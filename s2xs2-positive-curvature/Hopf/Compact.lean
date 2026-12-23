import Hopf.Background
import Hopf.Analysis

/-!
# Uniform positivity of real ambient quadratic forms on the sphere product

Use compactness in the base point and the normalized vector simultaneously.
The product norm serves only to normalize nonzero vectors.
-/

namespace Hopf.Ambient

open Set Metric
open scoped Topology

private theorem compact_sphere3 : IsCompact {x : V3 ℝ | dot x x = 1} := by
  apply (isCompact_closedBall (0 : V3 ℝ) 1).of_isClosed_subset
  · exact isClosed_eq (f := fun x : V3 ℝ ↦ dot x x) (by unfold dot; fun_prop) continuous_const
  · intro x hx
    change x.1 * x.1 + x.2.1 * x.2.1 + x.2.2 * x.2.2 = 1 at hx
    rw [mem_closedBall_zero_iff]
    simp only [Prod.norm_def, max_le_iff, Real.norm_eq_abs, abs_le_one_iff_mul_self_le_one]
    have h₁ := mul_self_nonneg x.1
    have h₂ := mul_self_nonneg x.2.1
    have h₃ := mul_self_nonneg x.2.2
    exact ⟨by linarith, by linarith, by linarith⟩

/-- The product of the two Euclidean unit spheres in the real ambient coordinates is compact. -/
theorem compact_product : IsCompact {p : V6 ℝ | unitSphereProduct p} :=
  compact_sphere3.prod compact_sphere3

/-- Joint continuity along the zero-parameter fiber and quadratic homogeneity give
a common open rectangle of positive definite forms. -/
theorem uniform_positive
    (g : ℝ → ℝ → V6 ℝ → V6 ℝ → V6 ℝ → ℝ)
    (h0 : ∀ p, unitSphereProduct p → ∀ u, u ≠ zero6 → 0 < g 0 0 p u u)
    (hom : ∀ t r p, unitSphereProduct p → ∀ (c : ℝ) u,
        g t r p (scale6 c u) (scale6 c u) = c ^ 2 * g t r p u u)
    (cont : ∀ p, unitSphereProduct p → ∀ u,
        ContinuousAt (fun z : (ℝ × ℝ) × V6 ℝ × V6 ℝ ↦
          g z.1.1 z.1.2 z.2.1 z.2.2 z.2.2) ((0, 0), p, u)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t r : ℝ, |t| < δ → |r| < δ →
      ∀ p, unitSphereProduct p → ∀ u, u ≠ zero6 → 0 < g t r p u u := by
  let K := {p : V6 ℝ | unitSphereProduct p} ×ˢ sphere (0 : V6 ℝ) 1
  have hK : IsCompact K := compact_product.prod (isCompact_sphere _ _)
  have hevent : ∀ᶠ a : ℝ × ℝ in 𝓝 (0, 0), ∀ v ∈ K, 0 < g a.1 a.2 v.1 v.2 v.2 := by
    apply hK.eventually_forall_of_forall_eventually
    rintro ⟨p, u⟩ ⟨hp, hu⟩
    have hn : u ≠ (0 : V6 ℝ) := ne_of_mem_sphere hu one_ne_zero
    exact continuousAt_const.eventually_lt (cont p hp u) (h0 p hp u hn)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hevent
  refine ⟨δ, hδ, ?_⟩
  intro t r ht hr p hp u hu
  have hdist : dist (t, r) (0, 0) < δ := by
    simpa only [Prod.dist_eq, Real.dist_eq, sub_zero, max_lt_iff] using And.intro ht hr
  have hnorm : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
  have hunit : scale6 ‖u‖⁻¹ u ∈ sphere (0 : V6 ℝ) 1 := by
    change ‖u‖⁻¹ • u ∈ sphere (0 : V6 ℝ) 1
    simp [norm_smul, hnorm]
  have hpos := hball hdist (p, scale6 ‖u‖⁻¹ u) ⟨hp, hunit⟩
  change 0 < g t r p (scale6 ‖u‖⁻¹ u) (scale6 ‖u‖⁻¹ u) at hpos
  rw [hom t r p hp] at hpos
  exact pos_of_mul_pos_right hpos (sq_nonneg _)

end Hopf.Ambient
