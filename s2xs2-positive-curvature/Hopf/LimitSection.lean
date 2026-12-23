import Hopf.CheegerLocalSection
import Hopf.CheegerConnectionChange
import Hopf.CheegerCurvatureChange

/-!
# Sectional curvature under a local homothety

The pullback of the target tensor is a constant multiple of the source tensor near the point.
-/

noncomputable section

open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Cheeger.Parametric.Comparison

open Normal (Space)

private theorem scaled_invertible {A : Normal.Metric} {c : ℝ}
    (hc : c ≠ 0) (hi : A.IsInvertible) : (c • A).IsInvertible := by
  obtain ⟨e, rfl⟩ := hi
  exact ⟨Units.mk0 c hc • e, rfl⟩

private theorem scaled_gamma {M : Normal.Tensor} {p : Space} {c : ℝ}
    (hc : c ≠ 0) (hi : (M p).IsInvertible) (i j : Space) :
    Normal.gamma4 (c • M) p i j = Normal.gamma4 M p i j := by
  apply (scaled_invertible hc hi).inverse_apply_eq.mpr
  rw [fderiv_const_smul_field, Pi.smul_apply, map_smul, smul_apply,
    Normal.gamma4_lower hi]

/-- A local homothety with pullback tensor `c • M` divides sectional curvature by `c`. -/
theorem scaled_section {M N : Normal.Tensor} {f : Space → Space} {p : Space} {c : ℝ}
    (hc : 0 < c) (hm : ContDiff ℝ ∞ M) (hn : ContDiff ℝ ∞ N)
    (hf : ∀ᶠ z in 𝓝 p, ContDiffAt ℝ ∞ f z)
    (hs : ∀ z i j, N z i j = N z j i)
    (hi : ∀ z, (M z).IsInvertible) (hj : ∀ z, (N z).IsInvertible)
    (hu : (fderiv ℝ f p).IsInvertible)
    (he : ∀ᶠ z in 𝓝 p, ∀ i j, N (f z) (fderiv ℝ f z i) (fderiv ℝ f z j) = c * M z i j)
    (a b : Space) :
    localSection M p a b =
      c * localSection N (f p) (fderiv ℝ f p a) (fderiv ℝ f p b) := by
  have hd := hf.self_of_nhds.fderiv_right (m := ∞) (by simp)
  have hu' := hd.continuousAt.eventually hu.eventually_nhds
  have hr : fderiv ℝ f p (Normal.riemann M p a b b) =
      Normal.riemann N (f p) (fderiv ℝ f p a) (fderiv ℝ f p b) (fderiv ℝ f p b) := by
    apply riemann_change hm.contDiffAt hn.contDiffAt hf.self_of_nhds (hi p) (hj _)
    filter_upwards [hf, hu', he.eventually_nhds] with z hz hdz hez i j
    rw [← scaled_gamma hc.ne' (hi z)]
    apply connection_change (M := c • M) (hm.const_smul c).contDiffAt hn.contDiffAt hz
      (Eventually.of_forall hs) (scaled_invertible hc.ne' (hi z)) (hj _) hdz.surjective
    exact hez.mono fun x hx u v ↦ (hx u v).symm
  unfold localSection Normal.gram
  rw [← hr]
  simp only [he.self_of_nhds]
  rw [show c * M p a a * (c * M p b b) - (c * M p a b) ^ 2 =
      c ^ 2 * (M p a a * M p b b - M p a b ^ 2) by ring]
  by_cases h : M p a a * M p b b - M p a b ^ 2 = 0
  · simp [h]
  · field_simp [hc.ne', h]

end Hopf.Ambient.Cheeger.Parametric.Comparison
