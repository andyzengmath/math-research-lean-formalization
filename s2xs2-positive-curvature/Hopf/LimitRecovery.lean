import Hopf.Initial
import Hopf.ProfileLocalInverse

/-!
# Smooth recovery from scalar tests
-/

noncomputable section

open Filter Metric Set
open scoped ContDiff Topology

namespace Hopf.Ambient.Cheeger.Parametric.Comparison

/-- Scalar tests with smooth pullbacks recover a continuous map when their
differentials detect every nonzero target direction. -/
theorem recover_by_tests {F : E → E} {p : E} (hc : ContinuousAt F p)
    (h : ∀ v : E, v ≠ 0 → ∃ g : E → ℝ,
      Tube.SmoothNear g (F p) ∧ ContDiffAt ℝ ∞ (g ∘ F) p ∧
      fderiv ℝ g (F p) v ≠ 0) :
    ContDiffAt ℝ ∞ F p := by
  classical
  let Test := {g : E → ℝ // Tube.SmoothNear g (F p) ∧ ContDiffAt ℝ ∞ (g ∘ F) p}
  let D (g : Test) := fderiv ℝ g.val (F p)
  let U (g : Test) := {v : E | D g v ≠ 0}
  have hU (g : Test) : IsOpen (U g) := isOpen_ne.preimage (D g).continuous
  have cover : sphere (0 : E) 1 ⊆ ⋃ g, U g := by
    intro v hv
    have hv₀ : v ≠ 0 := by
      rintro rfl
      simpa using mem_sphere_zero_iff_norm.mp hv
    obtain ⟨g, hg, hF, hv'⟩ := h v hv₀
    exact mem_iUnion.mpr ⟨⟨g, hg, hF⟩, hv'⟩
  obtain ⟨s, hs⟩ := (isCompact_sphere (0 : E) 1).elim_finite_subcover U hU cover
  let H (x : E) (i : s) := i.val.val x
  have hH : Tube.SmoothNear H (F p) := by
    have near : ∀ᶠ y in 𝓝 (F p), ∀ i : s, ContDiffAt ℝ ∞ i.val.val y :=
      eventually_all.mpr fun i ↦ i.val.property.1
    exact near.mono fun _ hy ↦ contDiffAt_pi.mpr hy
  have hd : HasFDerivAt H (ContinuousLinearMap.pi (fun i : s ↦ D i.val)) (F p) :=
    hasFDerivAt_pi.mpr fun i ↦
      (i.val.property.1.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  have inj : Function.Injective (fderiv ℝ H (F p)) := by
    rw [hd.fderiv]
    intro u v huv
    by_contra hne
    have hn : ‖u - v‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)
    have unit : ‖u - v‖⁻¹ • (u - v) ∈ sphere (0 : E) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
    obtain ⟨g, hg, hgu⟩ := mem_iUnion₂.mp (hs unit)
    have hz : D g (u - v) = 0 := by
      rw [map_sub]
      exact sub_eq_zero.mpr (congrFun huv ⟨g, hg⟩)
    exact hgu (by rw [map_smul, hz, smul_zero])
  obtain ⟨R, hR, left, _⟩ :=
    Reduction.smooth_recovery (a := F p) (f := id) (H := H) hH inj (by simp)
  have pull : ContDiffAt ℝ ∞ (H ∘ F) p := contDiffAt_pi.mpr fun i ↦ i.val.property.2
  have eq : R ∘ (H ∘ F) =ᶠ[𝓝 p] F := hc.eventually left
  exact (hR.self_of_nhds.comp p pull).congr_of_eventuallyEq eq.symm

end Hopf.Ambient.Cheeger.Parametric.Comparison
