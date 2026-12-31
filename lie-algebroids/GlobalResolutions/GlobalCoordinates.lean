module

public import GlobalResolutions.GlobalFiber
public import GlobalResolutions.FiberChartColumns
public import GlobalResolutions.FiberProjection

@[expose] public section

/-!
# Smooth projected forms in parameter charts

Any splitting detects smoothness. Smooth ambient fields correspond to
tensors precisely when the evaluated projection fixes their values.
-/

open Set
open GlobalResolutions.Kernel.Balanced
open GlobalResolutions.Kernel.Bar
open GlobalResolutions.Kernel.Bar.MCFunctions
open scoped TensorProduct ContDiff Manifold

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable {D K M : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [TopologicalSpace K] [TopologicalSpace M] [ChartedSpace K M] {J : ModelWithCorners ℝ D K}
    {F H N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] [TopologicalSpace N] [ChartedSpace H N]
    {I : ModelWithCorners ℝ F H} {p : ℕ} {σ : M → ↥(ordered p) → N}
    (h : ChartJoint J I σ)
    {G : Type*} [AddCommGroup G] [Module C^∞⟮I, N; ℝ⟯ G]
    {n k : ℕ} {i : G →ₗ[C^∞⟮I, N; ℝ⟯] Fin n → C^∞⟮I, N; ℝ⟯}
    {r : (Fin n → C^∞⟮I, N; ℝ⟯) →ₗ[C^∞⟮I, N; ℝ⟯] G} (hi : r.comp i = LinearMap.id)

include h hi in
theorem smoothIn_iff_coordinates (b : Along I σ G k) :
    FiberForm.SmoothIn J b ↔ FiberForm.ChartColumns J (FiberForm.coordinates i b) := by
  rw [FiberForm.chartColumns_iff_entries J, ← globalForm_range h,
    FiberForm.contractions_iff_coordinates _ _ (globalRead_smul h k) hi]
  exact forall_congr' fun j =>
    globalRead_iff h k (FiberForm.contract b ((LinearMap.proj j).comp i))

variable [Module.Finite C^∞⟮I, N; ℝ⟯ G] [Module.Projective C^∞⟮I, N; ℝ⟯ G]

include hi in
theorem globalForm_projected_iff
    (H : M → ↥(ordered p) → Times p [⋀^Fin k]→L[ℝ] (Fin n → ℝ)) :
    (∃! z, ∀ x t v, FiberForm.coordinates i (globalForm h k z) x t v = H x t v) ↔
      ChartJoint J 𝓘(ℝ, Times p [⋀^Fin k]→L[ℝ] (Fin n → ℝ)) H ∧
      ∀ x t v, Matrix.toLin' ((fiberPoint I (σ x t)).mapMatrix (ProjectiveFrame.projection i r))
        (H x t v) = H x t v :=
  FiberForm.existsUnique_projected_iff hi (globalFormEquiv h G k) (ChartJoint J 𝓘(ℝ, _))
    (smoothIn_iff_coordinates h hi) H

end GlobalResolutions.Kernel.CE
