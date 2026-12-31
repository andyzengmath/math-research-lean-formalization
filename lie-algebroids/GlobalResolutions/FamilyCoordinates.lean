module

public import GlobalResolutions.FamilyFiber
public import GlobalResolutions.FiberChartColumns
public import GlobalResolutions.FiberProjection

@[expose] public section

/-!
# Smooth projected forms on parameter sets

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

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F H N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] [TopologicalSpace N] [ChartedSpace H N]
    {I : ModelWithCorners ℝ F H} {P : Set X} {p : ℕ} {σ : P → ↥(ordered p) → N}
    (h : Joint I σ)
    {G : Type*} [AddCommGroup G] [Module C^∞⟮I, N; ℝ⟯ G]
    {n k : ℕ} {i : G →ₗ[C^∞⟮I, N; ℝ⟯] Fin n → C^∞⟮I, N; ℝ⟯}
    {r : (Fin n → C^∞⟮I, N; ℝ⟯) →ₗ[C^∞⟮I, N; ℝ⟯] G} (hi : r.comp i = LinearMap.id)

include h hi in
theorem smoothOn_iff_coordinates (b : Along I σ G k) :
    FiberForm.SmoothOn b ↔ FiberForm.SmoothColumns (FiberForm.coordinates i b) := by
  rw [FiberForm.smoothColumns_iff_entries, ← familyForm_range h,
    FiberForm.contractions_iff_coordinates _ _ (familyRead_smul h k) hi]
  exact forall_congr' fun j =>
    familyRead_iff h k (FiberForm.contract b ((LinearMap.proj j).comp i))

variable [Module.Finite C^∞⟮I, N; ℝ⟯ G] [Module.Projective C^∞⟮I, N; ℝ⟯ G]

include hi in
theorem familyForm_projected_iff
    (H : P → ↥(ordered p) → Times p [⋀^Fin k]→L[ℝ] (Fin n → ℝ)) :
    (∃! z, ∀ x t v, FiberForm.coordinates i (familyForm h k z) x t v = H x t v) ↔
      Joint 𝓘(ℝ, Times p [⋀^Fin k]→L[ℝ] (Fin n → ℝ)) H ∧
      ∀ x t v, Matrix.toLin' ((fiberPoint I (σ x t)).mapMatrix (ProjectiveFrame.projection i r))
        (H x t v) = H x t v :=
  FiberForm.existsUnique_projected_iff hi (familyFormEquiv h G k) (Joint 𝓘(ℝ, _))
    (smoothOn_iff_coordinates h hi) H

end GlobalResolutions.Kernel.CE
