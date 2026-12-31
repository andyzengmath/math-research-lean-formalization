module

public import GlobalResolutions.AnchorSpecialization
public import GlobalResolutions.GlobalFormTest

@[expose] public section

/-!
# The split differential test from a section anchor in parameter charts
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
    (G : ℕ → Type*) [∀ i, AddCommGroup (G i)] [∀ i, Module C^∞⟮I, N; ℝ⟯ (G i)]
    [∀ i, Module.Finite C^∞⟮I, N; ℝ⟯ (G i)]
    [∀ i, Module.Projective C^∞⟮I, N; ℝ⟯ (G i)]
    (b : GlobalFields J I σ G)
    [FiniteDimensional ℝ F] [T2Space N] [IsManifold I ∞ N]

theorem globalFormMap_commutes_sections
    (ρ : G 0 →ₗ[C^∞⟮I, N; ℝ⟯] Cₛ^∞⟮I; F, (TangentSpace I : N → Type _)⟯)
    (Q : Differential (grading C^∞⟮I, N; ℝ⟯ (duals C^∞⟮I, N; ℝ⟯ G)))
    (hQ : ∀ a g y, functionPart Q a g y = mfderiv I 𝓘(ℝ, ℝ) a y (ρ g y)) :
    (globalFormMap h G b).Commutes Q (ManifoldScalar.dg J M p) ↔
      (∀ x t u, velocity I (σ x) t u =
        anchorOfSections ρ (σ x t) ((b 0).val x t (fun _ => u))) ∧
      ∀ i, i + 1 < p → ∀ l, (globalFormMap h G b).hom
        (Q.toLinearMap (symbol C^∞⟮I, N; ℝ⟯ (duals C^∞⟮I, N; ℝ⟯ G) i l)) =
        ManifoldScalar.d J M p ((globalFormMap h G b).hom
          (symbol C^∞⟮I, N; ℝ⟯ (duals C^∞⟮I, N; ℝ⟯ G) i l)) :=
  globalFormMap_commutes_below h G b Q (anchorOfSections ρ) fun a g y =>
    (hQ a g y).trans (anchorFunction_anchorOfSections ρ a y g).symm

end GlobalResolutions.Kernel.CE
