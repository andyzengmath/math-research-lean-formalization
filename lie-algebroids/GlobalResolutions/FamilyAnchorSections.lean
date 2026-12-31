module

public import GlobalResolutions.AnchorSpecialization
public import GlobalResolutions.FamilyFormTest

@[expose] public section

/-!
# The split differential test from a section anchor on parameter sets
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
    (G : ℕ → Type*) [∀ i, AddCommGroup (G i)] [∀ i, Module C^∞⟮I, N; ℝ⟯ (G i)]
    [∀ i, Module.Finite C^∞⟮I, N; ℝ⟯ (G i)]
    [∀ i, Module.Projective C^∞⟮I, N; ℝ⟯ (G i)]
    (b : FamilyFields I σ G)
    [FiniteDimensional ℝ F] [T2Space N] [IsManifold I ∞ N]

theorem familyFormMap_commutes_sections
    (ρ : G 0 →ₗ[C^∞⟮I, N; ℝ⟯] Cₛ^∞⟮I; F, (TangentSpace I : N → Type _)⟯)
    (Q : Differential (grading C^∞⟮I, N; ℝ⟯ (duals C^∞⟮I, N; ℝ⟯ G)))
    (hQ : ∀ a g y, functionPart Q a g y = mfderiv I 𝓘(ℝ, ℝ) a y (ρ g y)) :
    (familyFormMap h G b).Commutes Q (ScalarFamily.dg P p) ↔
      (∀ x t u, velocity I (σ x) t u =
        anchorOfSections ρ (σ x t) ((b 0).val x t (fun _ => u))) ∧
      ∀ i, i + 1 < p → ∀ l, (familyFormMap h G b).hom
        (Q.toLinearMap (symbol C^∞⟮I, N; ℝ⟯ (duals C^∞⟮I, N; ℝ⟯ G) i l)) =
        ScalarFamily.d P p ((familyFormMap h G b).hom
          (symbol C^∞⟮I, N; ℝ⟯ (duals C^∞⟮I, N; ℝ⟯ G) i l)) :=
  familyFormMap_commutes_below h G b Q (anchorOfSections ρ) fun a g y =>
    (hQ a g y).trans (anchorFunction_anchorOfSections ρ a y g).symm

end GlobalResolutions.Kernel.CE
