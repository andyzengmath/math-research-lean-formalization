module

public import GlobalResolutions.CEConvention
public import GlobalResolutions.MCFunctionSections

@[expose] public section

/-!
# Reading the first symbol on sections

The source in degree zero is identified with a module of smooth
sections. Agreement with the anchor derivation on sections determines
the dual label of the coefficient differential.
-/

open Bundle Set
open GlobalResolutions.Kernel.Balanced
open GlobalResolutions.Kernel.Bar
open GlobalResolutions.Kernel.Bar.MCFunctions
open scoped ContDiff Manifold

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable {F H N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] [TopologicalSpace N] [ChartedSpace H N]
    {I : ModelWithCorners ℝ F H}
    {G : ℕ → Type*} [∀ i, AddCommGroup (G i)] [∀ i, Module C^∞⟮I, N; ℝ⟯ (G i)]
    {V : N → Type*} [∀ y, AddCommGroup (V y)] [∀ y, Module ℝ (V y)]
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [TopologicalSpace (TotalSpace B V)] [∀ y, TopologicalSpace (V y)]
    [FiberBundle B V] [VectorBundle ℝ B V]

def sectionDual (e : G 0 ≃ₗ[C^∞⟮I, N; ℝ⟯] Cₛ^∞⟮I; B, V⟯) (η : covectors I B V) :
    duals C^∞⟮I, N; ℝ⟯ G 0 :=
  (onSections η).comp e.toLinearMap

variable [IsManifold I ∞ N]
    {ρ : ∀ y, V y →ₗ[ℝ] TangentSpace I y}
    (hρ : ContMDiff (I.prod 𝓘(ℝ, B)) I.tangent ∞ (anchorBundleMap B ρ))
    (e : G 0 ≃ₗ[C^∞⟮I, N; ℝ⟯] Cₛ^∞⟮I; B, V⟯)
    (Q : Differential (grading C^∞⟮I, N; ℝ⟯ (duals C^∞⟮I, N; ℝ⟯ G)))

theorem functionPart_eq_sectionDual (f : C^∞⟮I, N; ℝ⟯)
    (h : ∀ s, functionPart Q f s = anchorDerivation hρ (e s) f) :
    functionPart Q f = sectionDual e (qFunction hρ f) := by
  apply LinearMap.ext
  intro s
  exact (h s).trans (onSections_qFunction hρ f (e s)).symm

theorem coefficient_symbol (f : C^∞⟮I, N; ℝ⟯)
    (h : ∀ s, functionPart Q f s = anchorDerivation hρ (e s) f) :
    Q.toLinearMap (algebraMap C^∞⟮I, N; ℝ⟯ _ f) =
      unsigned C^∞⟮I, N; ℝ⟯ G 0 (sectionDual e (qFunction hρ f)) := by
  rw [← symbol_functionPart, functionPart_eq_sectionDual hρ e Q f h, unsigned,
    LinearMap.comp_apply, xi_zero]

end GlobalResolutions.Kernel.CE
