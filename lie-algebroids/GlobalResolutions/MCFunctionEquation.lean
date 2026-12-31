module

public import GlobalResolutions.MCCovectorPullback
public import GlobalResolutions.MCAnchor

@[expose] public section

/-!
# The function equation for MC pullback on a parameter domain
-/

open Bundle Set
open scoped ContDiff Manifold

namespace GlobalResolutions.Kernel.Bar.MCFunctions

open ScalarFamily

variable {E F H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
    [TopologicalSpace N] [ChartedSpace H N] {I : ModelWithCorners ℝ F H}
    {P : Set E} {p q : ℕ} {σ : P → ↥(ordered p) → N}
    {A : N → Type*} [∀ y, AddCommMonoid (A y)] [∀ y, Module ℝ (A y)]
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [TopologicalSpace (TotalSpace B A)] [∀ y, TopologicalSpace (A y)] [FiberBundle B A]
    {α : ∀ (x : P) (t : ordered p), Times p →ₗ[ℝ] A (σ x t)}

/-- The anchor suffices for compatibility with the differential on
functions, with no separation hypothesis on the base. -/
theorem d_functions_of_anchor [IsManifold I 1 N]
    {ρ : ∀ y, A y →ₗ[ℝ] TangentSpace I y}
    (hρ : ContMDiff (I.prod 𝓘(ℝ, B)) I.tangent ∞ (anchorBundleMap B ρ))
    (hα : JointOne I B σ α) (h : AnchorEquation σ ρ α) (f : C^∞⟮I, N; ℝ⟯) :
    d P p ((functions hα.base).hom f) = oneForms hα (qFunction hρ f) := by
  refine ext_one (d_mem (pullFunction_mem hα.base f)) (pullCovector_mem hα _) fun x t v => ?_
  rw [d_functions, oneValue_oneForms, qFunction_apply, anchorEquation_iff.mp h]

/-- Equivalence between the CE map equation on all smooth functions
and the full tangent equation, including faces and degenerate simplices. -/
theorem d_functions_iff_anchor [FiniteDimensional ℝ F] [T2Space N] [IsManifold I ∞ N]
    {ρ : ∀ y, A y →ₗ[ℝ] TangentSpace I y}
    (hρ : ContMDiff (I.prod 𝓘(ℝ, B)) I.tangent ∞ (anchorBundleMap B ρ))
    (hα : JointOne I B σ α) :
    (∀ f, d P p ((functions hα.base).hom f) = oneForms hα (qFunction hρ f)) ↔
      AnchorEquation σ ρ α := by
  refine ⟨fun h => anchorEquation_iff_functions.mpr fun f x t v => ?_,
    d_functions_of_anchor hρ hα⟩
  rw [← d_functions hα.base, h, oneValue_oneForms]
  rfl

end GlobalResolutions.Kernel.Bar.MCFunctions
