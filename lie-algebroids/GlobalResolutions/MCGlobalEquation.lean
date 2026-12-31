module

public import GlobalResolutions.MCGlobalCovectors
public import GlobalResolutions.MCAnchor

@[expose] public section

/-!
# The anchor equation over a parameter manifold
-/

open Bundle Set
open scoped ContDiff Manifold

namespace GlobalResolutions.Kernel.Bar.MCFunctions

open ManifoldScalar

variable {D K M F H N : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [TopologicalSpace K] [TopologicalSpace M] [ChartedSpace K M]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
    [TopologicalSpace N] [ChartedSpace H N]
    {J : ModelWithCorners ℝ D K} {I : ModelWithCorners ℝ F H}
    {p q : ℕ} {σ : M → ↥(ordered p) → N}
    {A : N → Type*} [∀ y, AddCommMonoid (A y)] [∀ y, Module ℝ (A y)]
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [TopologicalSpace (TotalSpace B A)] [∀ y, TopologicalSpace (A y)] [FiberBundle B A]
    {α : ∀ (x : M) (t : ordered p), Times p →ₗ[ℝ] A (σ x t)}

theorem d_globalFunctions_of_anchor [IsManifold I 1 N]
    {ρ : ∀ y, A y →ₗ[ℝ] TangentSpace I y}
    (hρ : ContMDiff (I.prod 𝓘(ℝ, B)) I.tangent ∞ (anchorBundleMap B ρ))
    (hα : ChartJointOne J I B σ α) (h : AnchorEquation σ ρ α) (f : C^∞⟮I, N; ℝ⟯) :
    d J M p ((globalFunctions hα.base).hom f) = globalOneForms hα (qFunction hρ f) := by
  have hf : (globalFunctions hα.base).hom f ∈ part J M p 0 :=
    function_mem (hα.base.function f)
  refine ext_one ((dg J M p).degree hf) (globalCovector_mem hα _) fun x t v => ?_
  rw [d_globalFunctions, oneValue_globalOneForms, qFunction_apply, anchorEquation_iff.mp h]

/-- The anchor condition on the closed simplex is equivalent to the
function differential equation in the global relative algebra. -/
theorem d_globalFunctions_iff_anchor [FiniteDimensional ℝ F] [T2Space N] [IsManifold I ∞ N]
    {ρ : ∀ y, A y →ₗ[ℝ] TangentSpace I y}
    (hρ : ContMDiff (I.prod 𝓘(ℝ, B)) I.tangent ∞ (anchorBundleMap B ρ))
    (hα : ChartJointOne J I B σ α) :
    (∀ f, d J M p ((globalFunctions hα.base).hom f) =
      globalOneForms hα (qFunction hρ f)) ↔ AnchorEquation σ ρ α := by
  refine ⟨fun h => anchorEquation_iff_functions.mpr fun f x t v => ?_,
    d_globalFunctions_of_anchor hρ hα⟩
  rw [← d_globalFunctions hα.base, h, oneValue_globalOneForms]
  rfl

end GlobalResolutions.Kernel.Bar.MCFunctions
