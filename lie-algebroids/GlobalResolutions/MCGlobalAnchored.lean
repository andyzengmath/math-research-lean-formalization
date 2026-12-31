module

public import GlobalResolutions.MCAnchoredForm
public import GlobalResolutions.MCGlobalEquation

@[expose] public section

/-!
# The anchor equation for variable source rank over a parameter manifold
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
    {α : ∀ (x : M) (t : ordered p), Times p →ₗ[ℝ] A (σ x t)}
    {ρ : ∀ y, A y →ₗ[ℝ] TangentSpace I y}

/-- For pointwise equality on all directions the source fibers need
only be modules. The smoothness hypothesis is on the base map. -/
theorem d_globalFunctions_pointwise [FiniteDimensional ℝ F] [T2Space N] [IsManifold I ∞ N]
    (hσ : ChartJoint J I σ) (ρ : ∀ y, A y →ₗ[ℝ] TangentSpace I y)
    (α : ∀ x t, Times p →ₗ[ℝ] A (σ x t)) :
    (∀ f x t v, oneValue J x t v (d J M p ((globalFunctions hσ).hom f)) =
      anchorFunction ρ f (σ x t) (α x t v)) ↔ AnchorEquation σ ρ α := by
  rw [anchorEquation_iff_functions]
  refine forall_congr' fun f => forall_congr' fun x => forall_congr' fun t =>
    forall_congr' fun v => ?_
  exact ⟨fun h => (d_globalFunctions hσ f x t v).symm.trans h,
    fun h => (d_globalFunctions hσ f x t v).trans h⟩

/-- With jointly smooth anchored data, evaluate Qf as a relative one-form.
This evaluation exists before imposing any MC equation. -/
theorem globalOneForms_df [IsManifold I 1 N]
    (h : ChartJointOne J I F σ (anchoredForm σ ρ α))
    (f : C^∞⟮I, N; ℝ⟯) (x : M) (t : ordered p) (v : Times p) :
    oneValue J x t v (globalOneForms h (df f)) =
      anchorFunction ρ f (σ x t) (α x t v) :=
  (oneValue_globalOneForms h _ x t v).trans (df_anchored σ ρ α f x t v)

/-- The form equation allows variable source rank, since only
the tangent bundle needs a fixed model fiber. -/
theorem d_globalFunctions_anchored_iff [FiniteDimensional ℝ F] [T2Space N] [IsManifold I ∞ N]
    (h : ChartJointOne J I F σ (anchoredForm σ ρ α)) :
    (∀ f, d J M p ((globalFunctions h.base).hom f) = globalOneForms h (df f)) ↔
      AnchorEquation σ ρ α :=
  (d_globalFunctions_iff_anchor (smooth_tangentId I N) h).trans anchorEquation_tangent

variable [IsManifold I 1 N]
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [TopologicalSpace (TotalSpace B A)] [∀ y, TopologicalSpace (A y)] [FiberBundle B A]
    (hρ : ContMDiff (I.prod 𝓘(ℝ, B)) I.tangent ∞ (anchorBundleMap B ρ))
    (hα : ChartJointOne J I B σ α)

theorem ChartJointOne.anchored (hρ : ContMDiff (I.prod 𝓘(ℝ, B)) I.tangent ∞
    (anchorBundleMap B ρ)) (hα : ChartJointOne J I B σ α) :
    ChartJointOne J I F σ (anchoredForm σ ρ α) :=
  fun v => (hα v).comp hρ

/-- In the bundle formulation this agrees with direct evaluation of
the original fiber-linear covector. -/
theorem globalOneForms_anchored (f : C^∞⟮I, N; ℝ⟯) :
    globalOneForms (hα.anchored hρ) (df f) = globalOneForms hα (qFunction hρ f) := by
  refine ext_one (globalCovector_mem (hα.anchored hρ) _) (globalCovector_mem hα _) fun x t v => ?_
  rw [globalOneForms_df, oneValue_globalOneForms]
  rfl

end GlobalResolutions.Kernel.Bar.MCFunctions
