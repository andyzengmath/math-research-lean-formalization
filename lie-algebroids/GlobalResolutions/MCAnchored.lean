module

public import GlobalResolutions.MCAnchoredForm
public import GlobalResolutions.MCFunctionEquation

@[expose] public section

/-!
# The anchor equation for variable source rank on a parameter domain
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
    {α : ∀ (x : P) (t : ordered p), Times p →ₗ[ℝ] A (σ x t)}
    {ρ : ∀ y, A y →ₗ[ℝ] TangentSpace I y}

/-- For pointwise equality on all directions the source fibers need
only be modules. The smoothness hypothesis is on the base map. -/
theorem d_functions_pointwise [FiniteDimensional ℝ F] [T2Space N] [IsManifold I ∞ N]
    (hσ : Joint I σ) (ρ : ∀ y, A y →ₗ[ℝ] TangentSpace I y)
    (α : ∀ x t, Times p →ₗ[ℝ] A (σ x t)) :
    (∀ f x t v, oneValue x t v (d P p ((functions hσ).hom f)) =
      anchorFunction ρ f (σ x t) (α x t v)) ↔ AnchorEquation σ ρ α := by
  rw [anchorEquation_iff_functions]
  refine forall_congr' fun f => forall_congr' fun x => forall_congr' fun t =>
    forall_congr' fun v => ?_
  exact ⟨fun h => (d_functions hσ f x t v).symm.trans h,
    fun h => (d_functions hσ f x t v).trans h⟩

/-- With jointly smooth anchored data, evaluate Qf as a relative one-form.
This evaluation exists before imposing any MC equation. -/
theorem oneForms_df [IsManifold I 1 N]
    (h : JointOne I F σ (anchoredForm σ ρ α))
    (f : C^∞⟮I, N; ℝ⟯) (x : P) (t : ordered p) (v : Times p) :
    oneValue x t v (oneForms h (df f)) =
      anchorFunction ρ f (σ x t) (α x t v) :=
  (oneValue_oneForms h _ x t v).trans (df_anchored σ ρ α f x t v)

/-- The form equation allows variable source rank, since only
the tangent bundle needs a fixed model fiber. -/
theorem d_functions_anchored_iff [FiniteDimensional ℝ F] [T2Space N] [IsManifold I ∞ N]
    (h : JointOne I F σ (anchoredForm σ ρ α)) :
    (∀ f, d P p ((functions h.base).hom f) = oneForms h (df f)) ↔
      AnchorEquation σ ρ α :=
  (d_functions_iff_anchor (smooth_tangentId I N) h).trans anchorEquation_tangent

variable [IsManifold I 1 N]
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [TopologicalSpace (TotalSpace B A)] [∀ y, TopologicalSpace (A y)] [FiberBundle B A]
    (hρ : ContMDiff (I.prod 𝓘(ℝ, B)) I.tangent ∞ (anchorBundleMap B ρ))
    (hα : JointOne I B σ α)

theorem JointOne.anchored (hρ : ContMDiff (I.prod 𝓘(ℝ, B)) I.tangent ∞
    (anchorBundleMap B ρ)) (hα : JointOne I B σ α) :
    JointOne I F σ (anchoredForm σ ρ α) :=
  fun v => (hα v).comp hρ

/-- In the bundle formulation this agrees with direct evaluation of
the original fiber-linear covector. -/
theorem oneForms_anchored (f : C^∞⟮I, N; ℝ⟯) :
    oneForms (hα.anchored hρ) (df f) = oneForms hα (qFunction hρ f) := by
  refine ext_one (pullCovector_mem (hα.anchored hρ) _) (pullCovector_mem hα _) fun x t v => ?_
  rw [oneForms_df, oneValue_oneForms]
  rfl

end GlobalResolutions.Kernel.Bar.MCFunctions
