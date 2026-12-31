module

public import GlobalResolutions.MCAnchor
public import GlobalResolutions.MCCovectors

@[expose] public section

/-!
# The function differential through the tangent bundle

The source fibers may vary in dimension between components. All pointwise
equations use the composite with the anchor.
-/

open Set
open scoped ContDiff Manifold

noncomputable section

namespace GlobalResolutions.Kernel.Bar.MCFunctions

variable {F H N X : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] [TopologicalSpace N] [ChartedSpace H N]
    {I : ModelWithCorners ℝ F H} {p : ℕ}
    {A : N → Type*} [∀ y, AddCommMonoid (A y)] [∀ y, Module ℝ (A y)]
    {σ : X → ↥(ordered p) → N} {ρ : ∀ y, A y →ₗ[ℝ] TangentSpace I y}
    {α : ∀ x t, Times p →ₗ[ℝ] A (σ x t)}

/-- The tangent-valued one-form obtained by applying the anchor fiberwise. -/
def anchoredForm (σ : X → ↥(ordered p) → N) (ρ : ∀ y, A y →ₗ[ℝ] TangentSpace I y)
    (α : ∀ x t, Times p →ₗ[ℝ] A (σ x t)) (x : X) (t : ordered p) :
    Times p →ₗ[ℝ] TangentSpace I (σ x t) :=
  (ρ (σ x t)).comp (α x t)

def tangentId (I : ModelWithCorners ℝ F H) (y : N) :
    TangentSpace I y →ₗ[ℝ] TangentSpace I y := LinearMap.id

theorem anchorEquation_tangent :
    AnchorEquation σ (tangentId I) (anchoredForm σ ρ α) ↔ AnchorEquation σ ρ α := by
  rw [anchorEquation_iff, anchorEquation_iff]
  rfl

variable [IsManifold I 1 N]

theorem smooth_tangentId (I : ModelWithCorners ℝ F H) (N : Type*) [TopologicalSpace N]
    [ChartedSpace H N] [IsManifold I 1 N] :
    ContMDiff (I.prod 𝓘(ℝ, F)) I.tangent ∞ (anchorBundleMap F (tangentId (N := N) I)) :=
  contMDiff_id

/-- The smooth covector df on the tangent bundle itself. -/
def df : C^∞⟮I, N; ℝ⟯ →ₗ[ℝ] covectors I F (TangentSpace I : N → Type _) :=
  qFunction (smooth_tangentId I N)

theorem df_anchored (σ : X → ↥(ordered p) → N) (ρ : ∀ y, A y →ₗ[ℝ] TangentSpace I y)
    (α : ∀ x t, Times p →ₗ[ℝ] A (σ x t)) (f : C^∞⟮I, N; ℝ⟯)
    (x : X) (t : ordered p) (v : Times p) :
    (df f).val (σ x t) (anchoredForm σ ρ α x t v) =
      anchorFunction ρ f (σ x t) (α x t v) := rfl

end GlobalResolutions.Kernel.Bar.MCFunctions
