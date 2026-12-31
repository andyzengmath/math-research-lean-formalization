module

public import GlobalResolutions.MCAnchored
public import GlobalResolutions.MCGlobalAnchored
public import GlobalResolutions.MCAnchorLocal
public import GlobalResolutions.MCVelocitySmooth

@[expose] public section

/-!
# The function equation with local frames of varying sizes
-/

open Set
open scoped ContDiff Manifold

namespace GlobalResolutions.Kernel.Bar.MCFunctions

variable {F H N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] [TopologicalSpace N] [ChartedSpace H N]
    {I : ModelWithCorners ℝ F H} {p : ℕ}
    {A : N → Type*} [∀ y, AddCommMonoid (A y)] [∀ y, Module ℝ (A y)]
    {ρ : ∀ y, A y →ₗ[ℝ] TangentSpace I y}

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E}
    {σ : P → ↥(ordered p) → N} {α : ∀ x t, Times p →ₗ[ℝ] A (σ x t)}

theorem d_functions_velocity [IsManifold I 1 N] (hσ : Joint I σ)
    (f : C^∞⟮I, N; ℝ⟯) :
    ScalarFamily.d P p ((functions hσ).hom f) = oneForms hσ.smooth_velocity (df f) :=
  d_functions_of_anchor (smooth_tangentId I N) hσ.smooth_velocity
    (anchorEquation_iff.mpr (fun _ _ _ => rfl)) f

/-- The function equation as an equality of forms, in local coordinates
whose size may depend on the point. -/
theorem d_functions_local_iff [IsManifold I ∞ N] [FiniteDimensional ℝ F] [T2Space N]
    (hσ : Joint I σ) (h : ∀ x t v, InLocalFrame I ρ σ α x t v) :
    (∀ f, ScalarFamily.d P p ((functions hσ).hom f) =
      oneForms (jointOne_anchored_of_local hσ h) (df f)) ↔ AnchorEquation σ ρ α :=
  d_functions_anchored_iff (ρ := ρ) (α := α) (jointOne_anchored_of_local hσ h)

end

variable {D K M : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [TopologicalSpace K] [TopologicalSpace M] [ChartedSpace K M]
    {J : ModelWithCorners ℝ D K} {σ : M → ↥(ordered p) → N}
    {α : ∀ x t, Times p →ₗ[ℝ] A (σ x t)}

theorem d_globalFunctions_velocity [IsManifold I 1 N] (hσ : ChartJoint J I σ)
    (f : C^∞⟮I, N; ℝ⟯) :
    ManifoldScalar.d J M p ((globalFunctions hσ).hom f) =
      globalOneForms hσ.smooth_velocity (df f) :=
  d_globalFunctions_of_anchor (smooth_tangentId I N) hσ.smooth_velocity
    (anchorEquation_iff.mpr (fun _ _ _ => rfl)) f

/-- On a manifold the local coefficient condition is checked in each
chosen parameter chart at its center. -/
theorem d_globalFunctions_local_iff [IsManifold I ∞ N] [FiniteDimensional ℝ F] [T2Space N]
    (hσ : ChartJoint J I σ)
    (h : ∀ x t v, InLocalFrame I ρ
      (fun y : ↥((extChartAt J x).target) => σ ((extChartAt J x).symm y.val))
      (fun y => α ((extChartAt J x).symm y.val))
      ⟨extChartAt J x x, mem_extChartAt_target x⟩ t v) :
    (∀ f, ManifoldScalar.d J M p ((globalFunctions hσ).hom f) =
      globalOneForms (chartJointOne_anchored_of_local hσ h) (df f)) ↔ AnchorEquation σ ρ α :=
  d_globalFunctions_anchored_iff (ρ := ρ) (α := α)
    (chartJointOne_anchored_of_local hσ h)

end GlobalResolutions.Kernel.Bar.MCFunctions
