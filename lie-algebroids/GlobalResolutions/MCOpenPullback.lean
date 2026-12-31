module

public import GlobalResolutions.MCOpenScalar
public import GlobalResolutions.MCCovectorPullback
public import GlobalResolutions.MCGlobalCovectors

@[expose] public section

/-!
# The two pullbacks agree on Euclidean test opens
-/

open Bundle Set TopologicalSpace
open scoped ContDiff Manifold

namespace GlobalResolutions.Kernel.Bar.MCFunctions

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {U : Opens D} {p : ℕ}

theorem point_asManifold (x : U) (t : ordered p) (a : ScalarFamily.Space (U : Set D) p) :
    (ManifoldScalar.point 𝓘(ℝ, D) x t).hom ((asManifold U p).hom a) =
      (ScalarFamily.point (P := (U : Set D)) x t).hom a := rfl

theorem oneValue_asManifold (x : U) (t : ordered p) (v : Times p)
    (a : ScalarFamily.Space (U : Set D) p) :
    ManifoldScalar.oneValue 𝓘(ℝ, D) x t v ((asManifold U p).hom a) =
      ScalarFamily.oneValue (P := (U : Set D)) x t v a := by
  cases p <;> rfl

variable {F H N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] [TopologicalSpace N] [ChartedSpace H N]
    {I : ModelWithCorners ℝ F H} {σ : U → ↥(ordered p) → N}

theorem asManifold_functions (hσ : Joint (P := (U : Set D)) I σ) :
    (asManifold U p).comp (functions hσ) =
      globalFunctions ((chartJoint_open_iff U I σ).mpr hσ) := by
  refine map_ext (ManifoldScalar.point 𝓘(ℝ, D)) ManifoldScalar.ext_zero fun f x t => ?_
  exact ((point_asManifold x t _).trans (point_functions hσ f x t)).trans
    (point_globalFunctions _ f x t).symm

variable {A : N → Type*} [∀ y, AddCommMonoid (A y)] [∀ y, Module ℝ (A y)]
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [TopologicalSpace (TotalSpace B A)] [∀ y, TopologicalSpace (A y)] [FiberBundle B A]
    {α : ∀ (x : U) (t : ordered p), Times p →ₗ[ℝ] A (σ x t)}

theorem chartJointOne_open_iff :
    ChartJointOne 𝓘(ℝ, D) I B σ α ↔ JointOne (P := (U : Set D)) I B σ α :=
  forall_congr' fun _ => chartJoint_open_iff U _ _

theorem asManifold_oneForms (hα : JointOne (P := (U : Set D)) I B σ α)
    (η : covectors I B A) :
    (asManifold U p).hom (oneForms hα η) =
      globalOneForms (chartJointOne_open_iff.mpr hα) η := by
  refine ManifoldScalar.ext_one ((asManifold U p).preserves (pullCovector_mem hα η))
    (globalCovector_mem (chartJointOne_open_iff.mpr hα) η) fun x t v => ?_
  rw [oneValue_asManifold, oneValue_oneForms, oneValue_globalOneForms]

end GlobalResolutions.Kernel.Bar.MCFunctions
