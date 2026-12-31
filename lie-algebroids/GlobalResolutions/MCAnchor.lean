module

public import GlobalResolutions.MCVelocity
public import GlobalResolutions.MCTangentSeparation
public import GlobalResolutions.MCTangentEvaluation

@[expose] public section

/-!
# The geometric anchor equation
-/

open Set
open scoped ContDiff Manifold

namespace GlobalResolutions.Kernel.Bar.MCFunctions

variable {X Y F H N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] [TopologicalSpace N] [ChartedSpace H N]
    {I : ModelWithCorners ℝ F H} {p q : ℕ}
    {A : N → Type*} [∀ y, AddCommMonoid (A y)] [∀ y, Module ℝ (A y)]
    {σ : X → ↥(ordered p) → N} {ρ : ∀ y, A y →ₗ[ℝ] TangentSpace I y}
    {α : ∀ (x : X) (t : ordered p), Times p →ₗ[ℝ] A (σ x t)}

/-- The base derivative and the anchored degree-one datum agree as linear
maps at every parameter and every point of the closed simplex. -/
def AnchorEquation (σ : X → ↥(ordered p) → N) (ρ : ∀ y, A y →ₗ[ℝ] TangentSpace I y)
    (α : ∀ x t, Times p →ₗ[ℝ] A (σ x t)) : Prop :=
  ∀ x t, (velocity I (σ x) t).toLinearMap = (ρ (σ x t)).comp (α x t)

theorem anchorEquation_iff :
    AnchorEquation σ ρ α ↔
      ∀ x t v, velocity I (σ x) t v = ρ (σ x t) (α x t v) :=
  ⟨fun h x t v => DFunLike.congr_fun (h x t) v,
    fun h x t => LinearMap.ext (h x t)⟩

theorem AnchorEquation.change (h : AnchorEquation σ ρ α) (g : Y → X) :
    AnchorEquation (σ ∘ g) ρ (fun y => α (g y)) :=
  fun y => h (g y)

theorem AnchorEquation.simplex (h : AnchorEquation σ ρ α)
    (hs : ∀ x, ContMDiffOn 𝓘(ℝ, Times p) I ∞ (onTimes (σ x)) (ordered p))
    (τ : SimplexMap p q) :
    AnchorEquation (fun x (s : ordered q) => σ x ⟨τ.map s, τ.mapsTo_ordered s.property⟩) ρ
      (fun x s => (α x ⟨τ.map s, τ.mapsTo_ordered s.property⟩).comp τ.linear.toLinearMap) :=
  anchorEquation_iff.mpr fun x t v =>
    (velocity_simplex (hs x) τ t v).trans (anchorEquation_iff.mp h x _ _)

theorem anchorEquation_zero (σ : X → ↥(ordered 0) → N)
    (ρ : ∀ y, A y →ₗ[ℝ] TangentSpace I y) (α : ∀ x t, Times 0 →ₗ[ℝ] A (σ x t)) :
    AnchorEquation σ ρ α := by
  refine anchorEquation_iff.mpr fun x t v => ?_
  rw [Subsingleton.elim v 0, map_zero, map_zero, map_zero]

/-- The sign on functions is positive. Testing all smooth functions
recovers the equation because their differentials separate tangent vectors. -/
theorem anchorEquation_iff_functions [FiniteDimensional ℝ F] [T2Space N] [IsManifold I ∞ N] :
    AnchorEquation σ ρ α ↔ ∀ (f : C^∞⟮I, N; ℝ⟯) x t v,
      mfderiv I 𝓘(ℝ, ℝ) f (σ x t) (velocity I (σ x) t v) =
        anchorFunction ρ f (σ x t) (α x t v) := by
  rw [anchorEquation_iff]
  exact ⟨fun h f x t v => congrArg (mfderiv I 𝓘(ℝ, ℝ) f (σ x t)) (h x t v),
    fun h x t v => tangent_ext (I := I) (x := σ x t) fun f => h f x t v⟩

end GlobalResolutions.Kernel.Bar.MCFunctions
