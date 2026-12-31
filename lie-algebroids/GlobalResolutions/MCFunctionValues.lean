module

public import GlobalResolutions.BalancedBaseGrade
public import GlobalResolutions.BarSimplexMap
public import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions

@[expose] public section

/-!
# Maps out of smooth functions detected by point evaluation
-/

open Set
open scoped ContDiff Manifold

noncomputable section

namespace GlobalResolutions.Kernel.Bar.MCFunctions

variable {F H N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] [TopologicalSpace N] [ChartedSpace H N]
    {I : ModelWithCorners ℝ F H} {X R : Type*} [Ring R] [Algebra ℝ R]
    {p : ℕ} {β : Balanced.RingGrade R}
    (point : X → ↥(ordered p) → Balanced.ScalarMap β (Balanced.RingGrade.base ℝ))
    (ext₀ : ∀ {a b : R}, a ∈ β.grade.part 0 → b ∈ β.grade.part 0 →
      (∀ x t, (point x t).hom a = (point x t).hom b) → a = b)

/-- Lift pointwise evaluation to a graded algebra map using degree-zero
representatives. This applies both on a chart and on a parameter manifold. -/
def fromValues (σ : X → ↥(ordered p) → N)
    (u : C^∞⟮I, N; ℝ⟯ → R) (hu : ∀ f, u f ∈ β.grade.part 0)
    (he : ∀ f x t, (point x t).hom (u f) = f (σ x t)) :
    Balanced.ScalarMap (Balanced.RingGrade.base C^∞⟮I, N; ℝ⟯) β :=
  Balanced.ScalarMap.fromBase
    { toFun := u
      map_zero' := by
        refine ext₀ (hu _) (zero_mem _) fun x t => ?_
        rw [he, map_zero]
        rfl
      map_one' := by
        refine ext₀ (hu _) β.one_mem fun x t => ?_
        rw [he, map_one]
        rfl
      map_add' := by
        intro f g
        refine ext₀ (hu _) (add_mem (hu f) (hu g)) fun x t => ?_
        rw [he, map_add, he, he]
        rfl
      map_mul' := by
        intro f g
        refine ext₀ (hu _) (β.mul_mem (hu f) (hu g)) fun x t => ?_
        rw [he, map_mul, he, he]
        rfl
      commutes' := by
        intro c
        apply ext₀ (hu _)
        · rw [Algebra.algebraMap_eq_smul_one]
          exact Submodule.smul_mem _ c β.one_mem
        · intro x t
          rw [he, AlgHom.commutes]
          rfl }
    hu

include ext₀ in
theorem map_ext {u v : Balanced.ScalarMap (Balanced.RingGrade.base C^∞⟮I, N; ℝ⟯) β}
    (h : ∀ f x t, (point x t).hom (u.hom f) = (point x t).hom (v.hom f)) : u = v := by
  have he : u.hom = v.hom := by
    exact AlgHom.ext fun f => ext₀ (u.preserves (Balanced.RingGrade.base_zero _ f))
      (v.preserves (Balanced.RingGrade.base_zero _ f)) (h f)
  cases u
  cases v
  congr

end GlobalResolutions.Kernel.Bar.MCFunctions
