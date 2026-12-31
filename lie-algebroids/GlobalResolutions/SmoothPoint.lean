module

public import GlobalResolutions.FiberSmooth
public import GlobalResolutions.MCFunctionPullback

@[expose] public section

/-!
# Fibers along a smooth family

The scalar structure of each tensor fiber comes from evaluation
of smooth functions at the corresponding base point.
-/

open Set
open GlobalResolutions.Kernel.Balanced
open GlobalResolutions.Kernel.Bar
open GlobalResolutions.Kernel.Bar.MCFunctions
open scoped TensorProduct ContDiff Manifold

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable {F H N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] [TopologicalSpace N] [ChartedSpace H N]

def fiberPoint (I : ModelWithCorners ℝ F H) (y : N) : C^∞⟮I, N; ℝ⟯ →+* ℝ :=
  ContMDiffMap.evalRingHom (I := I) (I' := 𝓘(ℝ, ℝ)) (n := ∞) (R := ℝ) y

theorem fiberPoint_apply (I : ModelWithCorners ℝ F H) (y : N) (f : C^∞⟮I, N; ℝ⟯) :
    fiberPoint I y f = f y := rfl

theorem fiberPoint_surjective (I : ModelWithCorners ℝ F H) (y : N) :
    Function.Surjective (fiberPoint I y) :=
  fun c => ⟨⟨fun _ => c, contMDiff_const⟩, rfl⟩

theorem point_test_surjective (I : ModelWithCorners ℝ F H) (y : N) {G : Type*}
    [AddCommGroup G] [Module C^∞⟮I, N; ℝ⟯ G] [Module.Projective C^∞⟮I, N; ℝ⟯ G] :
    Function.Surjective (Fiber.test (fiberPoint I y) (G := G)) :=
  Fiber.test_surjective _ (fiberPoint_surjective I y)

/-- Relative alternating fields valued in the pullback of the point fibers. -/
abbrev Along (I : ModelWithCorners ℝ F H) {X : Type*} {p : ℕ}
    (σ : X → ↥(ordered p) → N) (G : Type*) [AddCommGroup G] [Module C^∞⟮I, N; ℝ⟯ G] (k : ℕ) :=
  FiberForm (fun x t => fiberPoint I (σ x t)) G (Times p) k

end GlobalResolutions.Kernel.CE
