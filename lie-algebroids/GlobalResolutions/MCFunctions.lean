module

public import GlobalResolutions.MCFormValues
public import GlobalResolutions.MCJoint
public import GlobalResolutions.MCFunctionValues

@[expose] public section

/-!
# Pullback of smooth functions along the base simplex
-/

open Set
open scoped ContDiff Manifold

noncomputable section

namespace GlobalResolutions.Kernel.Bar.MCFunctions

open ScalarFamily

variable {E F H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
    [TopologicalSpace N] [ChartedSpace H N] {I : ModelWithCorners ℝ F H}
    {P : Set E} {p q : ℕ} {σ : P → ↥(ordered p) → N} (hσ : Joint I σ)

theorem Joint.smoothFunction (hσ : Joint I σ) (f : C^∞⟮I, N; 𝓘(ℝ, ℝ), ℝ⟯) :
    SmoothParameter (onProduct (fun x t => f (σ x t))) (P ×ˢ ordered p) univ :=
  (hσ.comp f.contMDiff).scalar

def pullFunction (f : C^∞⟮I, N; 𝓘(ℝ, ℝ), ℝ⟯) : Space P p :=
  ofFunction (hσ.smoothFunction f)

theorem pullFunction_mem (f : C^∞⟮I, N; 𝓘(ℝ, ℝ), ℝ⟯) :
    pullFunction hσ f ∈ part P p 0 :=
  ofFunction_mem _

theorem point_pullFunction (f : C^∞⟮I, N; 𝓘(ℝ, ℝ), ℝ⟯)
    (x : P) (t : ordered p) :
    (point x t).hom (pullFunction hσ f) = f (σ x t) :=
  onProduct_apply (fun x t => f (σ x t)) x t

/-- Pullback of smooth base functions into the relative scalar algebra,
with the base ring concentrated in degree zero. -/
def functions : Balanced.ScalarMap
    (Balanced.RingGrade.base C^∞⟮I, N; 𝓘(ℝ, ℝ), ℝ⟯) (ringGrade P p) :=
  fromValues point ext_zero σ (pullFunction hσ) (pullFunction_mem hσ) (point_pullFunction hσ)

theorem functions_apply (f : C^∞⟮I, N; 𝓘(ℝ, ℝ), ℝ⟯) :
    (functions hσ).hom f = ofFunction (hσ.smoothFunction f) := rfl

theorem point_functions (f : C^∞⟮I, N; 𝓘(ℝ, ℝ), ℝ⟯) (x : P) (t : ordered p) :
    (point x t).hom ((functions hσ).hom f) = f (σ x t) :=
  point_pullFunction hσ f x t

/-- The function component of the de Rham differential on the product
pairs the base differential with the simplex velocity. -/
theorem d_functions (f : C^∞⟮I, N; 𝓘(ℝ, ℝ), ℝ⟯)
    (x : P) (t : ordered p) (v : Times p) :
    oneValue x t v (d P p ((functions hσ).hom f)) =
      mfderiv I 𝓘(ℝ, ℝ) f (σ x t) (velocity I (σ x) t v) := by
  rw [functions_apply, oneValue_d_ofFunction]
  exact fderivWithin_apply_velocity (hσ.slice x) f
    (fun s => onProduct_apply (fun y r => f (σ y r)) x s) t v

end GlobalResolutions.Kernel.Bar.MCFunctions
