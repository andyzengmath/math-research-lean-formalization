module

public import GlobalResolutions.MCTangentEvaluation
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import Mathlib.RingTheory.Derivation.Basic

@[expose] public section

/-!
# The anchor on smooth sections

Evaluating the differential along a smooth linear bundle anchor gives a
derivation of the algebra of smooth functions for each smooth section.
-/

open Bundle
open scoped ContDiff Manifold

noncomputable section

namespace GlobalResolutions.Kernel.Bar.MCFunctions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : N → Type*} [∀ y, AddCommGroup (A y)] [∀ y, Module ℝ (A y)]
    [TopologicalSpace (TotalSpace F A)] [∀ y, TopologicalSpace (A y)]
    [FiberBundle F A] [VectorBundle ℝ F A]

/-- Smooth functions act on smooth sections by pointwise scalar multiplication. -/
@[instance_reducible]
def instSectionModule : Module C^∞⟮I, N; ℝ⟯ Cₛ^∞⟮I; F, A⟯ where
  smul f s := ⟨fun y => f y • s y, f.contMDiff.smul_section s.contMDiff⟩
  one_smul s := ContMDiffSection.ext fun y => one_smul ℝ (s y)
  mul_smul f g s := ContMDiffSection.ext fun y => mul_smul (f y) (g y) (s y)
  smul_zero f := ContMDiffSection.ext fun y => smul_zero (A := A y) (f y)
  smul_add f s t := ContMDiffSection.ext fun y => smul_add (f y) (s y) (t y)
  zero_smul s := ContMDiffSection.ext fun y => zero_smul ℝ (s y)
  add_smul f g s := ContMDiffSection.ext fun y => add_smul (f y) (g y) (s y)

attribute [scoped instance] instSectionModule

theorem section_smul_apply (f : C^∞⟮I, N; ℝ⟯) (s : Cₛ^∞⟮I; F, A⟯) (y : N) :
    (f • s) y = f y • s y := rfl

variable [IsManifold I 1 N] {ρ : ∀ y, A y →ₗ[ℝ] TangentSpace I y}

/-- The degree-zero anchor on sections with values in real derivations of smooth functions. -/
def anchorDerivation
    (hρ : ContMDiff (I.prod 𝓘(ℝ, F)) I.tangent ∞ (anchorBundleMap F ρ)) :
    Cₛ^∞⟮I; F, A⟯ →ₗ[C^∞⟮I, N; ℝ⟯] Derivation ℝ C^∞⟮I, N; ℝ⟯ C^∞⟮I, N; ℝ⟯ where
  toFun s := Derivation.mk'
    { toFun := fun f => ⟨fun y => anchorFunction ρ f y (s y),
        (contMDiff_anchorFunction hρ f).comp s.contMDiff⟩
      map_add' := fun f g => ContMDiffMap.ext fun y =>
        DFunLike.congr_fun (congrFun ((anchorFunction ρ).map_add f g) y) (s y)
      map_smul' := fun r f => ContMDiffMap.ext fun y =>
        DFunLike.congr_fun (congrFun ((anchorFunction ρ).map_smul r f) y) (s y) }
    fun f g => ContMDiffMap.ext fun y => anchorFunction_mul ρ f g y (s y)
  map_add' s t := Derivation.ext fun f => ContMDiffMap.ext fun y =>
    (anchorFunction ρ f y).map_add (s y) (t y)
  map_smul' r s := Derivation.ext fun f => ContMDiffMap.ext fun y =>
    (anchorFunction ρ f y).map_smul (r y) (s y)

theorem anchorDerivation_apply
    (hρ : ContMDiff (I.prod 𝓘(ℝ, F)) I.tangent ∞ (anchorBundleMap F ρ))
    (s : Cₛ^∞⟮I; F, A⟯) (f : C^∞⟮I, N; ℝ⟯) (y : N) :
    anchorDerivation hρ s f y = anchorFunction ρ f y (s y) := rfl

end GlobalResolutions.Kernel.Bar.MCFunctions
