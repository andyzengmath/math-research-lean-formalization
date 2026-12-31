module

public import GlobalResolutions.MCAnchorDerivation
public import GlobalResolutions.MCCovectors

@[expose] public section

/-!
# Agreement of the geometric and algebraic function differentials
-/

open Bundle Set
open scoped ContDiff Manifold

noncomputable section

namespace GlobalResolutions.Kernel.Bar.MCFunctions

variable {F H N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] [TopologicalSpace N] [ChartedSpace H N]
    {I : ModelWithCorners ℝ F H}
    {A : N → Type*} [∀ y, AddCommGroup (A y)] [∀ y, Module ℝ (A y)]
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [TopologicalSpace (TotalSpace B A)] [∀ y, TopologicalSpace (A y)] [FiberBundle B A]
    [VectorBundle ℝ B A]

/-- Pairing with a smooth section gives an element of the algebraic
dual of the module of sections over the smooth functions. -/
def onSections (η : covectors I B A) :
    Cₛ^∞⟮I; B, A⟯ →ₗ[C^∞⟮I, N; ℝ⟯] C^∞⟮I, N; ℝ⟯ where
  toFun s := ⟨fun y => η.val y (s y), (smooth_covector η).comp s.contMDiff⟩
  map_add' s t := ContMDiffMap.ext fun y => (η.val y).map_add (s y) (t y)
  map_smul' f s := ContMDiffMap.ext fun y => (η.val y).map_smul (f y) (s y)

theorem onSections_apply (η : covectors I B A) (s : Cₛ^∞⟮I; B, A⟯) (y : N) :
    onSections η s y = η.val y (s y) := rfl

theorem onSections_scale (f : C^∞⟮I, N; ℝ⟯) (η : covectors I B A) :
    onSections (scale f η) = f • onSections η :=
  LinearMap.ext fun _ => ContMDiffMap.ext fun _ => rfl

/-- With suspension in degree zero the anchor term is the entire
cochain on a section. -/
theorem onSections_qFunction [IsManifold I 1 N]
    {ρ : ∀ y, A y →ₗ[ℝ] TangentSpace I y}
    (hρ : ContMDiff (I.prod 𝓘(ℝ, B)) I.tangent ∞ (anchorBundleMap B ρ))
    (f : C^∞⟮I, N; ℝ⟯) (s : Cₛ^∞⟮I; B, A⟯) :
    onSections (qFunction hρ f) s = anchorDerivation hρ s f :=
  ContMDiffMap.ext fun y => (anchorDerivation_apply hρ s f y).symm

end GlobalResolutions.Kernel.Bar.MCFunctions
