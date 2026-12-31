module

public import GlobalResolutions.MCTangentEvaluation

@[expose] public section

/-!
# Smooth covectors and the CE differential of functions
-/

open Bundle Set
open scoped ContDiff Manifold

noncomputable section

namespace GlobalResolutions.Kernel.Bar.MCFunctions

variable {F H N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] [TopologicalSpace N] [ChartedSpace H N]
    {I : ModelWithCorners ℝ F H}
    {A : N → Type*} [∀ y, AddCommMonoid (A y)] [∀ y, Module ℝ (A y)]
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [TopologicalSpace (TotalSpace B A)] [∀ y, TopologicalSpace (A y)] [FiberBundle B A]

/-- Smooth fiberwise linear functions on the degree-zero bundle. -/
def covectors (I : ModelWithCorners ℝ F H) (B : Type*) [NormedAddCommGroup B]
    [NormedSpace ℝ B] (A : N → Type*) [∀ y, AddCommMonoid (A y)] [∀ y, Module ℝ (A y)]
    [TopologicalSpace (TotalSpace B A)] [∀ y, TopologicalSpace (A y)] [FiberBundle B A] :
    Submodule ℝ (∀ y, A y →ₗ[ℝ] ℝ) where
  carrier := {η | ContMDiff (I.prod 𝓘(ℝ, B)) 𝓘(ℝ, ℝ) ∞
    (fun z : TotalSpace B A => η z.proj z.snd)}
  zero_mem' := contMDiff_const
  add_mem' {_ _} hu hv := ContMDiff.add hu hv
  smul_mem' c _ hu := (contMDiff_const (c := c)).mul hu

theorem smooth_covector (η : covectors I B A) :
    ContMDiff (I.prod 𝓘(ℝ, B)) 𝓘(ℝ, ℝ) ∞ (fun z : TotalSpace B A => η.val z.proj z.snd) :=
  η.property

def scale (f : C^∞⟮I, N; ℝ⟯) (η : covectors I B A) : covectors I B A :=
  ⟨fun y => f y • η.val y, (f.contMDiff.comp (Bundle.contMDiff_proj A)).mul
    (smooth_covector η)⟩

theorem scale_apply (f : C^∞⟮I, N; ℝ⟯) (η : covectors I B A) (y : N) (v : A y) :
    (scale f η).val y v = f y * η.val y v := rfl

variable [IsManifold I 1 N] {ρ : ∀ y, A y →ₗ[ℝ] TangentSpace I y}
    (hρ : ContMDiff (I.prod 𝓘(ℝ, B)) I.tangent ∞ (anchorBundleMap B ρ))

/-- The function part of Q, with positive sign in the suspension convention. -/
def qFunction : C^∞⟮I, N; ℝ⟯ →ₗ[ℝ] covectors I B A :=
  (anchorFunction ρ).codRestrict _ (contMDiff_anchorFunction hρ)

theorem qFunction_apply (f : C^∞⟮I, N; ℝ⟯) (y : N) (v : A y) :
    (qFunction hρ f).val y v = mfderiv I 𝓘(ℝ, ℝ) f y (ρ y v) := rfl

theorem qFunction_mul (f g : C^∞⟮I, N; ℝ⟯) :
    qFunction hρ (f * g) = scale f (qFunction hρ g) + scale g (qFunction hρ f) := by
  apply Subtype.ext
  funext y
  exact LinearMap.ext (anchorFunction_mul ρ f g y)

end GlobalResolutions.Kernel.Bar.MCFunctions
