module

public import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent

@[expose] public section

/-!
# Evaluating the anchor on functions

The tangent map of a smooth function gives a smooth scalar on the
tangent bundle. Pulling it back along the anchor gives the fiber-linear
function representing the degree-one CE differential.
-/

open Bundle
open scoped ContDiff Manifold

noncomputable section

namespace GlobalResolutions.Kernel.Bar.MCFunctions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H N]

/-- Pair a differential with the vector in the tangent bundle. -/
def tangentEval (f : C^∞⟮I, N; 𝓘(ℝ, ℝ), ℝ⟯) (u : TangentBundle I N) : ℝ :=
  mfderiv I 𝓘(ℝ, ℝ) f u.proj u.snd

theorem contMDiff_tangentEval [IsManifold I 1 N] (f : C^∞⟮I, N; 𝓘(ℝ, ℝ), ℝ⟯) :
    ContMDiff I.tangent 𝓘(ℝ, ℝ) ∞ (tangentEval f) := by
  have h := f.contMDiff.contMDiff_tangentMap (m := ∞) (by simp)
  exact (contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ, ℝ)).comp h

variable {A : N → Type*} [∀ y, AddCommMonoid (A y)] [∀ y, Module ℝ (A y)]

/-- The action of the anchor on base functions, linear in each fiber. -/
def anchorFunction (ρ : ∀ y, A y →ₗ[ℝ] TangentSpace I y) :
    C^∞⟮I, N; 𝓘(ℝ, ℝ), ℝ⟯ →ₗ[ℝ] ∀ y, A y →ₗ[ℝ] ℝ where
  toFun f y := (mfderiv I 𝓘(ℝ, ℝ) f y).toLinearMap.comp (ρ y)
  map_add' f g := by
    ext y v
    exact DFunLike.congr_fun (mfderiv_add
      ((f.contMDiff y).mdifferentiableAt (by simp))
      ((g.contMDiff y).mdifferentiableAt (by simp))) (ρ y v)
  map_smul' r f := by
    ext y v
    exact DFunLike.congr_fun (const_smul_mfderiv
      ((f.contMDiff y).mdifferentiableAt (by simp)) r) (ρ y v)

theorem anchorFunction_apply (ρ : ∀ y, A y →ₗ[ℝ] TangentSpace I y)
    (f : C^∞⟮I, N; 𝓘(ℝ, ℝ), ℝ⟯) (y : N) (v : A y) :
    anchorFunction ρ f y v = mfderiv I 𝓘(ℝ, ℝ) f y (ρ y v) := rfl

theorem anchorFunction_mul (ρ : ∀ y, A y →ₗ[ℝ] TangentSpace I y)
    (f g : C^∞⟮I, N; 𝓘(ℝ, ℝ), ℝ⟯) (y : N) (v : A y) :
    anchorFunction ρ (f * g) y v =
      f y * anchorFunction ρ g y v + g y * anchorFunction ρ f y v := by
  have hf := ((f.contMDiff y).mdifferentiableAt (by simp)).hasMFDerivAt
  have hg := ((g.contMDiff y).mdifferentiableAt (by simp)).hasMFDerivAt
  exact DFunLike.congr_fun (hf.mul hg).mfderiv (ρ y v)

/-- The fiberwise anchor as a map of total spaces over the identity on the base. -/
def anchorBundleMap (F : Type*) (ρ : ∀ y, A y →ₗ[ℝ] TangentSpace I y)
    (z : TotalSpace F A) : TangentBundle I N :=
  ⟨z.proj, ρ z.proj z.snd⟩

variable [IsManifold I 1 N] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace (TotalSpace F A)] [∀ y, TopologicalSpace (A y)] [FiberBundle F A]
    {ρ : ∀ y, A y →ₗ[ℝ] TangentSpace I y}

theorem contMDiff_anchorFunction
    (hρ : ContMDiff (I.prod 𝓘(ℝ, F)) I.tangent ∞ (anchorBundleMap F ρ))
    (f : C^∞⟮I, N; 𝓘(ℝ, ℝ), ℝ⟯) :
    ContMDiff (I.prod 𝓘(ℝ, F)) 𝓘(ℝ, ℝ) ∞
      (fun z : TotalSpace F A => anchorFunction ρ f z.proj z.snd) :=
  (contMDiff_tangentEval f).comp hρ

theorem contMDiffOn_anchorFunction_apply
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ G K}
    {S : Type*} [TopologicalSpace S] [ChartedSpace K S]
    {a : S → TotalSpace F A} {W : Set S}
    (hρ : ContMDiff (I.prod 𝓘(ℝ, F)) I.tangent ∞ (anchorBundleMap F ρ))
    (f : C^∞⟮I, N; 𝓘(ℝ, ℝ), ℝ⟯) (ha : ContMDiffOn J (I.prod 𝓘(ℝ, F)) ∞ a W) :
    ContMDiffOn J 𝓘(ℝ, ℝ) ∞
      (fun x => anchorFunction ρ f (a x).proj (a x).snd) W :=
  (contMDiff_anchorFunction hρ f).comp_contMDiffOn ha

end GlobalResolutions.Kernel.Bar.MCFunctions
