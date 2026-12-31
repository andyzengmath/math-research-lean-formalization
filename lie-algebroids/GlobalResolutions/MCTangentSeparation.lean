module

public import Mathlib.Analysis.LocallyConvex.SeparatingDual
public import Mathlib.Geometry.Manifold.BumpFunction
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.ContMDiffMap
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

@[expose] public section

/-!
# Testing tangent vectors by global smooth functions

A bump equal to one near the point extends a linear function in the
extended chart to a global smooth function with the prescribed differential.
-/

open scoped ContDiff Manifold Topology

noncomputable section

namespace GlobalResolutions.Kernel.Bar.MCFunctions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

/-- A linear functional on a tangent space is the differential of a global smooth function. -/
theorem exists_mfderiv_eq (x : M) (ℓ : TangentSpace I x →L[ℝ] ℝ) :
    ∃ f : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯, mfderiv I 𝓘(ℝ, ℝ) f x = ℓ := by
  obtain ⟨b⟩ := (inferInstance : Nonempty (SmoothBumpFunction I x))
  let L : E →L[ℝ] ℝ := ℓ
  let g := L ∘ extChartAt I x
  have hg : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ g (chartAt H x).source :=
    L.contDiff.contMDiff.comp_contMDiffOn contMDiffOn_extChartAt
  refine ⟨⟨_, b.contMDiff_smul hg⟩, ?_⟩
  have h : (fun y => b y • g y) =ᶠ[𝓝 x] g := by
    filter_upwards [b.eventuallyEq_one] with y hy
    rw [hy, Pi.one_apply, one_smul]
  change mfderiv I 𝓘(ℝ, ℝ) (fun y => b y • g y) x = ℓ
  rw [h.mfderiv_eq]
  change mfderiv I 𝓘(ℝ, ℝ) (L ∘ extChartAt I x) x = ℓ
  rw [mfderiv_comp x L.mdifferentiableAt
      (mdifferentiableAt_extChartAt (I := I) (mem_chart_source H x)),
    L.mfderiv_eq, mfderiv_extChartAt_self]
  rfl

/-- Global smooth functions distinguish tangent vectors at a common base point. -/
theorem tangent_ext {x : M} {v w : TangentSpace I x}
    (h : ∀ f : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯,
      mfderiv I 𝓘(ℝ, ℝ) f x v = mfderiv I 𝓘(ℝ, ℝ) f x w) :
    v = w := by
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ) (V := E)).mpr
  intro ℓ
  obtain ⟨f, hf⟩ := exists_mfderiv_eq (I := I) x ℓ
  have e := h f
  rw [hf] at e
  exact e

end GlobalResolutions.Kernel.Bar.MCFunctions
