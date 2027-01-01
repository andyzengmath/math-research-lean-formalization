module

public import Resolution.Bundle.Exact
public import Resolution.Bundle.Projective
public import Resolution.Quadratic.Universal

/-!
# The exterior dg model over a vector bundle: universality

Let `W` be a smooth real vector bundle of finite rank over a finite-dimensional `σ`-compact
Hausdorff manifold, and let `B` be a smooth family of symmetric bilinear forms of corank at most one
on the fibres. The global exterior dg model of Proposition 9.3 is a resolution of the
quadratic-orbit foliation by projective modules over the smooth functions on the total space. So it
is a universal `L∞`-algebroid of this foliation.
-/

@[expose] public section

noncomputable section

open Bundle HolFol HolFol.GSym TopologicalSpace
open scoped ContDiff Manifold

namespace Resolution

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Type} [TopologicalSpace S]
  [ChartedSpace E S] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {W : S → Type}
  [∀ s, AddCommGroup (W s)] [∀ s, Module ℝ (W s)] [∀ s, TopologicalSpace (W s)]
  [TopologicalSpace (TotalSpace F W)] [FiberBundle F W] [VectorBundle ℝ F W]

/-- The smooth sections over the total space of the exterior powers of degree at least two form a
real vector space. -/
instance : Module ℝ (exteriorSections E F W) :=
  Module.compHom _ (algebraMap ℝ (TotalFunction E F W))

instance : IsScalarTower ℝ (TotalFunction E F W) (exteriorSections E F W) :=
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

variable [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F W 𝓘(ℝ, E)] [FiniteDimensional ℝ E]
  [T2Space S] [IsManifold 𝓘(ℝ, E) ∞ S] [SigmaCompactSpace S] {B : FibreForm E F W}
  {A : StrictDGLieAlgebroid ℝ (TotalFunction E F W) (exteriorSections E F W)}

/-- **Universality of the exterior dg model** (Proposition 9.3, over the total space of a vector
bundle `W`). Let the base be a finite-dimensional `σ`-compact Hausdorff manifold, and let the forms
on the fibres have corank at most one. Let `A` be the exterior dg model of `B`
(`existsUnique_isBundleModel`), and let `ℓ` be the `L∞`-algebroid that `A` defines after the shift
by one (`HolFol.DGLieAlgebroid.exists_isShift`). Let `𝓕` be the image of the anchor of `A`; it
consists of the derivations along the vertical vector fields in the quadratic-orbit foliation of `B`
(`IsBundleModel.mem_range_anchor`). Then:

* `ℓ` is a geometric resolution of `𝓕`: an `L∞`-algebroid on graded projective modules in negative
  degrees for which the complex with the anchor as augmentation is exact.
* Let `X` be an `L∞`-algebroid over the smooth functions on the total space on graded projective
  modules in negative degrees, of any rank and of any length, whose anchor takes values in the
  foliation. Then there is an `L∞`-morphism from `X` to `ℓ`. The simplicial set of these morphisms,
  whose `m`-simplices have coefficients in the polynomial forms on the `m`-simplex, is a
  contractible Kan complex. In particular any two `L∞`-morphisms from `X` to `ℓ` are homotopic. -/
theorem IsBundleModel.universal (hB : B.CorankLEOne) (h : IsBundleModel B A)
    {ℓ : LInfAlgebroid A.dgModule.shift.toGrModule} (hℓ : A.toDGLie.IsShift ℓ) :
    LInfAlgebroidCat.IsResolution ⟨_, A.dgModule.shift, ℓ, hℓ.q_eq_d⟩ (LinearMap.range A.anchor) ∧
      ∀ (X : LInfAlgebroidCat (Cdga.ofComm ℝ (TotalFunction E F W)))
        [Module.Projective (TotalFunction E F W) X.carrier], (∀ i, 0 ≤ i → X.dg.gr i = ⊥) →
        (∀ a, ∃ Y : ∀ x : TotalSpace F W, W x.proj, IsQuadraticField B Y ∧
          ∀ (r : TotalFunction E F W) (x : TotalSpace F W),
            X.str.anchor a r x = verticalDerivative r x (Y x)) →
        Nonempty (LInfHom X.str.toPreLInfAlgebroid ℓ.toPreLInfAlgebroid) ∧
          IsContractibleKan (mapSSet X.str_ι hℓ.q_eq_d) := by
  obtain ⟨r, universal⟩ := A.universal (h.exact hB) hℓ
  exact ⟨r, fun X _ neg hX ↦ universal X neg fun a ↦ h.mem_range_anchor.2 (hX a)⟩

end Resolution
