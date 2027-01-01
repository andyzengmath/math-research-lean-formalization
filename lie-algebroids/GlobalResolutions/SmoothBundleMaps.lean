module

public import GlobalResolutions.BundleCochains
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.Geometry.Manifold.VectorBundle.Pullback

/-!
# Smooth maps of vector bundles along maps to the base

Let `V` and `W` be graded vector bundles on `M`, let `U` be an open subset of some `ℝ^d`, and let
`y` and `z` be maps from `U` to `M`. A family of linear maps `a t : V_{y(t)} → W_{z(t)}` with the
parameter `t ∈ U` is a smooth map of vector bundles over `U` from `y^* V` to `z^* W` if its
components in the local trivializations of `V` and `W` depend smoothly on `t`. This is the condition
which occurs in the definition of smooth cochains with values in graded bundles. If `y` and `z` are
smooth, then the pull-backs `y^* V` and `z^* W` are smooth vector bundles on `U`, and the condition
means that `a` is a smooth section of the bundle of the linear maps from `y^* V` to `z^* W`.

## Main definitions

* `GradedBundle.IsSmoothFamily`: smooth families of linear maps between the fibres.

## Main results

* `GradedBundle.isSmoothFamily_iff_contMDiff`: the comparison with the smooth sections of the bundle
  of linear maps.
* `BundleCochain.isSmooth_iff_isSmoothFamily`: smooth cochains are the cochains whose values on
  smooth families of simplices are smooth maps of vector bundles.
-/

@[expose] public section

open Bundle CategoryTheory
open scoped ContDiff Manifold Simplicial

noncomputable section

namespace GlobalResolutions

open Raw (OpenChart)

universe u v

section Coordinates

variable {B B' : Type*} [TopologicalSpace B] [TopologicalSpace B'] {F₁ F₂ : Type*}
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
  {E₁ E₂ : B → Type*} [∀ x, AddCommGroup (E₁ x)] [∀ x, Module ℝ (E₁ x)]
  [∀ x, TopologicalSpace (E₁ x)] [∀ x, AddCommGroup (E₂ x)] [∀ x, Module ℝ (E₂ x)]
  [∀ x, TopologicalSpace (E₂ x)] [TopologicalSpace (TotalSpace F₁ E₁)]
  [TopologicalSpace (TotalSpace F₂ E₂)] [FiberBundle F₁ E₁] [FiberBundle F₂ E₂]
  [VectorBundle ℝ F₁ E₁] [VectorBundle ℝ F₂ E₂] {K : Type*} [FunLike K B' B]
  [ContinuousMapClass K B' B]

private theorem pullback_continuousLinearMapAt (y : K) {t₀ t : B'}
    (h : y t ∈ (trivializationAt F₁ E₁ (y t₀)).baseSet) (w : E₁ (y t)) :
    (trivializationAt F₁ (y *ᵖ E₁) t₀).continuousLinearMapAt ℝ t w =
      (trivializationAt F₁ E₁ (y t₀)).continuousLinearMapAt ℝ (y t) w := by
  have h' : t ∈ (trivializationAt F₁ (y *ᵖ E₁) t₀).baseSet := h
  exact (Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ h' w).trans
    (Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ h w).symm

private theorem pullback_symmL (y : K) {t₀ t : B'}
    (h : y t ∈ (trivializationAt F₁ E₁ (y t₀)).baseSet) (v : F₁) :
    (trivializationAt F₁ (y *ᵖ E₁) t₀).symmL ℝ t v =
      (trivializationAt F₁ E₁ (y t₀)).symmL ℝ (y t) v := by
  have h' : t ∈ (trivializationAt F₁ (y *ᵖ E₁) t₀).baseSet := h
  have e := (trivializationAt F₁ (y *ᵖ E₁) t₀).symmL_continuousLinearMapAt (R := ℝ) h'
    ((trivializationAt F₁ E₁ (y t₀)).symmL ℝ (y t) v)
  refine Eq.trans (congrArg _ ?_) e
  exact ((pullback_continuousLinearMapAt y h _).trans
    (Trivialization.continuousLinearMapAt_symmL _ h v)).symm

/-- The coordinates of a linear map between fibres of pull-back bundles are its coordinates as a
linear map between fibres of the given bundles. -/
private theorem pullback_inCoordinates (y z : K) {t₀ t : B'}
    (hy : y t ∈ (trivializationAt F₁ E₁ (y t₀)).baseSet)
    (hz : z t ∈ (trivializationAt F₂ E₂ (z t₀)).baseSet) (φ : E₁ (y t) →L[ℝ] E₂ (z t)) :
    ContinuousLinearMap.inCoordinates F₁ (y *ᵖ E₁) F₂ (z *ᵖ E₂) t₀ t t₀ t φ =
      ContinuousLinearMap.inCoordinates F₁ E₁ F₂ E₂ (y t₀) (y t) (z t₀) (z t) φ := by
  ext v
  exact (pullback_continuousLinearMapAt z hz _).trans
    (congrArg (fun w => (trivializationAt F₂ E₂ (z t₀)).continuousLinearMapAt ℝ (z t) (φ w))
      (pullback_symmL y hy v))

end Coordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

namespace GradedBundle

variable {V W : GradedBundle.{v} I M} {U : OpenChart}

/-- A family `a t : V_{y(t)} → W_{z(t)}` of linear maps, with parameters `t` in an open subset `U`
of some `ℝ^d`, is a smooth map of vector bundles over `U` from `y^* V` to `z^* W`. This means that
near each parameter `t₀` the components of `a t` depend smoothly on `t`, when they are written in
the trivializations of `V` at `y(t₀)` and of `W` at `z(t₀)`. The definition is used for smooth maps
`y` and `z`. Then it is the smoothness of a section of the bundle of linear maps, see
`isSmoothFamily_iff_contMDiff`. -/
def IsSmoothFamily {y z : U.domain → M} (a : ∀ t, V.Hom W (y t) (z t)) : Prop :=
  ∀ (t₀ : U.domain) (j : W.Index) (i : V.Index),
    ContMDiffAt 𝓘(ℝ, Fin U.dim → ℝ) 𝓘(ℝ, V.Model i →L[ℝ] W.Model j) ∞
      (fun t => ContinuousLinearMap.inCoordinates (V.Model i) (V.Fiber i) (W.Model j) (W.Fiber j)
        (y t₀) (y t) (z t₀) (z t) (a t j i)) t₀

theorem IsSmoothFamily.add {y z : U.domain → M} {a b : ∀ t, V.Hom W (y t) (z t)}
    (ha : IsSmoothFamily a) (hb : IsSmoothFamily b) : IsSmoothFamily fun t => a t + b t := by
  intro t₀ j i
  refine ((ha t₀ j i).add (hb t₀ j i)).congr_of_eventuallyEq (.of_forall fun t => ?_)
  simp [ContinuousLinearMap.inCoordinates]

theorem IsSmoothFamily.smul {y z : U.domain → M} {a : ∀ t, V.Hom W (y t) (z t)} (c : ℝ)
    (ha : IsSmoothFamily a) : IsSmoothFamily fun t => c • a t := by
  intro t₀ j i
  have hc : ContMDiffAt 𝓘(ℝ, Fin U.dim → ℝ) 𝓘(ℝ, ℝ) ∞ (fun _ : U.domain => c) t₀ :=
    contMDiffAt_const
  refine (hc.smul (ha t₀ j i)).congr_of_eventuallyEq (.of_forall fun t => ?_)
  simp [ContinuousLinearMap.inCoordinates]

theorem isSmoothFamily_zero {y z : U.domain → M} :
    IsSmoothFamily fun t => (0 : V.Hom W (y t) (z t)) := by
  intro t₀ j i
  refine contMDiffAt_const (c := (0 : V.Model i →L[ℝ] W.Model j)) |>.congr_of_eventuallyEq
    (.of_forall fun t => ?_)
  simp [ContinuousLinearMap.inCoordinates]

theorem IsSmoothFamily.read {y y' z z' : U.domain → M} {a : ∀ t, V.Hom W (y t) (z t)}
    (ha : IsSmoothFamily a) (hy : ∀ t, y t = y' t) (hz : ∀ t, z t = z' t) :
    IsSmoothFamily fun t => (a t).read (hy t) (hz t) := by
  obtain rfl : y = y' := funext hy
  obtain rfl : z = z' := funext hz
  exact ha

/-! The fibres of the pull-backs of the bundles of a graded bundle are the fibres of these bundles.
The following instances give them the structures of topological vector spaces. -/

instance {B' : Type*} (f : B' → M) (i : V.Index) (t : B') :
    AddCommGroup ((f *ᵖ (V.Fiber i)) t) :=
  inferInstanceAs (AddCommGroup (V.Fiber i (f t)))

instance {B' : Type*} (f : B' → M) (i : V.Index) (t : B') :
    IsTopologicalAddGroup ((f *ᵖ (V.Fiber i)) t) :=
  inferInstanceAs (IsTopologicalAddGroup (V.Fiber i (f t)))

instance {B' : Type*} (f : B' → M) (i : V.Index) (t : B') :
    ContinuousSMul ℝ ((f *ᵖ (V.Fiber i)) t) :=
  inferInstanceAs (ContinuousSMul ℝ (V.Fiber i (f t)))

/-- Let `y` and `z` be smooth maps from `U` to `M`. A family of linear maps
`a t : V_{y(t)} → W_{z(t)}` is a smooth map of vector bundles in the sense of `IsSmoothFamily` if
and only if its components are smooth sections of the vector bundles of the linear maps from
`y^* V_i` to `z^* W_j` on `U`. -/
theorem isSmoothFamily_iff_contMDiff (y z : C^∞⟮𝓘(ℝ, Fin U.dim → ℝ), U.domain; I, M⟯)
    (a : ∀ t, V.Hom W (y t) (z t)) : IsSmoothFamily a ↔ ∀ (j : W.Index) (i : V.Index),
      ContMDiff 𝓘(ℝ, Fin U.dim → ℝ)
        (𝓘(ℝ, Fin U.dim → ℝ).prod 𝓘(ℝ, V.Model i →L[ℝ] W.Model j)) ∞
        fun t => TotalSpace.mk' (V.Model i →L[ℝ] W.Model j)
          (E := fun t => (y *ᵖ (V.Fiber i)) t →L[ℝ] (z *ᵖ (W.Fiber j)) t) t (a t j i) := by
  have key (t₀ : U.domain) (j : W.Index) (i : V.Index) :
      ContMDiffAt 𝓘(ℝ, Fin U.dim → ℝ) 𝓘(ℝ, V.Model i →L[ℝ] W.Model j) ∞
        (fun t => ContinuousLinearMap.inCoordinates (V.Model i) (V.Fiber i) (W.Model j)
          (W.Fiber j) (y t₀) (y t) (z t₀) (z t) (a t j i)) t₀ ↔
      ContMDiffAt 𝓘(ℝ, Fin U.dim → ℝ)
        (𝓘(ℝ, Fin U.dim → ℝ).prod 𝓘(ℝ, V.Model i →L[ℝ] W.Model j)) ∞
        (fun t => TotalSpace.mk' (V.Model i →L[ℝ] W.Model j)
          (E := fun t => (y *ᵖ (V.Fiber i)) t →L[ℝ] (z *ᵖ (W.Fiber j)) t) t (a t j i)) t₀ := by
    refine Iff.trans ?_ (contMDiffAt_hom_bundle _).symm
    refine Iff.trans ?_ (and_iff_right contMDiffAt_id).symm
    refine Filter.EventuallyEq.contMDiffAt_iff ?_
    filter_upwards [y.contMDiff.continuous.continuousAt.eventually_mem
        ((trivializationAt (V.Model i) (V.Fiber i) (y t₀)).open_baseSet.mem_nhds
          (FiberBundle.mem_baseSet_trivializationAt' (y t₀))),
      z.contMDiff.continuous.continuousAt.eventually_mem
        ((trivializationAt (W.Model j) (W.Fiber j) (z t₀)).open_baseSet.mem_nhds
          (FiberBundle.mem_baseSet_trivializationAt' (z t₀)))] with t h h'
    exact (pullback_inCoordinates y z h h' (a t j i)).symm
  exact ⟨fun h j i t => (key t j i).mp (h t j i), fun h t j i => (key t j i).mpr (h j i t)⟩

end GradedBundle

/-- A cochain is smooth if and only if its values on each smooth family of simplices form a smooth
map of vector bundles. -/
theorem BundleCochain.isSmooth_iff_isSmoothFamily {S : SmoothSimplicialSet.{u} I M}
    {V W : GradedBundle.{v} I M} {α : BundleCochain S V W} :
    α.IsSmooth ↔ ∀ ⦃U : OpenChart⦄ ⦃n : ℕ⦄ ⦃x : U.domain → S.space _⦋n⦌⦄, S.IsSmooth x →
      GradedBundle.IsSmoothFamily fun t => α.val n (x t) := Iff.rfl

end GlobalResolutions
