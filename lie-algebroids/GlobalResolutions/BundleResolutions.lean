module

public import GlobalResolutions.CohesiveInvariance
public import GlobalResolutions.GeometricResolutions
public import GlobalResolutions.IntegrationInvariance
public import GlobalResolutions.SingularFoliations

/-!
# Global sections of bundle resolutions

Let `𝓕` be a singular foliation on a manifold `M`, and let `⋯ → W 1 → W 0` be a complex of vector
bundles over `M` whose sheaves of smooth sections form a resolution
`⋯ → 𝓦 1 → 𝓦 0 → 𝓕 → 0` of the sheaf `𝓕`. This file proves Lemma 10.1 and the first two sentences
of Corollary 10.2 of the paper: the global sections `⋯ → Γ(W 1) → Γ(W 0) → Γ(M, 𝓕) → 0` form a
resolution of the module `Γ(M, 𝓕)` by finitely generated projective modules over the algebra of
smooth functions. Hence `Γ(M, 𝓕)` has a geometric resolution, and the geometric resolutions are
unique in the coherent sense. The file also contains the statements of Corollary 10.2 on cohesive
modules and on representations up to homotopy: each morphism between two geometric resolutions of
`Γ(M, 𝓕)` gives a quasi-equivalence of the dg categories of cohesive modules, and its full smooth
integration gives quasi-equivalences of the dg categories of representations up to homotopy. The
other statements of Corollary 10.2, on the diagram of the full smooth integrations and on the
integration of coefficients, are not proved here.

In the paper the maps `𝓦 (j + 1) → 𝓦 j` and `𝓦 0 → 𝓕` are maps of sheaves of `C^∞`-modules. Here
they are given by smooth bundle maps `W (j + 1) → W j` and `ρ : W 0 → TM`. This is no restriction by
`exists_isBundleResolution`. The complex can have infinite length. The complexes of length `N` of
the paper are those with `W j = 0` for `j > N`. The rank of each bundle is constant. If `M` has
several components, the paper also admits ranks which depend on the component.

The paper assumes that `M` is compact or that the bundles are pulled back from a compact manifold.
This is used only for the statement that each of the bundles is a direct summand of a trivial bundle
of finite rank. The statement holds for each vector bundle of constant finite rank over a
finite-dimensional `σ`-compact Hausdorff manifold (`exists_dual_frame`), and so the hypothesis is
not needed. By `sigmaCompactSpace_of_secondCountable` a second countable manifold is `σ`-compact.
The manifold can have a boundary and corners. On a manifold without boundary every derivation of the
smooth functions is the derivation along a vector field, by `vectorFieldEquiv`.

## Main definitions

* `IsBundleResolution`: the resolutions of a singular foliation by vector bundles.
* `IsBundleResolution.sectionComplex`: the complex of the global sections as a dg module.

## Main results

* `exists_isBundleResolution`: a resolution of `𝓕` by sheaves of sections of vector bundles is given
  by smooth bundle maps.
* `IsBundleResolution.finite_projective_resolution`: Lemma 10.1, for smooth bundle maps.
* `finite_projective_resolution_of_isSheafMap`: Lemma 10.1, for maps of sheaves as in the paper.
* `IsBundleResolution.range_anchorDerivation`, `IsBundleResolution.exact_anchorDerivation`: the same
  resolution for `Γ(M, 𝓕)` as a module `𝔣` of derivations.
* `IsBundleResolution.mem_derivations_iff`: `𝔣` consists of the derivations which are locally of the
  form `ρ(e)`, for a smooth section `e` of `W 0`.
* `IsBundleResolution.isGeometricResolution`, `IsBundleResolution.exists_geometricResolution`:
  Lemma 3.11. Each `L∞`-algebroid structure on the complex of global sections with the given anchor
  is a geometric resolution of `𝔣`, and there is such a structure.
* `IsBundleResolution.coherent_geometric_resolutions`: the first two sentences of Corollary 10.2.
* `SingularFoliation.isQuasiEquivalence_cePull`: the statement of Corollary 10.2 on cohesive
  modules.
* `SingularFoliation.isQuasiEquivalence_pullback_integrationMap`: the statement of Corollary 10.2 on
  representations up to homotopy.
* `isBundleResolution_ofAnchor`: resolutions of the image of an anchor.
-/

@[expose] public section

noncomputable section

open Bundle CategoryTheory CategoryTheory.SimplicialCategory HolFol TopologicalSpace
open scoped ContDiff Manifold Topology

namespace GlobalResolutions

open Kernel.Bar.MCFunctions

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {W : ℕ → M → Type*} [∀ j x, AddCommGroup (W j x)] [∀ j x, Module ℝ (W j x)]
  [∀ j x, TopologicalSpace (W j x)]

/-- The sequence `⋯ → W 1 → W 0 → TM` of vector bundles and bundle maps `d j` and `ρ` is a
**resolution** of the singular foliation `𝓕`: the maps are smooth, and the sequence
`⋯ → 𝓦 1 → 𝓦 0 → 𝓕 → 0` of the sheaves of smooth sections is an exact sequence of sheaves of
`C^∞`-modules. The model fibre of `W j` is `F j`. In Lemma 10.1 of the paper the complex is finite,
and its maps are maps of sheaves of `C^∞`-modules. Such maps are given by smooth bundle maps, see
`exists_isBundleResolution`. -/
structure IsBundleResolution (𝓕 : SingularFoliation I M) (F : ℕ → Type*)
    [∀ j, NormedAddCommGroup (F j)] [∀ j, NormedSpace ℝ (F j)]
    [∀ j, TopologicalSpace (TotalSpace (F j) (W j))] [∀ j, FiberBundle (F j) (W j)]
    (d : ∀ j x, W (j + 1) x →ₗ[ℝ] W j x) (ρ : ∀ x, W 0 x →ₗ[ℝ] TangentSpace I x) : Prop where
  /-- The differentials are smooth bundle maps. -/
  smooth (j : ℕ) : IsSmoothBundleMap I (F (j + 1)) (F j) (d j)
  /-- The anchor is a smooth bundle map. -/
  smooth_anchor : IsSmoothBundleMap I (F 0) E ρ
  /-- Exactness at `𝓕`: the sections of `𝓕` are the vector fields which are locally images of
  smooth sections of `W 0` under the anchor. -/
  isSection_iff (U : Opens M) (X : ∀ x : M, TangentSpace I x) :
    𝓕.IsSection U X ↔ IsLocallyImage I (F 0) (sheafMap ρ) U X
  /-- Exactness at `𝓦 0`. -/
  exact_zero : IsSheafExact I (F 1) (F 0) (sheafMap (d 0)) (sheafMap ρ)
  /-- Exactness at the other terms. -/
  exact_succ (j : ℕ) :
    IsSheafExact I (F (j + 2)) (F (j + 1)) (sheafMap (d (j + 1))) (sheafMap (d j))

variable {F : ℕ → Type*} [∀ j, NormedAddCommGroup (F j)] [∀ j, NormedSpace ℝ (F j)]
  [∀ j, TopologicalSpace (TotalSpace (F j) (W j))] [∀ j, FiberBundle (F j) (W j)]
  [∀ j, VectorBundle ℝ (F j) (W j)] {d : ∀ j x, W (j + 1) x →ₗ[ℝ] W j x}
  {ρ : ∀ x, W 0 x →ₗ[ℝ] TangentSpace I x}

/-- Let the Lie brackets of the images of smooth sections under the anchor `ρ` be locally images of
smooth sections. If the sequence `⋯ → 𝓦 1 → 𝓦 0 → 𝔛` of sheaves is exact at the terms `𝓦 j`, then
the bundles are a resolution of the image of `ρ`. -/
theorem isBundleResolution_ofAnchor [FiniteDimensional ℝ (F 0)]
    [ContMDiffVectorBundle ∞ (F 0) (W 0) I] (smooth_anchor : IsSmoothBundleMap I (F 0) E ρ)
    (bracket : ∀ (U : Opens M) (s t : ∀ x, W 0 x), IsSmoothSection I (F 0) U s →
      IsSmoothSection I (F 0) U t → IsLocallyImage I (F 0) (sheafMap ρ) U
        (VectorField.mlieBracket I (fun x => ρ x (s x)) fun x => ρ x (t x)))
    (smooth : ∀ j, IsSmoothBundleMap I (F (j + 1)) (F j) (d j))
    (exact_zero : IsSheafExact I (F 1) (F 0) (sheafMap (d 0)) (sheafMap ρ))
    (exact_succ : ∀ j,
      IsSheafExact I (F (j + 2)) (F (j + 1)) (sheafMap (d (j + 1))) (sheafMap (d j))) :
    IsBundleResolution (.ofAnchor smooth_anchor bracket) F d ρ :=
  ⟨smooth, smooth_anchor, fun _ _ => Iff.rfl, exact_zero, exact_succ⟩

/-- **Resolutions by sheaves of sections.** Let `⋯ → 𝓦 1 → 𝓦 0 → 𝓕 → 0` be an exact sequence of
sheaves of `C^∞`-modules, with the maps `δ j : 𝓦 (j + 1) → 𝓦 j` and `ε : 𝓦 0 → 𝓕`. For a complex of
finite length this is the exact sequence in Lemma 10.1. Then the maps are given by smooth bundle
maps `d j` and `ρ`, and the bundles with these maps are a resolution of `𝓕`. -/
theorem exists_isBundleResolution [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M]
    [∀ j, FiniteDimensional ℝ (F j)] [∀ j, ContMDiffVectorBundle ∞ (F j) (W j) I]
    {𝓕 : SingularFoliation I M} {δ : ∀ j, Opens M → (∀ x, W (j + 1) x) → ∀ x, W j x}
    {ε : Opens M → (∀ x, W 0 x) → ∀ x : M, TangentSpace I x}
    (hδ : ∀ j, IsSheafMap I (F (j + 1)) (F j) (δ j)) (hε : IsSheafMap I (F 0) E ε)
    (isSection_iff : ∀ U X, 𝓕.IsSection U X ↔ IsLocallyImage I (F 0) ε U X)
    (exact_zero : IsSheafExact I (F 1) (F 0) (δ 0) ε)
    (exact_succ : ∀ j, IsSheafExact I (F (j + 2)) (F (j + 1)) (δ (j + 1)) (δ j)) :
    ∃ (d : ∀ j x, W (j + 1) x →ₗ[ℝ] W j x) (ρ : ∀ x, W 0 x →ₗ[ℝ] TangentSpace I x),
      IsBundleResolution 𝓕 F d ρ ∧
        (∀ j U s, IsSmoothSection I (F (j + 1)) U s → ∀ x ∈ U, δ j U s x = d j x (s x)) ∧
        ∀ U s, IsSmoothSection I (F 0) U s → ∀ x ∈ U, ε U s x = ρ x (s x) := by
  choose d smooth hd using fun j => (hδ j).existsUnique_eq.exists
  obtain ⟨ρ, smooth_anchor, hρ⟩ := hε.existsUnique_eq.exists
  exact ⟨d, ρ, ⟨smooth, smooth_anchor, fun U X => (isSection_iff U X).trans
    ⟨fun h => h.congr_map hρ, fun h => h.congr_map fun U s hs x hx => (hρ U s hs x hx).symm⟩,
    exact_zero.congr_map (hd 0) hρ, fun j => (exact_succ j).congr_map (hd (j + 1)) (hd j)⟩, hd, hρ⟩

namespace IsBundleResolution

variable {𝓕 : SingularFoliation I M} (h : IsBundleResolution 𝓕 F d ρ)

include h

/-- The composition of two successive maps of the complex `⋯ → Γ(W 1) → Γ(W 0)` is zero. -/
theorem sectionMap_sectionMap (j : ℕ) (e : Cₛ^∞⟮I; F (j + 2), W (j + 2)⟯) :
    sectionMap (h.smooth j) (sectionMap (h.smooth (j + 1)) e) = 0 :=
  ContMDiffSection.ext fun x =>
    (h.exact_succ j ⊤ _ (isSmoothSection_coe (sectionMap (h.smooth (j + 1)) e))).mpr
      (isLocallyImage_map (isSmoothSection_coe e)) x trivial

/-- The complex `⋯ → Γ(W 1) → Γ(W 0)` of the global sections, as a dg module over the smooth
functions. The module `Γ(W j)` has degree `-(j + 1)`. So this is the suspension of the complex with
`Γ(W j)` in homological degree `j`. In the paper the differential `∂` of a complex gives the
differential `-∂` of the suspension. This sign changes neither the kernels nor the images. -/
def sectionComplex :
    DGModule (Cdga.ofComm ℝ C^∞⟮I, M; ℝ⟯) (DirectSum ℕ fun j => Cₛ^∞⟮I; F j, W j⟯) :=
  DGModule.ofComplex (P := fun j => Cₛ^∞⟮I; F j, W j⟯) (fun j => sectionMap (h.smooth j))
    h.sectionMap_sectionMap

theorem sectionComplex_apply (e : DirectSum ℕ fun j => Cₛ^∞⟮I; F j, W j⟯) (j : ℕ) :
    h.sectionComplex.d e j = sectionMap (h.smooth j) (e (j + 1)) := rfl

/-- The complex of the global sections lies in negative degrees. -/
theorem sectionComplex_gr_eq_bot {i : ℤ} (hi : 0 ≤ i) : h.sectionComplex.gr i = ⊥ :=
  DGModule.ofComplex_gr_eq_bot (P := fun j => Cₛ^∞⟮I; F j, W j⟯) _ h.sectionMap_sectionMap hi

variable [FiniteDimensional ℝ E] [T2Space M]

/-- The module `𝔣 = Γ(M, 𝓕)` of derivations consists of the derivations of the smooth functions
which are locally of the form `ρ(e)`, for a smooth section `e` of `W 0`. -/
theorem mem_derivations_iff {D : Derivation ℝ C^∞⟮I, M; ℝ⟯ C^∞⟮I, M; ℝ⟯} :
    D ∈ 𝓕.derivations ↔ ∀ x₀ : M, ∃ e : Cₛ^∞⟮I; F 0, W 0⟯, ∀ᶠ x in 𝓝 x₀,
      ∀ f : C^∞⟮I, M; ℝ⟯, D f x = anchorDerivation h.smooth_anchor e f x := by
  refine 𝓕.mem_derivations_iff.trans ⟨fun H x₀ => ?_, fun H x₀ => ?_⟩
  · obtain ⟨U, mem, X, hX, value⟩ := H x₀
    obtain ⟨V, mem', le, t, ht, image⟩ := (h.isSection_iff U X).mp hX x₀ mem
    obtain ⟨e, he⟩ := exists_section_eventuallyEq V.isOpen ht mem'
    refine ⟨e, (he.and (V.isOpen.mem_nhds mem')).mono fun x hx f => ?_⟩
    rw [value x (le hx.2), ← image x hx.2, sheafMap_apply, ← hx.1]
    rfl
  · obtain ⟨e, he⟩ := H x₀
    obtain ⟨U, hU, open_U, mem⟩ := eventually_nhds_iff.mp he
    exact ⟨⟨U, open_U⟩, mem, fun x => ρ x (e x), (h.isSection_iff _ _).mpr
      (isLocallyImage_map (isSmoothSection_coe e)), fun x hx f => hU x hx f⟩

variable [SigmaCompactSpace M]

/-- The sequence of global sections is exact at `Γ(W (j + 1))`. -/
theorem exact_sectionMap (j : ℕ) :
    Function.Exact (sectionMap (h.smooth (j + 1))) (sectionMap (h.smooth j)) :=
  (h.exact_succ j).exact _ _

/-- The sequence of global sections is exact at `Γ(W 0)`. -/
theorem exact_sectionMap_anchor :
    Function.Exact (sectionMap (h.smooth 0)) (sectionMap h.smooth_anchor) :=
  h.exact_zero.exact _ _

/-- The sequence of global sections is exact at `Γ(M, 𝓕)`: the anchor maps `Γ(W 0)` onto
`Γ(M, 𝓕)`. -/
theorem range_sectionMap_anchor :
    LinearMap.range (sectionMap h.smooth_anchor) = 𝓕.vectorFields := by
  ext X
  rw [SingularFoliation.mem_vectorFields, h.isSection_iff]
  constructor
  · rintro ⟨e, rfl⟩
    exact isLocallyImage_map (isSmoothSection_coe e)
  · intro hX
    obtain ⟨e, he⟩ := hX.exists_section
    exact ⟨e, ContMDiffSection.ext he⟩

/-- The anchor maps `Γ(W 0)` onto the module `𝔣 = Γ(M, 𝓕)` of derivations. -/
theorem range_anchorDerivation :
    LinearMap.range (anchorDerivation h.smooth_anchor) = 𝓕.derivations := by
  rw [anchorDerivation_eq, LinearMap.range_comp, h.range_sectionMap_anchor,
    SingularFoliation.derivations]

/-- The sequence of global sections which ends in the module `𝔣 = Γ(M, 𝓕)` of derivations is exact
at `Γ(W 0)`. -/
theorem exact_anchorDerivation :
    Function.Exact (sectionMap (h.smooth 0)) (anchorDerivation h.smooth_anchor) := fun e =>
  (map_eq_zero_iff _ vectorFieldDerivation_injective).trans (h.exact_sectionMap_anchor e)

/-- **Global sections of bundle resolutions** (Lemma 10.1 of the paper). Let `M` be a
finite-dimensional `σ`-compact Hausdorff manifold and let `A` be the algebra of smooth functions on
`M`. Let `𝓕` be a singular foliation on `M`, and let `0 → 𝓦 N → ⋯ → 𝓦 0 → 𝓕 → 0` be an exact
sequence of sheaves of `C^∞`-modules, where `𝓦 j` is the sheaf of smooth sections of a vector bundle
`W j` of constant finite rank. In this theorem the maps are given by smooth bundle maps `d j` and
`ρ`, which is no restriction by `exists_isBundleResolution`, and `W j` is the zero bundle for
`j > N`. Then:

* the `A`-modules `Γ(W j)` are finitely generated and projective, and `Γ(W j) = 0` for `j > N`;
* the sequence `0 → Γ(W N) → ⋯ → Γ(W 0) → Γ(M, 𝓕) → 0` is exact;
* the anchor from `Γ(M, 𝓕)` to the derivations of `A` is injective.

Exactness at `Γ(W N)` means that the map which starts at `Γ(W N)` is injective, because
`Γ(W (N + 1)) = 0`. The paper assumes in addition that `M` is compact or that the bundles are pulled
back from a compact manifold. The theorem `finite_projective_resolution_of_isSheafMap` is the same
statement for maps of sheaves. -/
theorem finite_projective_resolution [∀ j, FiniteDimensional ℝ (F j)]
    [∀ j, ContMDiffVectorBundle ∞ (F j) (W j) I] {N : ℕ}
    (hN : ∀ j, N < j → ∀ x, Subsingleton (W j x)) :
    (∀ j, Module.Finite C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F j, W j⟯ ∧
        Module.Projective C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F j, W j⟯) ∧
      (∀ j, N < j → Subsingleton Cₛ^∞⟮I; F j, W j⟯) ∧
      (∀ j, Function.Exact (sectionMap (h.smooth (j + 1))) (sectionMap (h.smooth j))) ∧
      Function.Exact (sectionMap (h.smooth 0)) (sectionMap h.smooth_anchor) ∧
      LinearMap.range (sectionMap h.smooth_anchor) = 𝓕.vectorFields ∧
      Function.Injective 𝓕.anchor :=
  ⟨fun j => ⟨module_finite_sections I (F j) (W j), module_projective_sections I (F j) (W j)⟩,
    fun j hj => ⟨fun s t => ContMDiffSection.ext fun x => (hN j hj x).elim (s x) (t x)⟩,
    h.exact_sectionMap, h.exact_sectionMap_anchor, h.range_sectionMap_anchor, 𝓕.anchor_injective⟩

end IsBundleResolution

/-- **Global sections of bundle resolutions, for maps of sheaves** (Lemma 10.1 of the paper, without
the hypothesis of compactness). Let `M` be a finite-dimensional `σ`-compact Hausdorff manifold, and
let `𝓕` be a singular foliation on `M`. Let `0 → 𝓦 N → ⋯ → 𝓦 0 → 𝓕 → 0` be an exact sequence of
sheaves of `C^∞`-modules with the maps `δ j : 𝓦 (j + 1) → 𝓦 j` and `ε : 𝓦 0 → 𝓕`, where `𝓦 j` is the
sheaf of smooth sections of a vector bundle `W j` of constant finite rank, and `W j` is the zero
bundle for `j > N`. Then the modules `Γ(W j)` over the smooth functions are finitely generated and
projective, `Γ(W j) = 0` for `j > N`, the sequence `0 → Γ(W N) → ⋯ → Γ(W 0) → Γ(M, 𝓕) → 0` is exact,
and the anchor from `Γ(M, 𝓕)` to the derivations of the smooth functions is injective. -/
theorem finite_projective_resolution_of_isSheafMap [FiniteDimensional ℝ E] [T2Space M]
    [SigmaCompactSpace M] [∀ j, FiniteDimensional ℝ (F j)]
    [∀ j, ContMDiffVectorBundle ∞ (F j) (W j) I] {𝓕 : SingularFoliation I M}
    {δ : ∀ j, Opens M → (∀ x, W (j + 1) x) → ∀ x, W j x}
    {ε : Opens M → (∀ x, W 0 x) → ∀ x : M, TangentSpace I x}
    (hδ : ∀ j, IsSheafMap I (F (j + 1)) (F j) (δ j)) (hε : IsSheafMap I (F 0) E ε)
    (isSection_iff : ∀ U X, 𝓕.IsSection U X ↔ IsLocallyImage I (F 0) ε U X)
    (exact_zero : IsSheafExact I (F 1) (F 0) (δ 0) ε)
    (exact_succ : ∀ j, IsSheafExact I (F (j + 2)) (F (j + 1)) (δ (j + 1)) (δ j)) {N : ℕ}
    (hN : ∀ j, N < j → ∀ x, Subsingleton (W j x)) :
    (∀ j, Module.Finite C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F j, W j⟯ ∧
        Module.Projective C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F j, W j⟯) ∧
      (∀ j, N < j → Subsingleton Cₛ^∞⟮I; F j, W j⟯) ∧
      (∀ j, Function.Exact (hδ (j + 1)).globalSections (hδ j).globalSections) ∧
      Function.Exact (hδ 0).globalSections hε.globalSections ∧
      LinearMap.range hε.globalSections = 𝓕.vectorFields ∧
      Function.Injective 𝓕.anchor := by
  obtain ⟨d, ρ, h, hd, hρ⟩ := exists_isBundleResolution hδ hε isSection_iff exact_zero exact_succ
  simp only [fun j => (hδ j).globalSections_eq (h.smooth j) (hd j),
    hε.globalSections_eq h.smooth_anchor hρ]
  exact h.finite_projective_resolution hN

end General

/-! ### Geometric resolutions

The results on `L∞`-algebroids are stated for a ground field and an algebra in the same universe.
Therefore `M` and the fibres of the bundles are in `Type`, as are the real numbers. -/

section Geometric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] {F : ℕ → Type*}
  [∀ j, NormedAddCommGroup (F j)] [∀ j, NormedSpace ℝ (F j)] [∀ j, FiniteDimensional ℝ (F j)]
  {W : ℕ → M → Type} [∀ j x, AddCommGroup (W j x)] [∀ j x, Module ℝ (W j x)]
  [∀ j x, TopologicalSpace (W j x)] [∀ j, TopologicalSpace (TotalSpace (F j) (W j))]
  [∀ j, FiberBundle (F j) (W j)] [∀ j, VectorBundle ℝ (F j) (W j)]
  [∀ j, ContMDiffVectorBundle ∞ (F j) (W j) I] {𝓕 : SingularFoliation I M}
  {d : ∀ j x, W (j + 1) x →ₗ[ℝ] W j x} {ρ : ∀ x, W 0 x →ₗ[ℝ] TangentSpace I x}

namespace IsBundleResolution

/-- **The augmentation** (the first part of Lemma 3.11 of the paper). Let `s` be the structure of an
`L∞`-algebroid on the complex `⋯ → Γ(W 1) → Γ(W 0)` of the global sections of a bundle resolution of
`𝓕`. Let the unary bracket be the differential of the complex, and let the anchor be the given
anchor `ρ` on `Γ(W 0)` and zero on the other terms. Then the complex with this structure is a
geometric resolution of the module `𝔣 = Γ(M, 𝓕)` of derivations. -/
theorem isGeometricResolution (h : IsBundleResolution 𝓕 F d ρ)
    (s : LInfAlgebroid h.sectionComplex.toGrModule)
    (hs : ∀ e, s.q (GSym.ι _ e) = h.sectionComplex.d e)
    (anchor : ∀ e, s.anchor e = anchorDerivation h.smooth_anchor (e 0)) :
    IsGeometricResolution 𝓕.derivations ⟨_, h.sectionComplex, s, hs⟩ := by
  have _ (j : ℕ) := module_finite_sections I (F j) (W j)
  have _ (j : ℕ) := module_projective_sections I (F j) (W j)
  refine ⟨⟨inferInstanceAs (Module.Projective _ (DirectSum ℕ fun j => Cₛ^∞⟮I; F j, W j⟯)),
    fun i hi => h.sectionComplex_gr_eq_bot hi, ?_, fun e he he₀ => exists_complexD_eq
      h.exact_anchorDerivation h.exact_sectionMap he ((anchor e).symm.trans he₀)⟩,
    LInfAlgebroidCat.isDegreewiseFinite_ofComplex _ s hs⟩
  rw [← h.range_anchorDerivation]
  refine le_antisymm ?_ ?_
  · rintro _ ⟨e, rfl⟩
    exact ⟨e 0, (anchor e).symm⟩
  · rintro _ ⟨e, rfl⟩
    exact ⟨DirectSum.lof C^∞⟮I, M; ℝ⟯ ℕ (fun j => Cₛ^∞⟮I; F j, W j⟯) 0 e, (anchor _).trans
      (congrArg _ (DirectSum.lof_apply (M := fun j => Cₛ^∞⟮I; F j, W j⟯) _ 0 e))⟩

/-- **Existence of the structure** (the second part of Lemma 3.11 of the paper). The complex
`⋯ → Γ(W 1) → Γ(W 0)` of the global sections of a bundle resolution of `𝓕` has the structure of an
`L∞`-algebroid whose unary bracket is the differential and whose anchor is the given anchor `ρ` on
`Γ(W 0)` and zero on the other terms. With each such structure it is a geometric resolution of the
module `𝔣 = Γ(M, 𝓕)` of derivations, by `isGeometricResolution`. The paper assumes for this part
that the modules `Γ(W j)` are finitely generated and projective. This holds for all vector bundles
of constant finite rank over `M`, by `module_finite_sections` and `module_projective_sections`. -/
theorem exists_geometricResolution (h : IsBundleResolution 𝓕 F d ρ) :
    ∃ (s : LInfAlgebroid h.sectionComplex.toGrModule)
      (hs : ∀ e, s.q (GSym.ι _ e) = h.sectionComplex.d e),
      (∀ e, s.anchor e = anchorDerivation h.smooth_anchor (e 0)) ∧
        IsGeometricResolution 𝓕.derivations ⟨_, h.sectionComplex, s, hs⟩ := by
  have _ (j : ℕ) := module_projective_sections I (F j) (W j)
  obtain ⟨s, hs, anchor⟩ := exists_lInfAlgebroid_ofComplex (k := ℝ)
    (P := fun j => Cₛ^∞⟮I; F j, W j⟯) (d := fun j => sectionMap (h.smooth j))
    (by rw [h.range_anchorDerivation]; exact 𝓕.commutator_mem_derivations)
    h.exact_anchorDerivation h.exact_sectionMap
  exact ⟨s, hs, anchor, h.isGeometricResolution s hs anchor⟩

/-- **Existence and coherent uniqueness of geometric resolutions** (the first two sentences of
Corollary 10.2 of the paper). Let the singular foliation `𝓕` have a resolution by vector bundles,
and let `𝔣 = Γ(M, 𝓕)`. The simplicial category `𝓡_𝔣` of the geometric resolutions of `𝔣` is not
empty. Its mapping spaces are contractible Kan complexes and every morphism has a homotopy inverse.
Its homotopy-coherent nerve is a contractible Kan complex. The objects of `𝓡_𝔣` can have infinite
length. -/
theorem coherent_geometric_resolutions (h : IsBundleResolution 𝓕 F d ρ) :
    Nonempty (GeometricResolution 𝓕.derivations) ∧
      (∀ X Y : GeometricResolution 𝓕.derivations, ContractibleKan (sHom X Y)) ∧
      (∀ {X Y : GeometricResolution 𝓕.derivations} (f : X ⟶ Y), HasInverseEdges f) ∧
      ContractibleKan (SimplicialNerve (GeometricResolution 𝓕.derivations)) := by
  obtain ⟨s, hs, -, hX⟩ := h.exists_geometricResolution
  have : Nonempty (GeometricResolution 𝓕.derivations) := ⟨⟨_, hX⟩⟩
  have coherent := GlobalResolutions.coherent_geometric_resolutions (𝔣 := 𝓕.derivations)
  exact ⟨this, coherent.1, coherent.2.1, coherent.2.2.1⟩

end IsBundleResolution

end Geometric

/-- The case of the paper: `M` is a second countable Hausdorff manifold of dimension `m` without
boundary, and `𝓕` has a resolution by the sheaves of smooth sections of vector bundles `W j` of the
ranks `r j`, with the maps of sheaves `δ j` and `ε`. Then the homotopy-coherent nerve of the
category of the geometric resolutions of `Γ(M, 𝓕)` is a contractible Kan complex. -/
example {m : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Fin m → ℝ) M]
    [IsManifold 𝓘(ℝ, Fin m → ℝ) ∞ M] [T2Space M] [SecondCountableTopology M]
    {r : ℕ → ℕ} {W : ℕ → M → Type} [∀ j x, AddCommGroup (W j x)] [∀ j x, Module ℝ (W j x)]
    [∀ j x, TopologicalSpace (W j x)] [∀ j, TopologicalSpace (TotalSpace (Fin (r j) → ℝ) (W j))]
    [∀ j, FiberBundle (Fin (r j) → ℝ) (W j)] [∀ j, VectorBundle ℝ (Fin (r j) → ℝ) (W j)]
    [∀ j, ContMDiffVectorBundle ∞ (Fin (r j) → ℝ) (W j) 𝓘(ℝ, Fin m → ℝ)]
    {𝓕 : SingularFoliation 𝓘(ℝ, Fin m → ℝ) M}
    {δ : ∀ j, Opens M → (∀ x, W (j + 1) x) → ∀ x, W j x}
    {ε : Opens M → (∀ x, W 0 x) → ∀ x : M, TangentSpace 𝓘(ℝ, Fin m → ℝ) x}
    (hδ : ∀ j, IsSheafMap 𝓘(ℝ, Fin m → ℝ) (Fin (r (j + 1)) → ℝ) (Fin (r j) → ℝ) (δ j))
    (hε : IsSheafMap 𝓘(ℝ, Fin m → ℝ) (Fin (r 0) → ℝ) (Fin m → ℝ) ε)
    (isSection_iff : ∀ U X,
      𝓕.IsSection U X ↔ IsLocallyImage 𝓘(ℝ, Fin m → ℝ) (Fin (r 0) → ℝ) ε U X)
    (exact_zero : IsSheafExact 𝓘(ℝ, Fin m → ℝ) (Fin (r 1) → ℝ) (Fin (r 0) → ℝ) (δ 0) ε)
    (exact_succ : ∀ j, IsSheafExact 𝓘(ℝ, Fin m → ℝ) (Fin (r (j + 2)) → ℝ) (Fin (r (j + 1)) → ℝ)
      (δ (j + 1)) (δ j)) :
    ContractibleKan (SimplicialNerve (GeometricResolution 𝓕.derivations)) :=
  have := sigmaCompactSpace_of_secondCountable 𝓘(ℝ, Fin m → ℝ) M
  have ⟨_, _, h, _⟩ := exists_isBundleResolution (F := fun j => Fin (r j) → ℝ) hδ hε isSection_iff
    exact_zero exact_succ
  h.coherent_geometric_resolutions.2.2.2

/-! ### Cohesive modules and representations up to homotopy -/

section Coefficients

universe w

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {𝓕 : SingularFoliation I M}

/-- **Comparisons and cohesive modules** (the statement of Corollary 10.2 of the paper on cohesive
modules). Let `X` and `Y` be geometric resolutions of the module `𝔣 = Γ(M, 𝓕)`, and let `f` be a
morphism from `X` to `Y`. The extension of scalars `f^*` is a quasi-equivalence from the cohesive
modules over `Y` to the cohesive modules over `X`, and also from the regular cohesive modules over
`Y` to the regular cohesive modules over `X`. A cohesive module is regular if the cohomology of its
internal differential on the fibres has locally constant dimension on `M`. If `𝓕` has a resolution
by vector bundles, then there are geometric resolutions of `𝔣`, and there are morphisms between any
two of them, by `IsBundleResolution.coherent_geometric_resolutions`. -/
theorem SingularFoliation.isQuasiEquivalence_cePull {X Y : GeometricResolution 𝓕.derivations}
    (f : X ⟶ Y) :
    CohesiveModule.IsQuasiEquivalence (cePull f.hom) (cePull_isOver f.hom)
        (fun _ : CohesiveModuleOver.{w} Y.obj => True)
        (fun _ : CohesiveModuleOver.{w} X.obj => True) ∧
      CohesiveModule.IsQuasiEquivalence (cePull f.hom) (cePull_isOver f.hom)
        (fun V : CohesiveModuleOver.{w} Y.obj => IsRegular (fun x : M => ContMDiffMap.evalRingHom x)
          V.toGradedProjective
          (V.internal (isConnected_ceFunctions Y.obj.str Y.property.1.gr_eq_bot)))
        (fun V : CohesiveModuleOver.{w} X.obj => IsRegular (fun x : M => ContMDiffMap.evalRingHom x)
          V.toGradedProjective
          (V.internal (isConnected_ceFunctions X.obj.str X.property.1.gr_eq_bot))) :=
  have h := (isQuasiEquivalence_of_isResolution X.property.1 Y.property.1).2 f.hom
  ⟨h fun _ _ => True, h fun V δ => IsRegular _ V δ⟩

/-- **Comparisons and representations up to homotopy** (the statement of Corollary 10.2 of the paper
on representations). Let `X` and `Y` be geometric resolutions of the module `𝔣 = Γ(M, 𝓕)`, and let
`f` be a morphism from `X` to `Y`. The pull-back along the full smooth integration `Int(f)` is a
quasi-equivalence of dg categories

* from `Rep_sm^perf(Int(Y))` to `Rep_sm^perf(Int(X))`,
* from the regular representations in `Rep_sm^perf(Int(Y))` to those in `Rep_sm^perf(Int(X))`,
* from `Rep_sh^perf(Int(Y))` to `Rep_sh^perf(Int(X))`, and
* from the regular representations in `Rep_sh^perf(Int(Y))` to those in `Rep_sh^perf(Int(X))`.

The graded bundles have constant rank in each degree, see `GradedBundle`. This is Corollary 8.5 of
the paper for the module `𝔣`, see
`isQuasiEquivalence_pullback_integrationMap_of_isGeometricResolution`. -/
theorem SingularFoliation.isQuasiEquivalence_pullback_integrationMap
    {X Y : GeometricResolution 𝓕.derivations} (f : X ⟶ Y) :
    (SheafRep.pullbackFunctor.{0, w} (integrationMap f.hom).left).IsQuasiEquivalence ∧
    ((SheafRep.pullbackFunctor.{0, w} (integrationMap f.hom).left).restrict
      (P := SheafRep.IsRegular (integration_hasManifoldVertices Y.property.1.gr_eq_bot))
      (Q := SheafRep.IsRegular (integration_hasManifoldVertices X.property.1.gr_eq_bot))
        fun _ => SheafRep.IsRegular.pullback (integrationMap f.hom).left _ _).IsQuasiEquivalence ∧
    (RepSh.pullbackFunctor.{0, w} (integrationMap f.hom)).IsQuasiEquivalence ∧
    ((RepSh.pullbackFunctor.{0, w} (integrationMap f.hom)).restrict
      (P := RepSh.IsRegular (integration_hasManifoldVertices Y.property.1.gr_eq_bot))
      (Q := RepSh.IsRegular (integration_hasManifoldVertices X.property.1.gr_eq_bot))
        fun _ => RepSh.IsRegular.pullback (integrationMap f.hom) _ _).IsQuasiEquivalence :=
  isQuasiEquivalence_pullback_integrationMap_of_isGeometricResolution X.property Y.property f.hom

end Coefficients

end GlobalResolutions
