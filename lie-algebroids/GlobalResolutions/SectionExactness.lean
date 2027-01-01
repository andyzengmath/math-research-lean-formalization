module

public import GlobalResolutions.BundleSections
public import Mathlib.Algebra.Exact.Basic
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Exact sequences of sheaves of sections

Let `W₂`, `W₁` and `W₀` be smooth real vector bundles over a finite-dimensional `σ`-compact
Hausdorff manifold `M`, with sheaves of smooth sections `𝓦₂`, `𝓦₁` and `𝓦₀`. The manifold can have a
boundary and corners. If the fibres of `W₂` and `W₁` have finite dimension, then the maps of sheaves
of `C^∞`-modules `𝓦₂ → 𝓦₁ → 𝓦₀` are given by smooth bundle maps `φ : W₂ → W₁` and `ψ : W₁ → W₀` over
`M`. A sequence of sheaves which is given by smooth bundle maps is exact if and only if the sequence
of the modules of global sections is exact. The reason is that there are partitions of unity.

A section over an open set `U` is given by a family of vectors `s x ∈ W_x`, for all points `x` of
`M`, of which only the values at the points of `U` are used.

## Main definitions

* `IsSmoothSection`: the smooth sections over an open set.
* `IsSheafMap`: the maps of sheaves of `C^∞`-modules between sheaves of smooth sections.
* `IsLocallyImage`, `IsSheafExact`: the sections of the image sheaf of a map of sheaves, and
  exactness of a sequence of sheaves.
* `IsSmoothBundleMap`: the families of linear maps of the fibres which are smooth maps of the total
  spaces.
* `sheafMap`, `sectionMap`: the map of sheaves and the linear map of the modules of global sections
  which are given by a bundle map.
* `IsSheafMap.globalSections`: the linear map of the modules of global sections which is given by a
  map of sheaves.

## Main results

* `isSheafExact_iff_stalks`: a sequence of sheaves is exact if and only if the sequence of the
  stalks is exact at each point.
* `existsUnique_sectionMap_eq`, `IsSheafMap.existsUnique_eq`: the linear maps between the modules of
  global sections and the maps between the sheaves of sections are given by smooth bundle maps.
* `IsLocallyImage.exists_section`: a section which is locally in the image of smooth sections is the
  image of a global smooth section.
* `isSheafExact_iff_exact`: a sequence is exact on the sheaves of sections if and only if it is
  exact on the modules of global sections.
-/

@[expose] public section

noncomputable section

open Bundle TopologicalSpace
open scoped ContDiff Manifold Topology

namespace GlobalResolutions

open Kernel.Bar.MCFunctions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

section Sections

variable (I) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] {W : M → Type*}
  [∀ x, TopologicalSpace (W x)] [TopologicalSpace (TotalSpace F W)] [FiberBundle F W]

/-- The vectors `s x`, for the points `x` of the open set `U`, form a smooth section over `U`. The
values of `s` outside `U` are not relevant. -/
def IsSmoothSection (U : Opens M) (s : ∀ x, W x) : Prop :=
  ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞ (fun x => TotalSpace.mk' F x (s x)) U

variable {I F} {U V : Opens M} {s t : ∀ x, W x}

theorem IsSmoothSection.mono (hs : IsSmoothSection I F U s) (h : V ≤ U) : IsSmoothSection I F V s :=
  ContMDiffOn.mono hs h

theorem IsSmoothSection.congr (hs : IsSmoothSection I F U s) (h : ∀ x ∈ U, s x = t x) :
    IsSmoothSection I F U t :=
  ContMDiffOn.congr hs fun x hx => congrArg (TotalSpace.mk' F x) (h x hx).symm

theorem isSmoothSection_coe (s : Cₛ^∞⟮I; F, W⟯) : IsSmoothSection I F U s :=
  s.contMDiff.contMDiffOn

/-- A family of vectors which is a smooth section near each point is a smooth section. -/
theorem IsSmoothSection.of_forall_exists
    (h : ∀ x ∈ U, ∃ V : Opens M, x ∈ V ∧ IsSmoothSection I F V s) : IsSmoothSection I F U s := by
  intro x hx
  obtain ⟨V, mem, hV⟩ := h x hx
  exact (hV.contMDiffAt (V.isOpen.mem_nhds mem)).contMDiffWithinAt

variable [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [VectorBundle ℝ F W]

theorem isSmoothSection_zero : IsSmoothSection I F U fun x => (0 : W x) :=
  (Bundle.contMDiff_zeroSection ℝ W).contMDiffOn

theorem IsSmoothSection.add (hs : IsSmoothSection I F U s) (ht : IsSmoothSection I F U t) :
    IsSmoothSection I F U fun x => s x + t x :=
  ContMDiffOn.add_section hs ht

theorem IsSmoothSection.smul {f : M → ℝ} (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U)
    (hs : IsSmoothSection I F U s) : IsSmoothSection I F U fun x => f x • s x :=
  ContMDiffOn.smul_section hf hs

end Sections

section SheafMap

variable {F F' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F']
  [NormedSpace ℝ F'] {W W' W'' : M → Type*} [∀ x, TopologicalSpace (W x)]
  [TopologicalSpace (TotalSpace F W)] [FiberBundle F W]

variable (I F) in
/-- Let `T U`, for the open sets `U` of `M`, be maps from the smooth sections of `W` over `U` to the
sections of `W'` over `U`. The vectors `s x`, for the points `x` of the open set `U`, form a section
over `U` of the image sheaf of `T`: near each point of `U` they are the image of a smooth section
of `W`. -/
def IsLocallyImage (T : Opens M → (∀ x, W x) → ∀ x, W' x) (U : Opens M) (s : ∀ x, W' x) : Prop :=
  ∀ x ∈ U, ∃ V : Opens M, x ∈ V ∧ V ≤ U ∧
    ∃ t : ∀ y, W y, IsSmoothSection I F V t ∧ ∀ y ∈ V, T V t y = s y

variable {T T' : Opens M → (∀ x, W x) → ∀ x, W' x} {U : Opens M} {s s' : ∀ x, W' x}

theorem isLocallyImage_map {t : ∀ x, W x} (ht : IsSmoothSection I F U t) :
    IsLocallyImage I F T U (T U t) :=
  fun _ hx => ⟨U, hx, le_rfl, t, ht, fun _ _ => rfl⟩

theorem IsLocallyImage.congr (h : IsLocallyImage I F T U s) (eq : ∀ x ∈ U, s x = s' x) :
    IsLocallyImage I F T U s' := fun x hx =>
  have ⟨V, mem, le, t, ht, value⟩ := h x hx
  ⟨V, mem, le, t, ht, fun y hy => (value y hy).trans (eq y (le hy))⟩

/-- The image sheaf depends only on the values on smooth sections. -/
theorem IsLocallyImage.congr_map (h : IsLocallyImage I F T U s)
    (eq : ∀ V t, IsSmoothSection I F V t → ∀ x ∈ V, T V t x = T' V t x) :
    IsLocallyImage I F T' U s := fun x hx =>
  have ⟨V, mem, le, t, ht, value⟩ := h x hx
  ⟨V, mem, le, t, ht, fun y hy => (eq V t ht y hy).symm.trans (value y hy)⟩

/-- A family of vectors which is near each point a section of the image sheaf is a section of the
image sheaf. -/
theorem IsLocallyImage.of_forall_exists
    (h : ∀ x ∈ U, ∃ V : Opens M, x ∈ V ∧ V ≤ U ∧ IsLocallyImage I F T V s) :
    IsLocallyImage I F T U s := fun x hx =>
  have ⟨_, mem, le, hV⟩ := h x hx
  have ⟨V', mem', le', h'⟩ := hV x mem
  ⟨V', mem', le'.trans le, h'⟩

variable [∀ x, TopologicalSpace (W' x)] [TopologicalSpace (TotalSpace F' W')] [FiberBundle F' W']

variable (I F F') in
/-- The sequence `𝓦 → 𝓦' → 𝓦''` of maps `T` and `R` between sheaves of smooth sections is exact: the
smooth sections of `W'` over an open set which are mapped to zero by `R` are those which are locally
images of smooth sections of `W` under `T`. For maps of sheaves this means that the sequence of the
stalks is exact at each point of `M`, see `isSheafExact_iff_stalks`. -/
def IsSheafExact [∀ x, Zero (W'' x)] (T : Opens M → (∀ x, W x) → ∀ x, W' x)
    (R : Opens M → (∀ x, W' x) → ∀ x, W'' x) : Prop :=
  ∀ (U : Opens M) (s : ∀ x, W' x), IsSmoothSection I F' U s →
    ((∀ x ∈ U, R U s x = 0) ↔ IsLocallyImage I F T U s)

/-- Exactness depends only on the values on smooth sections. -/
theorem IsSheafExact.congr_map [∀ x, Zero (W'' x)] {R R' : Opens M → (∀ x, W' x) → ∀ x, W'' x}
    (h : IsSheafExact I F F' T R)
    (eq : ∀ U s, IsSmoothSection I F U s → ∀ x ∈ U, T U s x = T' U s x)
    (eq' : ∀ U s, IsSmoothSection I F' U s → ∀ x ∈ U, R U s x = R' U s x) :
    IsSheafExact I F F' T' R' := fun U s hs =>
  (forall₂_congr fun x hx => by rw [eq' U s hs x hx]).trans ((h U s hs).trans
    ⟨fun image => image.congr_map eq, fun image => image.congr_map fun V t ht x hx =>
      (eq V t ht x hx).symm⟩)

variable [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, AddCommGroup (W' x)]
  [∀ x, Module ℝ (W' x)]

variable (I F F') in
/-- The maps `T U`, for the open sets `U` of `M`, form a **map of sheaves of `C^∞`-modules** from
the smooth sections of `W` to the smooth sections of `W'`. The values of `T U s` outside `U` are not
relevant, and nothing is required of `T U s` if `s` is not a smooth section over `U`. -/
structure IsSheafMap (T : Opens M → (∀ x, W x) → ∀ x, W' x) : Prop where
  /-- The image of a smooth section over `U` is a smooth section over `U`. -/
  smooth {U : Opens M} {s : ∀ x, W x} : IsSmoothSection I F U s → IsSmoothSection I F' U (T U s)
  /-- The maps commute with restriction: if the section `t` over `V` is the restriction of the
  section `s` over `U`, then the image of `t` is the restriction of the image of `s`. -/
  restrict {U V : Opens M} {s t : ∀ x, W x} : IsSmoothSection I F U s → V ≤ U →
    (∀ x ∈ V, s x = t x) → ∀ x ∈ V, T U s x = T V t x
  /-- The maps are additive. -/
  map_add {U : Opens M} {s t : ∀ x, W x} : IsSmoothSection I F U s → IsSmoothSection I F U t →
    ∀ x ∈ U, T U (fun y => s y + t y) x = T U s x + T U t x
  /-- The map `T U` is linear over the smooth functions on `U`. -/
  map_smul {U : Opens M} {f : M → ℝ} {s : ∀ x, W x} : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U →
    IsSmoothSection I F U s → ∀ x ∈ U, T U (fun y => f y • s y) x = f x • T U s x

/-- **Exactness on stalks.** A sequence `𝓦 → 𝓦' → 𝓦''` of maps of sheaves is exact if and only if
the sequence of the stalks is exact at each point `x` of `M`. An element of a stalk at `x` is given
by a smooth section over an open neighbourhood of `x`, and two such sections give the same element
if they agree near `x`. -/
theorem isSheafExact_iff_stalks {F'' : Type*} [NormedAddCommGroup F''] [NormedSpace ℝ F'']
    [∀ x, AddCommGroup (W'' x)] [∀ x, Module ℝ (W'' x)] [∀ x, TopologicalSpace (W'' x)]
    [TopologicalSpace (TotalSpace F'' W'')] [FiberBundle F'' W'']
    {R : Opens M → (∀ x, W' x) → ∀ x, W'' x} (hT : IsSheafMap I F F' T)
    (hR : IsSheafMap I F' F'' R) :
    IsSheafExact I F F' T R ↔ ∀ (x : M) (U : Opens M) (s : ∀ y, W' y), x ∈ U →
      IsSmoothSection I F' U s → ((∀ᶠ y in 𝓝 x, R U s y = 0) ↔
        ∃ V : Opens M, x ∈ V ∧ ∃ t : ∀ y, W y, IsSmoothSection I F V t ∧
          ∀ᶠ y in 𝓝 x, T V t y = s y) := by
  refine ⟨fun h x U s hx hs => ⟨fun zero => ?_, ?_⟩, fun h U s hs =>
    ⟨fun zero x hx => ?_, fun image x hx => ?_⟩⟩
  · obtain ⟨O, hO, open_O, mem⟩ := eventually_nhds_iff.mp zero
    obtain ⟨V, hV, -, t, ht, eq⟩ := (h (⟨O, open_O⟩ ⊓ U) s (hs.mono inf_le_right)).mp
      (fun y hy => (hR.restrict hs inf_le_right (fun _ _ => rfl) y hy).symm.trans (hO y hy.1))
      x ⟨mem, hx⟩
    exact ⟨V, hV, t, ht, Filter.mem_of_superset (V.isOpen.mem_nhds hV) eq⟩
  · rintro ⟨V, hV, t, ht, eq⟩
    obtain ⟨O, hO, open_O, mem⟩ := eventually_nhds_iff.mp eq
    let V' : Opens M := ⟨O, open_O⟩ ⊓ (V ⊓ U)
    have le : V' ≤ V := inf_le_right.trans inf_le_left
    have le' : V' ≤ U := inf_le_right.trans inf_le_right
    have zero := (h V' s (hs.mono le')).mpr ((isLocallyImage_map (ht.mono le)).congr fun y hy =>
      (hT.restrict ht le (fun _ _ => rfl) y hy).symm.trans (hO y hy.1))
    exact Filter.mem_of_superset (V'.isOpen.mem_nhds ⟨mem, hV, hx⟩) fun y hy =>
      (hR.restrict hs le' (fun _ _ => rfl) y hy).trans (zero y hy)
  · obtain ⟨V, hV, t, ht, eq⟩ := (h x U s hx hs).mp
      (Filter.mem_of_superset (U.isOpen.mem_nhds hx) zero)
    obtain ⟨O, hO, open_O, mem⟩ := eventually_nhds_iff.mp eq
    have le : ⟨O, open_O⟩ ⊓ (V ⊓ U) ≤ V := inf_le_right.trans inf_le_left
    exact ⟨⟨O, open_O⟩ ⊓ (V ⊓ U), ⟨mem, hV, hx⟩, inf_le_right.trans inf_le_right, t, ht.mono le,
      fun y hy => (hT.restrict ht le (fun _ _ => rfl) y hy).symm.trans (hO y hy.1)⟩
  · obtain ⟨V, hV, -, t, ht, eq⟩ := image x hx
    exact ((h x U s hx hs).mpr
      ⟨V, hV, t, ht, Filter.mem_of_superset (V.isOpen.mem_nhds hV) eq⟩).self_of_nhds

end SheafMap

section BundleMap

variable {W W' : M → Type*} [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)]
  [∀ x, AddCommGroup (W' x)] [∀ x, Module ℝ (W' x)] {φ : ∀ x, W x →ₗ[ℝ] W' x} {U V : Opens M}

/-- A family of linear maps of the fibres of two vector bundles over `M`, as a map of the total
spaces over the identity of `M`. If `W'` is the tangent bundle, this is
`Kernel.Bar.MCFunctions.anchorBundleMap`. -/
def bundleMap (F F' : Type*) (φ : ∀ x, W x →ₗ[ℝ] W' x) (z : TotalSpace F W) : TotalSpace F' W' :=
  ⟨z.proj, φ z.proj z.2⟩

/-- The maps `T U : Γ(U, 𝓦) → Γ(U, 𝓦')`, for the open sets `U`, which are given by a family of
linear maps of the fibres. -/
def sheafMap (φ : ∀ x, W x →ₗ[ℝ] W' x) (_ : Opens M) (s : ∀ x, W x) (x : M) : W' x := φ x (s x)

theorem sheafMap_apply (s : ∀ x, W x) (x : M) : sheafMap φ U s x = φ x (s x) := rfl

variable {F F' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F']
  [NormedSpace ℝ F'] [∀ x, TopologicalSpace (W x)] [TopologicalSpace (TotalSpace F W)]
  [FiberBundle F W] {s s' : ∀ x, W' x}

theorem IsLocallyImage.mono (h : IsLocallyImage I F (sheafMap φ) U s) (le : V ≤ U) :
    IsLocallyImage I F (sheafMap φ) V s := fun x hx =>
  have ⟨V', mem, _, t, ht, value⟩ := h x (le hx)
  ⟨V' ⊓ V, ⟨mem, hx⟩, inf_le_right, t, ht.mono inf_le_left, fun y hy => value y hy.1⟩

section Linear

variable [VectorBundle ℝ F W]

theorem isLocallyImage_zero : IsLocallyImage I F (sheafMap φ) U fun _ => 0 :=
  (isLocallyImage_map isSmoothSection_zero).congr fun x _ => map_zero (φ x)

theorem IsLocallyImage.add (h : IsLocallyImage I F (sheafMap φ) U s)
    (h' : IsLocallyImage I F (sheafMap φ) U s') :
    IsLocallyImage I F (sheafMap φ) U fun x => s x + s' x := fun x hx =>
  have ⟨V, mem, le, t, ht, value⟩ := h x hx
  have ⟨V', mem', _, t', ht', value'⟩ := h' x hx
  ⟨V ⊓ V', ⟨mem, mem'⟩, inf_le_left.trans le, fun y => t y + t' y,
    (ht.mono inf_le_left).add (ht'.mono inf_le_right), fun y hy =>
      (map_add (φ y) _ _).trans (congrArg₂ _ (value y hy.1) (value' y hy.2))⟩

theorem IsLocallyImage.smul {f : M → ℝ} (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U)
    (h : IsLocallyImage I F (sheafMap φ) U s) :
    IsLocallyImage I F (sheafMap φ) U fun x => f x • s x := fun x hx =>
  have ⟨V, mem, le, t, ht, value⟩ := h x hx
  ⟨V, mem, le, fun y => f y • t y, ht.smul (hf.mono le), fun y hy =>
    (map_smul (φ y) _ _).trans (congrArg _ (value y hy))⟩

end Linear

/-- Let `M` be a finite-dimensional `σ`-compact Hausdorff manifold. A section over `M` which is
locally in the image of the smooth sections of `W` is the image of a global smooth section of `W`:
the local sections are patched with a partition of unity. -/
theorem IsLocallyImage.exists_section [VectorBundle ℝ F W] [FiniteDimensional ℝ E]
    [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
    (h : IsLocallyImage I F (sheafMap φ) ⊤ s) : ∃ t : Cₛ^∞⟮I; F, W⟯, ∀ x, φ x (t x) = s x := by
  refine exists_contMDiffSection_forall_mem_convex_of_local (I := I) (n := ⊤) W
    (fun x => {w | φ x w = s x}) (fun x v hv w hw a b _ _ sum => ?_) fun x => ?_
  · change φ x (a • v + b • w) = s x
    rw [map_add, map_smul, map_smul, show φ x v = s x from hv, show φ x w = s x from hw,
      ← add_smul, sum, one_smul]
  · obtain ⟨V, hx, -, t, ht, eq⟩ := h x trivial
    exact ⟨V, V.isOpen.mem_nhds hx, t, ht, eq⟩

variable [∀ x, TopologicalSpace (W' x)] [TopologicalSpace (TotalSpace F' W')] [FiberBundle F' W']

variable (I F F') in
/-- The family `φ` of linear maps of the fibres is a smooth map of vector bundles: the map of the
total spaces is smooth. -/
def IsSmoothBundleMap (φ : ∀ x, W x →ₗ[ℝ] W' x) : Prop :=
  ContMDiff (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F')) ∞ (bundleMap F F' φ)

/-- The images of smooth sections under a smooth bundle map are smooth sections. -/
theorem IsSmoothSection.map (hφ : IsSmoothBundleMap I F F' φ) {t : ∀ x, W x}
    (ht : IsSmoothSection I F U t) : IsSmoothSection I F' U fun x => φ x (t x) :=
  ContMDiff.comp_contMDiffOn hφ ht

/-- The sections of the image of a smooth bundle map are smooth. -/
theorem IsLocallyImage.isSmoothSection (hφ : IsSmoothBundleMap I F F' φ)
    (h : IsLocallyImage I F (sheafMap φ) U s) : IsSmoothSection I F' U s :=
  .of_forall_exists fun x hx => by
    obtain ⟨V, mem, -, t, ht, eq⟩ := h x hx
    exact ⟨V, mem, (ht.map hφ).congr eq⟩

/-- A smooth bundle map gives a map of sheaves of `C^∞`-modules. -/
theorem IsSmoothBundleMap.isSheafMap (hφ : IsSmoothBundleMap I F F' φ) :
    IsSheafMap I F F' (sheafMap φ) where
  smooth hs := hs.map hφ
  restrict _ _ eq x hx := congrArg (φ x) (eq x hx)
  map_add _ _ x _ := _root_.map_add (φ x) _ _
  map_smul _ _ x _ := _root_.map_smul (φ x) _ _

variable [VectorBundle ℝ F' W']

/-- A combination of smooth sections, with coefficients which depend smoothly and linearly on the
points of another bundle, is a smooth bundle map. -/
private theorem isSmoothBundleMap_sum {ι : Type*} [Fintype ι] (c : ι → covectors I F W)
    (v : ι → Cₛ^∞⟮I; F', W'⟯) :
    IsSmoothBundleMap I F F' fun x => ∑ i, ((c i).val x).smulRight (v i x) := by
  intro z₀
  let e := trivializationAt F' W' z₀.proj
  have smooth : ContMDiffAt (I.prod 𝓘(ℝ, F)) 𝓘(ℝ, F') ∞ (fun z : TotalSpace F W =>
      ∑ i, (c i).val z.proj z.2 • (e ⟨z.proj, v i z.proj⟩).2) z₀ :=
    ContMDiffAt.sum fun i _ => (smooth_covector (c i) z₀).smul
      (ContMDiffAt.comp (g := fun x => (e ⟨x, v i x⟩).2) z₀
        ((Bundle.contMDiffAt_section_iff z₀.proj).mp ((v i).contMDiff z₀.proj))
        (Bundle.contMDiff_proj W z₀))
  refine Bundle.contMDiffAt_totalSpace_iff.mpr
    ⟨Bundle.contMDiff_proj W z₀, smooth.congr_of_eventuallyEq ?_⟩
  have near : ∀ᶠ z : TotalSpace F W in 𝓝 z₀, z.proj ∈ e.baseSet :=
    (FiberBundle.continuous_proj F W).continuousAt.eventually_mem
      (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt F' W' z₀.proj))
  refine near.mono fun z hz => ?_
  have value (w : W' z.proj) : (e ⟨z.proj, w⟩).2 = e.linearMapAt ℝ z.proj w :=
    (congrFun (e.coe_linearMapAt_of_mem hz) w).symm
  change (e ⟨z.proj, (∑ i, ((c i).val z.proj).smulRight (v i z.proj)) z.2⟩).2 = _
  rw [value, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.smulRight_apply, map_smul, value]

variable [VectorBundle ℝ F W]

/-- A smooth bundle map gives a linear map of the modules of global smooth sections. -/
def sectionMap (hφ : IsSmoothBundleMap I F F' φ) :
    Cₛ^∞⟮I; F, W⟯ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; F', W'⟯ where
  toFun s := ⟨fun x => φ x (s x), ContMDiff.comp hφ s.contMDiff⟩
  map_add' s t := ContMDiffSection.ext fun x => map_add (φ x) (s x) (t x)
  map_smul' f s := ContMDiffSection.ext fun x => map_smul (φ x) (f x) (s x)

theorem sectionMap_apply (hφ : IsSmoothBundleMap I F F' φ) (s : Cₛ^∞⟮I; F, W⟯) (x : M) :
    sectionMap hφ s x = φ x (s x) := rfl

/-- A map of sheaves of `C^∞`-modules gives a linear map of the modules of global sections. -/
def IsSheafMap.globalSections {T : Opens M → (∀ x, W x) → ∀ x, W' x} (hT : IsSheafMap I F F' T) :
    Cₛ^∞⟮I; F, W⟯ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; F', W'⟯ where
  toFun s := ⟨T ⊤ s, contMDiffOn_univ.mp (hT.smooth (isSmoothSection_coe s))⟩
  map_add' s t := ContMDiffSection.ext fun x =>
    hT.map_add (isSmoothSection_coe s) (isSmoothSection_coe t) x trivial
  map_smul' f s := ContMDiffSection.ext fun x =>
    hT.map_smul f.contMDiff.contMDiffOn (isSmoothSection_coe s) x trivial

theorem IsSheafMap.globalSections_apply {T : Opens M → (∀ x, W x) → ∀ x, W' x}
    (hT : IsSheafMap I F F' T) (s : Cₛ^∞⟮I; F, W⟯) (x : M) : hT.globalSections s x = T ⊤ s x := rfl

/-- If a map of sheaves is given by a smooth bundle map, then its map on the global sections is the
one which is given by the bundle map. -/
theorem IsSheafMap.globalSections_eq {T : Opens M → (∀ x, W x) → ∀ x, W' x}
    (hT : IsSheafMap I F F' T) (hφ : IsSmoothBundleMap I F F' φ)
    (eq : ∀ U s, IsSmoothSection I F U s → ∀ x ∈ U, T U s x = φ x (s x)) :
    hT.globalSections = sectionMap hφ :=
  LinearMap.ext fun s => ContMDiffSection.ext fun x => eq ⊤ s (isSmoothSection_coe s) x trivial

/-- **Linear maps of sections.** Let `M` be a finite-dimensional `σ`-compact Hausdorff manifold, and
let the fibres of `W` have finite dimension. Each linear map over the smooth functions from the
global sections of `W` to the global sections of `W'` is given by exactly one smooth bundle map. -/
theorem existsUnique_sectionMap_eq [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]
    [SigmaCompactSpace M] [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F W I]
    (T : Cₛ^∞⟮I; F, W⟯ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; F', W'⟯) :
    ∃! φ : ∀ x, W x →ₗ[ℝ] W' x, ∃ hφ : IsSmoothBundleMap I F F' φ, sectionMap hφ = T := by
  obtain ⟨n, u, θ, hθ⟩ := exists_dual_frame I F W
  refine ⟨fun x => ∑ i, ((θ i).val x).smulRight (T (u i) x), ⟨isSmoothBundleMap_sum θ _,
    LinearMap.ext fun s => ContMDiffSection.ext fun x => ?_⟩, ?_⟩
  · have expand : s = ∑ i, onSections (θ i) s • u i := ContMDiffSection.ext fun x =>
      (hθ x (s x)).symm.trans
        (section_sum_apply Finset.univ (fun i => onSections (θ i) s • u i) x).symm
    conv_rhs => rw [expand, map_sum, section_sum_apply]
    refine (LinearMap.sum_apply _ _ _).trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [map_smul]
    rfl
  · rintro ψ ⟨hψ, rfl⟩
    refine funext fun x => LinearMap.ext fun w => ?_
    conv_lhs => rw [← hθ x w, map_sum]
    refine ((LinearMap.sum_apply _ _ _).trans (Finset.sum_congr rfl fun i _ => ?_)).symm
    rw [map_smul]
    rfl

/-- **Maps of sheaves of sections.** Let `M` be a finite-dimensional `σ`-compact Hausdorff manifold,
and let the fibres of `W` have finite dimension. Each map of sheaves of `C^∞`-modules from the
smooth sections of `W` to the smooth sections of `W'` is given by exactly one smooth bundle map. -/
theorem IsSheafMap.existsUnique_eq [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]
    [SigmaCompactSpace M] [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F W I]
    {T : Opens M → (∀ x, W x) → ∀ x, W' x} (hT : IsSheafMap I F F' T) :
    ∃! φ : ∀ x, W x →ₗ[ℝ] W' x, IsSmoothBundleMap I F F' φ ∧ ∀ (U : Opens M) (s : ∀ x, W x),
      IsSmoothSection I F U s → ∀ x ∈ U, T U s x = φ x (s x) := by
  obtain ⟨φ, ⟨hφ, eq⟩, -⟩ := existsUnique_sectionMap_eq hT.globalSections
  have global (e : Cₛ^∞⟮I; F, W⟯) (x : M) : T ⊤ e x = φ x (e x) :=
    (DFunLike.congr_fun (LinearMap.congr_fun eq e) x).symm
  refine ⟨φ, ⟨hφ, fun U s hs x hx => ?_⟩, fun ψ hψ => funext fun x => LinearMap.ext fun w => ?_⟩
  · obtain ⟨e, he⟩ := exists_section_eventuallyEq U.isOpen hs hx
    obtain ⟨V, hV, open_V, mem⟩ := eventually_nhds_iff.mp he
    have mem' : x ∈ (⟨V, open_V⟩ ⊓ U : Opens M) := ⟨mem, hx⟩
    rw [← hV x mem, ← global, hT.restrict hs inf_le_right (fun y hy => (hV y hy.1).symm) x mem',
      hT.restrict (isSmoothSection_coe e) le_top (fun _ _ => rfl) x mem']
  · obtain ⟨e, rfl⟩ := exists_section_apply_eq (I := I) (F := F) w
    rw [← global, hψ.2 ⊤ e (isSmoothSection_coe e) x trivial]

end BundleMap

section Exact

variable {F₂ F₁ F₀ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [NormedAddCommGroup F₁]
  [NormedSpace ℝ F₁] [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] {W₂ W₁ W₀ : M → Type*}
  [∀ x, AddCommGroup (W₂ x)] [∀ x, Module ℝ (W₂ x)] [∀ x, TopologicalSpace (W₂ x)]
  [TopologicalSpace (TotalSpace F₂ W₂)] [FiberBundle F₂ W₂]
  [∀ x, AddCommGroup (W₁ x)] [∀ x, Module ℝ (W₁ x)] [∀ x, TopologicalSpace (W₁ x)]
  [TopologicalSpace (TotalSpace F₁ W₁)] [FiberBundle F₁ W₁]
  [∀ x, AddCommGroup (W₀ x)] [∀ x, Module ℝ (W₀ x)]

variable [∀ x, TopologicalSpace (W₀ x)] [TopologicalSpace (TotalSpace F₀ W₀)] [FiberBundle F₀ W₀]
  [VectorBundle ℝ F₂ W₂] [VectorBundle ℝ F₁ W₁] [VectorBundle ℝ F₀ W₀]
  {φ : ∀ x, W₂ x →ₗ[ℝ] W₁ x} {ψ : ∀ x, W₁ x →ₗ[ℝ] W₀ x}
  [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

/-- **Exactness on global sections.** Let `M` be a finite-dimensional `σ`-compact Hausdorff
manifold. If a sequence of smooth bundle maps over `M` is exact on the sheaves of smooth sections,
then it is exact on the modules of global smooth sections. -/
theorem IsSheafExact.exact (hφ : IsSmoothBundleMap I F₂ F₁ φ) (hψ : IsSmoothBundleMap I F₁ F₀ ψ)
    (h : IsSheafExact I F₂ F₁ (sheafMap φ) (sheafMap ψ)) :
    Function.Exact (sectionMap hφ) (sectionMap hψ) := by
  refine fun s => ⟨fun zero => ?_, ?_⟩
  · obtain ⟨t, ht⟩ := ((h ⊤ s (isSmoothSection_coe s)).mp fun x _ =>
      DFunLike.congr_fun zero x).exists_section
    exact ⟨t, ContMDiffSection.ext ht⟩
  · rintro ⟨t, rfl⟩
    exact ContMDiffSection.ext fun x => (h ⊤ _ (isSmoothSection_coe (sectionMap hφ t))).mpr
      (isLocallyImage_map (isSmoothSection_coe t)) x trivial

/-- Let `M` be a finite-dimensional `σ`-compact Hausdorff manifold. A sequence of smooth bundle maps
over `M` is exact on the sheaves of smooth sections if and only if it is exact on the modules of
global smooth sections. -/
theorem isSheafExact_iff_exact (hφ : IsSmoothBundleMap I F₂ F₁ φ)
    (hψ : IsSmoothBundleMap I F₁ F₀ ψ) :
    IsSheafExact I F₂ F₁ (sheafMap φ) (sheafMap ψ) ↔
      Function.Exact (sectionMap hφ) (sectionMap hψ) := by
  refine ⟨IsSheafExact.exact hφ hψ, fun h U s hs => ⟨fun zero x hx => ?_, fun image x hx => ?_⟩⟩
  · obtain ⟨χ, t, one, vanish, ht⟩ := exists_cutoff_section U.isOpen hs hx
    obtain ⟨r, hr⟩ := (h t).mp (ContMDiffSection.ext fun y => by
      change ψ y (t y) = 0
      rw [ht, map_smul]
      by_cases hy : y ∈ U
      · rw [← sheafMap_apply (U := U), zero y hy, smul_zero]
      · rw [vanish y hy, zero_smul])
    obtain ⟨V, hV, open_V, mem⟩ := eventually_nhds_iff.mp one
    refine ⟨⟨V, open_V⟩ ⊓ U, ⟨mem, hx⟩, inf_le_right, r, isSmoothSection_coe r, fun y hy => ?_⟩
    exact (DFunLike.congr_fun hr y).trans (by rw [ht, hV y hy.1, one_smul])
  · obtain ⟨V, hV, -, t, ht, eq⟩ := image x hx
    obtain ⟨r, hr⟩ := exists_section_eventuallyEq V.isOpen ht hV
    rw [sheafMap_apply, ← eq x hV, sheafMap_apply, ← hr.self_of_nhds]
    exact DFunLike.congr_fun ((h (sectionMap hφ r)).mpr ⟨r, rfl⟩) x

end Exact

end GlobalResolutions
