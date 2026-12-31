module

public import Resolution.Basic
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Geometric resolutions by vector bundles

A geometric resolution of a module `N` of vector fields on an open set `U` consists of smooth vector
bundles of finite rank over `U` and smooth bundle maps between them and to the tangent bundle, such
that the sequence of the sheaves of smooth sections is exact and `N` is the image of the last map.
The number of bundles may be infinite. Exactness is exactness of the stalks. It is expressed by
sections that are smooth near a point.

Local frames of the first two bundles show that the stalks of `N` are finitely presented.
-/

@[expose] public section

noncomputable section

open Bundle Filter Topology TopologicalSpace
open scoped ContDiff Manifold

namespace Resolution

/-- The image of a linear map from a finite free module is finitely presented if the kernel is
finitely generated. -/
theorem finitePresentation_of_range_eq {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    {m : ℕ} (g : (Fin m → R) →ₗ[R] M) {N : Submodule R M} (range : LinearMap.range g = N)
    (fg : (LinearMap.ker g).FG) : Module.FinitePresentation R N := by
  subst range
  exact Module.finitePresentation_of_surjective g.rangeRestrict g.surjective_rangeRestrict
    (by rwa [LinearMap.ker_rangeRestrict])

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {U : Opens X}

/-! ### Smooth sections near a point -/

/-- The section `σ` of a bundle over `U` with the fibre model `W` is smooth at all points near
`q`. -/
def SmoothSectionNear (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] {B : U → Type}
    [TopologicalSpace (TotalSpace W B)] [∀ x, TopologicalSpace (B x)] [FiberBundle W B]
    (σ : ∀ x : U, B x) (q : U) : Prop :=
  ∀ᶠ x in 𝓝 q, ContMDiffAt 𝓘(ℝ, X) (𝓘(ℝ, X).prod 𝓘(ℝ, W)) ∞
    (fun x : U ↦ TotalSpace.mk' W x (σ x)) x

omit [NormedSpace ℝ X] in
/-- A property holds at all points of the space near `q ∈ U` if and only if it holds at all points
of `U` near `q`. -/
theorem eventually_nhds_coe_iff {q : U} {P : X → Prop} :
    (∀ᶠ x in 𝓝 (q : X), P x) ↔ ∀ᶠ x : U in 𝓝 q, P x := by
  rw [← U.isOpenEmbedding'.map_nhds_eq q, eventually_map]

/-- A function on the space is smooth near `q ∈ U` if and only if its restriction to the manifold
`U` is smooth at the points near `q`. -/
theorem smoothNear_coe_iff {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {f : X → Z} {q : U} :
    SmoothNear f (q : X) ↔
      ∀ᶠ x in 𝓝 q, ContMDiffAt 𝓘(ℝ, X) 𝓘(ℝ, Z) ∞ (fun x : U ↦ f x) x := by
  exact eventually_nhds_coe_iff.trans (eventually_congr (.of_forall fun x ↦
    (contMDiffAt_subtype_iff.trans contMDiffAt_iff_contDiffAt).symm))

/-- A function on `U` that is smooth at the points near `q` is the restriction of a function on the
space that is smooth near `q`. -/
theorem exists_smoothNear_extension {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {g : U → Z}
    {q : U} (h : ∀ᶠ x in 𝓝 q, ContMDiffAt 𝓘(ℝ, X) 𝓘(ℝ, Z) ∞ g x) :
    ∃ f : X → Z, SmoothNear f (q : X) ∧ ∀ x : U, f x = g x := by
  have e (x : U) : Function.extend Subtype.val g 0 (x : X) = g x :=
    Subtype.val_injective.extend_apply g 0 x
  exact ⟨_, smoothNear_coe_iff.mpr (by simpa only [e] using h), e⟩

section Frames

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {B : U → Type}
  [TopologicalSpace (TotalSpace W B)] [∀ x, AddCommGroup (B x)] [∀ x, Module ℝ (B x)]
  [∀ x, TopologicalSpace (B x)] [FiberBundle W B] [VectorBundle ℝ W B]

/-- A combination of smooth sections with smooth coefficients is a smooth section. -/
theorem SmoothSectionNear.sum_smul {m : ℕ} {s : Fin m → ∀ x : U, B x} {f : Fin m → X → ℝ} {q : U}
    (hs : ∀ i, SmoothSectionNear W (s i) q) (hf : ∀ i, SmoothNear (f i) (q : X)) :
    SmoothSectionNear W (fun x ↦ ∑ i, f i x • s i x) q := by
  filter_upwards [eventually_all.mpr hs, eventually_all.mpr fun i ↦ smoothNear_coe_iff.mp (hf i)]
    with x hx hy
  exact ContMDiffAt.sum_section fun i _ ↦ (hy i).smul_section (hx i)

variable [FiniteDimensional ℝ W] [ContMDiffVectorBundle ∞ W B 𝓘(ℝ, X)]

variable (W B) in
/-- A smooth vector bundle of finite rank over `U` has a smooth frame near every point `q`: finitely
many sections that are linearly independent at the points near `q`, such that every section that is
smooth near `q` is a combination of them with coefficients smooth near `q`. -/
theorem exists_smooth_frame (q : U) :
    ∃ (m : ℕ) (s : Fin m → ∀ x : U, B x), (∀ i, SmoothSectionNear W (s i) q) ∧
      (∀ᶠ x in 𝓝 q, LinearIndependent ℝ fun i ↦ s i x) ∧
        ∀ σ : ∀ x : U, B x, SmoothSectionNear W σ q → ∃ f : Fin m → X → ℝ,
          (∀ i, SmoothNear (f i) (q : X)) ∧ ∀ᶠ x : U in 𝓝 q, σ x = ∑ i, f i x • s i x := by
  let e := trivializationAt W B q
  let b := Module.finBasis ℝ W
  have near : ∀ᶠ x in 𝓝 q, x ∈ e.baseSet :=
    e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt W B q)
  refine ⟨_, e.localFrame b, fun i ↦ near.mono fun x hx ↦ contMDiffAt_localFrame_of_mem ∞ e b i hx,
    near.mono fun x hx ↦
      (e.isLocalFrameOn_localFrame_baseSet 𝓘(ℝ, X) 1 b).linearIndependent hx, fun σ hσ ↦ ?_⟩
  have coefficient (i) : ∀ᶠ x in 𝓝 q, ContMDiffAt 𝓘(ℝ, X) 𝓘(ℝ, ℝ) ∞
      (fun x ↦ e.localFrameCoeff 𝓘(ℝ, X) b i x (σ x)) x := by
    filter_upwards [hσ, near] with x hx hxe
    exact contMDiffAt_localFrameCoeff b hxe hx i
  choose f hf ef using fun i ↦ exists_smoothNear_extension (coefficient i)
  refine ⟨f, hf, ?_⟩
  filter_upwards [near] with x hx
  simp only [ef]
  exact e.eq_sum_localFrameCoeff_smul hx

end Frames

/-! ### Stalks of modules with a presentation by bundles -/

/-- **Presentations by bundles.** Let `B₁ → B₀ → TU` be maps of smooth vector bundles of finite rank
over the open set `U`, the first of them smooth. If the sequence of the sheaves of smooth sections
is exact at the point `q`, and the image of the second map has the stalk `N` at `q`, then `N` is a
finitely presented module over the smooth germs. -/
theorem finitePresentation_of_bundles {W₀ W₁ : Type} [NormedAddCommGroup W₀] [NormedSpace ℝ W₀]
    [FiniteDimensional ℝ W₀] [NormedAddCommGroup W₁] [NormedSpace ℝ W₁] [FiniteDimensional ℝ W₁]
    {B₀ B₁ : U → Type}
    [TopologicalSpace (TotalSpace W₀ B₀)] [∀ x, AddCommGroup (B₀ x)] [∀ x, Module ℝ (B₀ x)]
    [∀ x, TopologicalSpace (B₀ x)] [FiberBundle W₀ B₀] [VectorBundle ℝ W₀ B₀]
    [ContMDiffVectorBundle ∞ W₀ B₀ 𝓘(ℝ, X)]
    [TopologicalSpace (TotalSpace W₁ B₁)] [∀ x, AddCommGroup (B₁ x)] [∀ x, Module ℝ (B₁ x)]
    [∀ x, TopologicalSpace (B₁ x)] [FiberBundle W₁ B₁] [VectorBundle ℝ W₁ B₁]
    [ContMDiffVectorBundle ∞ W₁ B₁ 𝓘(ℝ, X)]
    {ρ : ∀ x : U, B₀ x →ₗ[ℝ] X} {d : ∀ x : U, B₁ x →ₗ[ℝ] B₀ x}
    (smooth_d : ContMDiff (𝓘(ℝ, X).prod 𝓘(ℝ, W₁)) (𝓘(ℝ, X).prod 𝓘(ℝ, W₀)) ∞
      fun v : TotalSpace W₁ B₁ ↦ TotalSpace.mk' W₀ v.proj (d v.proj v.2))
    {q : U} {N : Submodule (SmoothGerm (q : X)) (Germ (𝓝 (q : X)) X)}
    (mem_iff : ∀ Y : X → X, (Y : Germ (𝓝 (q : X)) X) ∈ N ↔
      ∃ σ : ∀ x : U, B₀ x, SmoothSectionNear W₀ σ q ∧ ∀ᶠ x : U in 𝓝 q, Y x = ρ x (σ x))
    (exact_anchor : ∀ σ : ∀ x : U, B₀ x, SmoothSectionNear W₀ σ q →
      ((∀ᶠ x in 𝓝 q, ρ x (σ x) = 0) ↔
        ∃ τ : ∀ x : U, B₁ x, SmoothSectionNear W₁ τ q ∧ ∀ᶠ x in 𝓝 q, d x (τ x) = σ x)) :
    Module.FinitePresentation (SmoothGerm (q : X)) N := by
  obtain ⟨m, s, hs, indep, gen⟩ := exists_smooth_frame W₀ B₀ q
  obtain ⟨n, t, ht, -, gen'⟩ := exists_smooth_frame W₁ B₁ q
  have image {τ : ∀ x : U, B₁ x} (hτ : SmoothSectionNear W₁ τ q) :
      SmoothSectionNear W₀ (fun x ↦ d x (τ x)) q :=
    hτ.mono fun x hx ↦ (smooth_d _).comp x hx
  choose D hD eD using fun j ↦ gen _ (image (ht j))
  let G (i : Fin m) : X → X := Function.extend Subtype.val (fun x : U ↦ ρ x (s i x)) 0
  have eG (i : Fin m) (x : U) : G i x = ρ x (s i x) :=
    Subtype.val_injective.extend_apply (fun x : U ↦ ρ x (s i x)) (0 : X → X) x
  have anchor (f : Fin m → X → ℝ) (x : U) :
      ∑ i, f i x • G i x = ρ x (∑ i, f i x • s i x) := by
    simp only [map_sum, map_smul, eG]
  let g := Fintype.linearCombination (SmoothGerm (q : X)) fun i ↦ (G i : Germ (𝓝 (q : X)) X)
  have zero_iff {f : Fin m → X → ℝ} (hf : ∀ i, SmoothNear (f i) (q : X)) :
      g (fun i ↦ germAt (hf i)) = 0 ↔ ∀ᶠ x : U in 𝓝 q, ρ x (∑ i, f i x • s i x) = 0 := by
    rw [show g (fun i ↦ germAt (hf i)) = _ from
      (Fintype.linearCombination_apply _ _ _).trans (sum_germAt_smul hf G)]
    refine (Germ.coe_eq (g := fun _ ↦ (0 : X))).trans (eventually_nhds_coe_iff.trans ?_)
    simp only [anchor]
  refine finitePresentation_of_range_eq g (le_antisymm ?_ fun y hy ↦ ?_) ?_
  · rw [Fintype.range_linearCombination, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact (mem_iff _).mpr ⟨s i, hs i, .of_forall (eG i)⟩
  · induction y using Filter.Germ.inductionOn with | _ Y
    obtain ⟨σ, hσ, e⟩ := (mem_iff Y).mp hy
    obtain ⟨f, hf, ef⟩ := gen σ hσ
    refine ⟨fun i ↦ germAt (hf i), ((Fintype.linearCombination_apply _ _ _).trans
      (sum_germAt_smul hf G)).trans (Germ.coe_eq.mpr (eventually_nhds_coe_iff.mpr ?_))⟩
    filter_upwards [e, ef] with x hx hy
    rw [hx, hy, anchor]
  · let c (j : Fin n) (i : Fin m) : SmoothGerm (q : X) := germAt (hD j i)
    have eq : LinearMap.ker g = Submodule.span (SmoothGerm (q : X)) (Set.range c) := by
      refine le_antisymm (fun v hv ↦ ?_) (Submodule.span_le.mpr ?_)
      · choose f hf ef using fun i ↦ exists_germAt (v i)
        obtain rfl : (fun i ↦ germAt (hf i)) = v := funext ef
        obtain ⟨τ, hτ, eτ⟩ := (exact_anchor _ (.sum_smul hs hf)).mp ((zero_iff hf).mp hv)
        obtain ⟨w, hw, ew⟩ := gen' τ hτ
        have rel (i : Fin m) : ∀ᶠ x : U in 𝓝 q, f i x = ∑ j, w j x * D j i x := by
          filter_upwards [eτ, ew, eventually_all.mpr eD, indep] with x hτ hw hD hx
          refine sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hx
            (fun i ↦ f i x - ∑ j, w j x * D j i x) ?_ i)
          simp only [sub_smul, Finset.sum_sub_distrib, Finset.sum_smul, mul_smul]
          rw [← hτ, hw, map_sum, Finset.sum_comm, sub_eq_zero]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, hD j, Finset.smul_sum]
        have sum : (fun i ↦ germAt (hf i)) = ∑ j, germAt (hw j) • c j := by
          funext i
          rw [Finset.sum_apply]
          exact (germAt_eq_iff.mpr (eventually_nhds_coe_iff.mpr (rel i))).trans
            (sum_germAt (fun j ↦ (hw j).mul (hD j i)) Finset.univ).symm
        rw [sum]
        exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
      · rintro _ ⟨j, rfl⟩
        refine (zero_iff (hD j)).mpr ?_
        filter_upwards [eD j, (exact_anchor _ (image (ht j))).mpr
          ⟨t j, ht j, .of_forall fun _ ↦ rfl⟩] with x hx zero
        rw [← hx, zero]
    rw [eq]
    exact Submodule.fg_span (Set.finite_range c)

/-! ### Geometric resolutions -/

section Geometric

variable {W : ℕ → Type} [∀ i, NormedAddCommGroup (W i)] [∀ i, NormedSpace ℝ (W i)]
  {B : ℕ → U → Type} [∀ i, TopologicalSpace (TotalSpace (W i) (B i))]
  [∀ i x, AddCommGroup (B i x)] [∀ i x, Module ℝ (B i x)] [∀ i x, TopologicalSpace (B i x)]
  [∀ i, FiberBundle (W i) (B i)]

variable (W) in
/-- Let `N` be a module of vector fields, given by its stalks. The smooth vector bundles
`B 0, B 1, …` of finite rank over `U` with the fibre models `W i`, the maps `d i : B (i + 1) → B i`
and the anchor `ρ` from `B 0` to the tangent bundle are a **geometric resolution** of `N` on `U`:
the maps are smooth, and at every point of `U` the sequence `⋯ → B 1 → B 0 → N → 0` of the stalks of
the sheaves of smooth sections is exact. The length may be infinite, and `N` need not be closed
under the Lie bracket. -/
structure IsGeometricResolution [∀ i, FiniteDimensional ℝ (W i)]
    [∀ i, VectorBundle ℝ (W i) (B i)] [∀ i, ContMDiffVectorBundle ∞ (W i) (B i) 𝓘(ℝ, X)]
    (N : ∀ p : X, Submodule (SmoothGerm p) (Germ (𝓝 p) X))
    (ρ : ∀ x : U, B 0 x →ₗ[ℝ] X) (d : ∀ (i : ℕ) (x : U), B (i + 1) x →ₗ[ℝ] B i x) : Prop where
  smooth_anchor : ContMDiff (𝓘(ℝ, X).prod 𝓘(ℝ, W 0)) 𝓘(ℝ, X) ∞
    fun v : TotalSpace (W 0) (B 0) ↦ ρ v.proj v.2
  smooth_d : ∀ i, ContMDiff (𝓘(ℝ, X).prod 𝓘(ℝ, W (i + 1))) (𝓘(ℝ, X).prod 𝓘(ℝ, W i)) ∞
    fun v : TotalSpace (W (i + 1)) (B (i + 1)) ↦ TotalSpace.mk' (W i) v.proj (d i v.proj v.2)
  /-- The stalk of `N` consists of the germs of the images of smooth sections. -/
  mem_iff : ∀ (q : U) (Y : X → X), (Y : Germ (𝓝 (q : X)) X) ∈ N q ↔
    ∃ σ : ∀ x : U, B 0 x, SmoothSectionNear (W 0) σ q ∧ ∀ᶠ x : U in 𝓝 q, Y x = ρ x (σ x)
  /-- Exactness at `B 0`. -/
  exact_anchor : ∀ (q : U) (σ : ∀ x : U, B 0 x), SmoothSectionNear (W 0) σ q →
    ((∀ᶠ x in 𝓝 q, ρ x (σ x) = 0) ↔ ∃ τ : ∀ x : U, B (0 + 1) x,
      SmoothSectionNear (W (0 + 1)) τ q ∧ ∀ᶠ x in 𝓝 q, d 0 x (τ x) = σ x)
  /-- Exactness at `B (i + 1)`. -/
  exact_d : ∀ (i : ℕ) (q : U) (σ : ∀ x : U, B (i + 1) x), SmoothSectionNear (W (i + 1)) σ q →
    ((∀ᶠ x in 𝓝 q, d i x (σ x) = 0) ↔ ∃ τ : ∀ x : U, B (i + 1 + 1) x,
      SmoothSectionNear (W (i + 1 + 1)) τ q ∧ ∀ᶠ x in 𝓝 q, d (i + 1) x (τ x) = σ x)

/-- A module of vector fields with a geometric resolution of finite or infinite length has finitely
presented stalks. -/
theorem IsGeometricResolution.finitePresentation [∀ i, FiniteDimensional ℝ (W i)]
    [∀ i, VectorBundle ℝ (W i) (B i)] [∀ i, ContMDiffVectorBundle ∞ (W i) (B i) 𝓘(ℝ, X)]
    {N : ∀ p : X, Submodule (SmoothGerm p) (Germ (𝓝 p) X)} {ρ : ∀ x : U, B 0 x →ₗ[ℝ] X}
    {d : ∀ (i : ℕ) (x : U), B (i + 1) x →ₗ[ℝ] B i x} (h : IsGeometricResolution W N ρ d) (q : U) :
    Module.FinitePresentation (SmoothGerm (q : X)) (N q) := by
  exact finitePresentation_of_bundles (h.smooth_d 0) (h.mem_iff q) (h.exact_anchor q)

end Geometric

end Resolution
