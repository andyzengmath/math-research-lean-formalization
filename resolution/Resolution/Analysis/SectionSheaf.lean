module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Sheaves of sections of vector bundles

Let `M` be a smooth manifold. A `SectionSheaf` consists of a real vector space over every point of
`M` and of the notion of a section that is smooth at a point. Its sections over the open sets
`U ⊆ M` (`SectionSheaf.sections`) form a sheaf of modules over the smooth functions.

* The smooth sections of a smooth vector bundle are an example (`SectionSheaf.ofBundle`,
  `SectionSheaf.mem_sections_ofBundle_iff`). A vector bundle in Mathlib has a fixed model fibre.
  Here the dimension of the fibres may change from one component of `M` to another:
  `SectionSheaf.IsLocallyFree` says that near every point the sheaf is isomorphic to a free sheaf of
  finite rank. These are the sheaves of sections of the vector bundles of finite, locally constant
  rank. By `SectionSheaf.isLocallyFree_ofBundle` the smooth sections of a vector bundle with a fixed
  model fibre of finite dimension form such a sheaf.
* `SectionSheaf.Hom` is the type of the maps between two such sheaves that are linear over the
  smooth functions and given by linear maps of the fibres. Smooth bundle maps are examples
  (`SectionSheaf.Hom.ofBundleMap`), and for vector bundles of finite rank there are no others
  (`SectionSheaf.Hom.exists_eq_ofBundleMap`).
* `SectionSheaf.SheafExact` says that a sequence of two such maps is exact as a sequence of sheaves.
  If `M` is finite-dimensional, Hausdorff and `σ`-compact, then the sequence of the sections over
  every open subset of `M` is exact as well (`SectionSheaf.SheafExact.exact`). A smooth partition of
  unity glues the local preimages of a section.
-/

@[expose] public section

noncomputable section

open Bundle Filter Topology TopologicalSpace
open scoped ContDiff Manifold

namespace Resolution

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]

/-- **A sheaf of sections.** A real vector space over every point of the manifold `M`, together with
the notion of a section that is smooth at a point. Whether a section is smooth at a point depends
only on its values near this point, and the sections that are smooth at a point are closed under
sums and under products with functions that are smooth at this point. Hence the sections that are
smooth at all points of an open set form a module over the smooth functions on this set, and these
modules form a sheaf. The main examples are the sections of a smooth vector bundle. -/
structure SectionSheaf (I : ModelWithCorners ℝ E H) (M : Type) [TopologicalSpace M]
    [ChartedSpace H M] where
  /-- The vector space over a point. -/
  Fibre : M → Type
  /-- The fibres are abelian groups. -/
  [addCommGroup : ∀ s, AddCommGroup (Fibre s)]
  /-- The fibres are real vector spaces. -/
  [module : ∀ s, Module ℝ (Fibre s)]
  /-- The section `σ` is smooth at the point `s`. -/
  SmoothAt : (∀ s, Fibre s) → M → Prop
  /-- Smoothness at a point depends only on the values near this point. -/
  smoothAt_congr : ∀ {σ τ : ∀ s, Fibre s} {s : M}, SmoothAt σ s → (∀ᶠ t in 𝓝 s, τ t = σ t) →
    SmoothAt τ s
  /-- The zero section is smooth. -/
  smoothAt_zero : ∀ s, SmoothAt (fun _ ↦ 0) s
  /-- The sum of two sections that are smooth at a point is smooth at this point. -/
  smoothAt_add : ∀ {σ τ : ∀ s, Fibre s} {s : M}, SmoothAt σ s → SmoothAt τ s →
    SmoothAt (fun t ↦ σ t + τ t) s
  /-- The product of a function and a section that are smooth at a point is smooth at this point. -/
  smoothAt_smul : ∀ {f : M → ℝ} {σ : ∀ s, Fibre s} {s : M}, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ f s →
    SmoothAt σ s → SmoothAt (fun t ↦ f t • σ t) s

namespace SectionSheaf

attribute [instance] addCommGroup module

/-! ### Sections over open sets -/

section Sections

variable (F : SectionSheaf I M)

/-- A finite sum of sections that are smooth at a point is smooth at this point. -/
theorem smoothAt_sum {ι : Type*} (S : Finset ι) {σ : ι → ∀ s, F.Fibre s} {s : M}
    (h : ∀ i ∈ S, F.SmoothAt (σ i) s) : F.SmoothAt (fun t ↦ ∑ i ∈ S, σ i t) s := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using F.smoothAt_zero s
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact F.smoothAt_add (h i (Finset.mem_insert_self i S))
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

/-- The sections over an open set `U`: the families of vectors in the fibres over the points of `U`
that are the restriction of a family over `M` which is smooth at all points of `U`. The values of
the latter outside of `U` do not matter. -/
def sections (U : Opens M) : Submodule ℝ (∀ s : U, F.Fibre s) where
  carrier := {σ | ∃ τ : ∀ s, F.Fibre s, (∀ s ∈ U, F.SmoothAt τ s) ∧ ∀ s : U, τ s = σ s}
  zero_mem' := ⟨fun _ ↦ 0, fun s _ ↦ F.smoothAt_zero s, fun _ ↦ rfl⟩
  add_mem' := by
    rintro σ σ' ⟨τ, hτ, e⟩ ⟨τ', hτ', e'⟩
    exact ⟨fun t ↦ τ t + τ' t, fun s hs ↦ F.smoothAt_add (hτ s hs) (hτ' s hs),
      fun s ↦ congrArg₂ _ (e s) (e' s)⟩
  smul_mem' := by
    rintro r σ ⟨τ, hτ, e⟩
    exact ⟨fun t ↦ r • τ t, fun s hs ↦ F.smoothAt_smul contMDiffAt_const (hτ s hs),
      fun s ↦ congrArg _ (e s)⟩

variable {F} {U U' : Opens M}

/-- The product of a smooth function on an open set and a section over this set is a section. So the
sections over an open set are a module over the smooth functions on this set. -/
theorem smul_mem_sections (f : C^∞⟮I, U; ℝ⟯) {σ : ∀ s : U, F.Fibre s} (hσ : σ ∈ F.sections U) :
    (fun s ↦ f s • σ s) ∈ F.sections U := by
  obtain ⟨τ, hτ, e⟩ := hσ
  have ext (s : U) : Function.extend Subtype.val f 0 (s : M) = f s :=
    Subtype.val_injective.extend_apply f 0 s
  refine ⟨fun t ↦ Function.extend Subtype.val f 0 t • τ t, fun s hs ↦ F.smoothAt_smul ?_ (hτ s hs),
    fun s ↦ congrArg₂ _ (ext s) (e s)⟩
  refine (contMDiffAt_subtype_iff (x := ⟨s, hs⟩)).mp ?_
  simpa only [ext] using f.contMDiff ⟨s, hs⟩

/-- Being a section is a local condition: a family of vectors over an open set is a section if it is
a section near every point of this set. -/
theorem mem_sections_of_local {σ : ∀ s : U, F.Fibre s}
    (h : ∀ s ∈ U, ∃ (U' : Opens M) (le : U' ≤ U), s ∈ U' ∧
      (fun t : U' ↦ σ ⟨t, le t.2⟩) ∈ F.sections U') : σ ∈ F.sections U := by
  classical
  refine ⟨fun t ↦ if ht : t ∈ U then σ ⟨t, ht⟩ else 0, fun s hs ↦ ?_, fun s ↦ dite_eq_left s.2⟩
  obtain ⟨U', le, mem, τ, hτ, e⟩ := h s hs
  refine F.smoothAt_congr (hτ s mem) ((U'.isOpen.eventually_mem mem).mono fun t ht ↦ ?_)
  exact (dite_eq_left (le ht)).trans (e ⟨t, ht⟩).symm

variable (F) in
/-- The restriction of sections to a smaller open set. -/
def restrict (le : U' ≤ U) : F.sections U →ₗ[ℝ] F.sections U' where
  toFun σ := ⟨fun s ↦ σ.1 ⟨s, le s.2⟩, by
    obtain ⟨τ, hτ, e⟩ := σ.2
    exact ⟨τ, fun s hs ↦ hτ s (le hs), fun s ↦ e ⟨s, le s.2⟩⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem restrict_apply (le : U' ≤ U) (σ : F.sections U) (s : U') :
    (F.restrict le σ).1 s = σ.1 ⟨s, le s.2⟩ := rfl

end Sections

/-! ### Maps between sheaves of sections -/

/-- A map between two sheaves of sections that is linear over the smooth functions: linear maps of
the fibres that send the sections which are smooth at a point to such sections. -/
@[ext]
structure Hom (F F' : SectionSheaf I M) where
  /-- The linear map between the fibres over a point. -/
  toLinearMap : ∀ s, F.Fibre s →ₗ[ℝ] F'.Fibre s
  /-- The image of a section that is smooth at a point is smooth at this point. -/
  smoothAt : ∀ {σ : ∀ s, F.Fibre s} {s : M}, F.SmoothAt σ s →
    F'.SmoothAt (fun t ↦ toLinearMap t (σ t)) s

instance (F F' : SectionSheaf I M) :
    CoeFun (F.Hom F') fun _ ↦ ∀ s, F.Fibre s →ₗ[ℝ] F'.Fibre s :=
  ⟨Hom.toLinearMap⟩

/-- The action of a map on the sections over an open set. -/
def Hom.onSections {F F' : SectionSheaf I M} (A : F.Hom F') (U : Opens M) :
    F.sections U →ₗ[ℝ] F'.sections U where
  toFun σ := ⟨fun s ↦ A s (σ.1 s), by
    obtain ⟨τ, hτ, e⟩ := σ.2
    exact ⟨fun t ↦ A t (τ t), fun s hs ↦ A.smoothAt (hτ s hs), fun s ↦ congrArg (A s) (e s)⟩⟩
  map_add' σ τ := Subtype.ext <| funext fun s ↦ map_add (A s) (σ.1 s) (τ.1 s)
  map_smul' r σ := Subtype.ext <| funext fun s ↦ map_smul (A s) r (σ.1 s)

@[simp] theorem Hom.onSections_apply {F F' : SectionSheaf I M} (A : F.Hom F') (U : Opens M)
    (σ : F.sections U) (s : U) : (A.onSections U σ).1 s = A s (σ.1 s) := rfl

/-- The product with a smooth function, as a map from a sheaf of sections to itself. -/
def Hom.smul (F : SectionSheaf I M) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) : F.Hom F where
  toLinearMap s := f s • LinearMap.id
  smoothAt {_ s} h := F.smoothAt_smul (hf s) h

/-! ### Exact sequences of sheaves -/

section Exact

variable {F'' F F' : SectionSheaf I M} {B : F''.Hom F} {A : F.Hom F'}

/-- The sequence `F'' → F → F'` of sheaves is exact: the composite is zero, and if a section `z` of
`F` over an open set `U` is annihilated by `A`, then every point of `U` has a neighborhood `U' ⊆ U`
on which `z` is the image under `B` of a section. -/
def SheafExact (B : F''.Hom F) (A : F.Hom F') : Prop :=
  (∀ (U : Opens M) (w : F''.sections U), A.onSections U (B.onSections U w) = 0) ∧
    ∀ (U : Opens M) (z : F.sections U), A.onSections U z = 0 → ∀ s ∈ U,
      ∃ (U' : Opens M) (le : U' ≤ U) (w : F''.sections U'),
        s ∈ U' ∧ B.onSections U' w = F.restrict le z

/-- **Exactness on sections.** Let `M` be a finite-dimensional `σ`-compact Hausdorff manifold. If a
sequence of sheaves of sections is exact as a sequence of sheaves, then the sequence of the sections
over every open set is exact. A smooth partition of unity glues the local preimages. -/
theorem SheafExact.exact [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]
    [SigmaCompactSpace M] (h : SheafExact B A) (U : Opens M) :
    Function.Exact (B.onSections U) (A.onSections U) := by
  intro z
  refine ⟨fun hz ↦ ?_, fun ⟨w, hw⟩ ↦ hw ▸ h.1 U w⟩
  -- the open set `U` is a `σ`-compact manifold
  have : ProperSpace E := FiniteDimensional.proper_real E
  have : SecondCountableTopology H := I.secondCountableTopology
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  have : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
  choose N le w mem hw using fun s : U ↦ h.2 U z hz s s.2
  choose τ hτ e using fun s : U ↦ (w s).2
  obtain ⟨ρ, sub⟩ := SmoothPartitionOfUnity.exists_isSubordinate I isClosed_univ
    (fun s : U ↦ ((↑) : U → M) ⁻¹' N s) (fun s ↦ (N s).isOpen.preimage continuous_subtypeVal)
    fun s _ ↦ Set.mem_iUnion.mpr ⟨s, mem s⟩
  -- the functions of the partition of unity, extended by zero
  let r (i : U) : M → ℝ := Function.extend Subtype.val (ρ i) 0
  have hr (i t : U) : r i t = ρ i t := Subtype.val_injective.extend_apply _ _ t
  have smooth (i t : U) : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (r i) t :=
    contMDiffAt_subtype_iff.mp (by simpa only [hr] using (ρ i).contMDiff t)
  have finite (t : U) {S : Finset U} (hS : ρ.finsupport t ⊆ S) :
      ∑ᶠ i, r i t • τ i t = ∑ i ∈ S, r i t • τ i t := by
    refine finsum_eq_sum_of_support_subset _ fun i hi ↦ hS ((ρ.mem_finsupport t).mpr ?_)
    exact fun zero ↦ hi (by simp only [hr, zero, zero_smul])
  refine ⟨⟨fun t ↦ ∑ᶠ i, r i t • τ i t, fun t ↦ ∑ᶠ i, r i t • τ i t, fun t ht ↦ ?_, fun _ ↦ rfl⟩,
    Subtype.ext <| funext fun t ↦ ?_⟩
  · -- near `t` only finitely many functions of the partition of unity do not vanish
    have near : ∀ᶠ x : U in 𝓝 ⟨t, ht⟩, ∑ᶠ i, r i x • τ i x =
        ∑ i ∈ ρ.fintsupport ⟨t, ht⟩, r i x • τ i x :=
      (ρ.eventually_finsupport_subset ⟨t, ht⟩).mono fun x hx ↦ finite x hx
    have sum : F''.SmoothAt (fun x ↦ ∑ i ∈ ρ.fintsupport ⟨t, ht⟩, r i x • τ i x) t :=
      F''.smoothAt_sum _ fun i hi ↦ F''.smoothAt_smul (smooth i ⟨t, ht⟩)
        (hτ i t (sub i ((ρ.mem_fintsupport_iff _ i).mp hi)))
    refine F''.smoothAt_congr sum ?_
    rw [← U.isOpenEmbedding'.map_nhds_eq ⟨t, ht⟩, eventually_map]
    exact near
  · change B t (∑ᶠ i, r i t • τ i t) = z.1 t
    have value (i : U) (hi : i ∈ ρ.finsupport t) : B t (r i t • τ i t) = ρ i t • z.1 t := by
      have ht : (t : M) ∈ N i := sub i (subset_tsupport _ ((ρ.mem_finsupport t).mp hi))
      rw [map_smul, hr, e i ⟨t, ht⟩]
      exact congrArg _ (congrFun (congrArg Subtype.val (hw i)) ⟨t, ht⟩)
    rw [finite t subset_rfl, map_sum, Finset.sum_congr rfl value, ← Finset.sum_smul,
      ρ.sum_finsupport t (Set.mem_univ t), one_smul]

/-- Over a finite-dimensional `σ`-compact Hausdorff manifold a sequence of sheaves of sections is
exact if and only if the sequence of the sections over every open set is exact. -/
theorem sheafExact_iff [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]
    [SigmaCompactSpace M] :
    SheafExact B A ↔ ∀ U : Opens M, Function.Exact (B.onSections U) (A.onSections U) := by
  refine ⟨fun h U ↦ h.exact U, fun h ↦ ⟨fun U w ↦ (h U).apply_apply_eq_zero w, ?_⟩⟩
  intro U z hz s hs
  obtain ⟨w, hw⟩ := (h U z).mp hz
  exact ⟨U, le_rfl, w, hs, hw⟩

end Exact

/-! ### Smooth vector bundles -/

section Bundle

variable (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] (W : M → Type)
  [TopologicalSpace (TotalSpace F W)] [∀ s, TopologicalSpace (W s)] [∀ s, AddCommGroup (W s)]
  [∀ s, Module ℝ (W s)] [FiberBundle F W] [VectorBundle ℝ F W]

variable (I) in
/-- The sheaf of the smooth sections of a smooth vector bundle `W` over `M` with the model fibre
`F`. -/
def ofBundle : SectionSheaf I M where
  Fibre := W
  SmoothAt σ s := ContMDiffAt I (I.prod 𝓘(ℝ, F)) ∞ (fun t ↦ TotalSpace.mk' F t (σ t)) s
  smoothAt_congr h e := h.congr_of_eventuallyEq (e.mono fun _ ht ↦ congrArg _ ht)
  smoothAt_zero s := contMDiff_zeroSection ℝ W s
  smoothAt_add h h' := h.add_section h'
  smoothAt_smul h h' := h.smul_section h'

variable {F W}

/-- The sections over an open set `U` of the sheaf of a vector bundle are the smooth maps from `U`
to the total space that send every point into the fibre over this point. -/
theorem mem_sections_ofBundle_iff {U : Opens M} {σ : ∀ s : U, W s} :
    σ ∈ (ofBundle I F W).sections U ↔
      ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ fun s : U ↦ TotalSpace.mk' F (s : M) (σ s) := by
  classical
  constructor
  · rintro ⟨τ, hτ, e⟩ s
    simpa only [e] using contMDiffAt_subtype_iff.mpr (hτ s s.2)
  · intro h
    let τ (s : M) : W s := if hs : s ∈ U then σ ⟨s, hs⟩ else 0
    have e (s : U) : τ s = σ s := dite_eq_left s.2
    exact ⟨τ, fun s hs ↦ (contMDiffAt_subtype_iff (x := ⟨s, hs⟩)).mp
      (by simpa only [e] using h ⟨s, hs⟩), e⟩

variable (I F W) in
/-- The sections over `M` of the sheaf of a vector bundle are the smooth sections of this bundle. -/
def sectionsTopEquiv : (ofBundle I F W).sections ⊤ ≃ₗ[ℝ] Cₛ^∞⟮I; F, W⟯ where
  toFun σ := ⟨fun s ↦ σ.1 ⟨s, Opens.mem_top s⟩, by
    obtain ⟨τ, hτ, e⟩ := σ.2
    exact fun s ↦ (hτ s (Opens.mem_top s)).congr_of_eventuallyEq
      (.of_forall fun t ↦ congrArg (TotalSpace.mk' F t) (e ⟨t, Opens.mem_top t⟩).symm)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun σ := ⟨fun s ↦ σ s, σ, fun s _ ↦ σ.contMDiff s, fun _ ↦ rfl⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem sectionsTopEquiv_apply (σ : (ofBundle I F W).sections ⊤) (s : M) :
    sectionsTopEquiv I F W σ s = σ.1 ⟨s, Opens.mem_top s⟩ := rfl

variable [ContMDiffVectorBundle ∞ F W I]

variable {F' : Type} [NormedAddCommGroup F'] [NormedSpace ℝ F'] {W' : M → Type}
  [TopologicalSpace (TotalSpace F' W')] [∀ s, TopologicalSpace (W' s)] [∀ s, AddCommGroup (W' s)]
  [∀ s, Module ℝ (W' s)] [FiberBundle F' W'] [VectorBundle ℝ F' W']
  [ContMDiffVectorBundle ∞ F' W' I] [∀ s, IsTopologicalAddGroup (W' s)]
  [∀ s, ContinuousSMul ℝ (W' s)]

/-- A smooth bundle map, that is a smooth section of the bundle of the continuous linear maps
between the fibres of two vector bundles, defines a map between the sheaves of sections. -/
def Hom.ofBundleMap (φ : Cₛ^∞⟮I; F →L[ℝ] F', fun s ↦ W s →L[ℝ] W' s⟯) :
    (ofBundle I F W).Hom (ofBundle I F' W') where
  toLinearMap s := (ContinuousLinearMap.toLinearMap (φ s) : W s →ₗ[ℝ] W' s)
  smoothAt {_ s} h := (φ.contMDiff s).clm_bundle_apply h

/-- A function with values in the continuous linear maps on a finite-dimensional space is smooth at
a point if its values at all vectors are smooth at this point. -/
private theorem contMDiffAt_of_apply [FiniteDimensional ℝ F] {g : M → F →L[ℝ] F'} {s : M}
    (h : ∀ v, ContMDiffAt I 𝓘(ℝ, F') ∞ (fun t ↦ g t v) s) :
    ContMDiffAt I 𝓘(ℝ, F →L[ℝ] F') ∞ g s := by
  let b := Module.finBasis ℝ F
  let L (i : Fin (Module.finrank ℝ F)) : F' →L[ℝ] F →L[ℝ] F' :=
    StrongDual.smulRightL ℝ F F' (LinearMap.toContinuousLinearMap (b.coord i))
  have sum : g = fun t ↦ ∑ i, L i (g t (b i)) := by
    funext t
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simpa [L] using (congrArg (g t) (b.sum_repr v)).symm.trans (map_sum (g t) _ _)
  rw [sum]
  exact contMDiffAt_finsetSum fun i _ ↦ (L i).contMDiff.contMDiffAt.comp s (h (b i))

/-- Every map between the sheaves of sections of two vector bundles is given by a smooth bundle map,
if the first bundle has finite rank. -/
theorem Hom.exists_eq_ofBundleMap [FiniteDimensional ℝ F]
    (A : (ofBundle I F W).Hom (ofBundle I F' W')) : ∃ φ, A = Hom.ofBundleMap φ := by
  -- the linear maps of the fibres are continuous, because the fibres of `W` are finite-dimensional
  let a (s : M) : W s →ₗ[ℝ] W' s := A s
  have cont (s : M) : Continuous (a s) := by
    let e := (trivializationAt F W s).continuousLinearEquivAt ℝ s
      (FiberBundle.mem_baseSet_trivializationAt' s)
    have comp : Continuous (a s ∘ₗ e.symm.toLinearEquiv.toLinearMap) :=
      LinearMap.continuous_of_finiteDimensional _
    exact (comp.comp e.continuous).congr fun v ↦ congrArg (a s) (e.symm_apply_apply v)
  let φ (s : M) : W s →L[ℝ] W' s := ⟨a s, cont s⟩
  refine ⟨⟨φ, fun s₀ ↦ (contMDiffAt_hom_bundle _).mpr ⟨contMDiffAt_id, ?_⟩⟩, rfl⟩
  refine contMDiffAt_of_apply fun v ↦ ?_
  let e := trivializationAt F W s₀
  let e' := trivializationAt F' W' s₀
  have mem : s₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' s₀
  have mem' : s₀ ∈ e'.baseSet := FiberBundle.mem_baseSet_trivializationAt' s₀
  -- the section with the constant coordinates `v` and its image are smooth at `s₀`
  have smooth : (ofBundle I F W).SmoothAt (fun s ↦ e.symm s v) s₀ := by
    refine (e.contMDiffAt_section_iff mem).mpr
      (ContMDiffAt.congr_of_eventuallyEq (contMDiffAt_const (c := v)) ?_)
    exact (e.open_baseSet.eventually_mem mem).mono fun s hs ↦
      congrArg Prod.snd (e.apply_mk_symm hs v)
  refine ((e'.contMDiffAt_section_iff mem').mp (A.smoothAt smooth)).congr_of_eventuallyEq ?_
  filter_upwards [e.open_baseSet.mem_nhds mem, e'.open_baseSet.mem_nhds mem'] with s hs hs'
  exact DFunLike.congr_fun (ContinuousLinearMap.inCoordinates_eq hs hs') v

end Bundle

/-! ### Free and locally free sheaves -/

/-- An isomorphism between two sheaves of sections over an open set `U`: linear isomorphisms of the
fibres over the points of `U` under which the sections that are smooth at a point of `U` correspond
to each other. -/
structure IsoOn (U : Opens M) (F F' : SectionSheaf I M) where
  /-- The isomorphism between the fibres over a point of `U`. -/
  toLinearEquiv : ∀ s : U, F.Fibre s ≃ₗ[ℝ] F'.Fibre s
  /-- A section is smooth at a point of `U` if and only if its image is. -/
  smoothAt_iff : ∀ {σ : ∀ s, F.Fibre s} {τ : ∀ s, F'.Fibre s},
    (∀ s : U, τ s = toLinearEquiv s (σ s)) → ∀ s : U, F.SmoothAt σ s ↔ F'.SmoothAt τ s

/-- The restriction of an isomorphism to a smaller open set. -/
def IsoOn.mono {U U' : Opens M} {F F' : SectionSheaf I M} (e : IsoOn U F F') (le : U' ≤ U) :
    IsoOn U' F F' where
  toLinearEquiv s := e.toLinearEquiv ⟨s, le s.2⟩
  smoothAt_iff {σ τ} h s := by
    classical
    -- a family which agrees with the image of `σ` on `U`, hence with `τ` on `U'`
    let τ' (t : M) : F'.Fibre t := if ht : t ∈ U then e.toLinearEquiv ⟨t, ht⟩ (σ t) else 0
    have value (t : U) : τ' t = e.toLinearEquiv t (σ t) := dite_eq_left t.2
    have near : ∀ᶠ t in 𝓝 (s : M), τ t = τ' t := (U'.isOpen.eventually_mem s.2).mono fun t ht ↦
      (h ⟨t, ht⟩).trans (value ⟨t, le ht⟩).symm
    refine (e.smoothAt_iff value ⟨s, le s.2⟩).trans ?_
    exact ⟨fun smooth ↦ F'.smoothAt_congr smooth near,
      fun smooth ↦ F'.smoothAt_congr smooth (near.mono fun _ ht ↦ ht.symm)⟩

variable (I M) in
/-- The free sheaf of rank `n`: its sections are the vectors of `n` smooth functions. These are the
sections of the trivial bundle with the fibre `ℝⁿ`. -/
def free (n : ℕ) : SectionSheaf I M :=
  ofBundle I (Fin n → ℝ) (Bundle.Trivial M (Fin n → ℝ))

/-- A section of a trivial bundle is smooth at a point if and only if it is smooth at this point as
a function. -/
theorem smoothAt_trivial_iff {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {σ : M → F}
    {s : M} : (ofBundle I F (Bundle.Trivial M F)).SmoothAt σ s ↔ ContMDiffAt I 𝓘(ℝ, F) ∞ σ s :=
  contMDiffAt_section_iff s

/-- A sheaf of sections is locally free of finite rank: near every point it is isomorphic to a free
sheaf. These are the sheaves of the smooth sections of the vector bundles whose rank is finite and
locally constant. By `isLocallyFree_ofBundle` the smooth sections of a vector bundle with a fixed
model fibre of finite dimension form such a sheaf. -/
def IsLocallyFree (F : SectionSheaf I M) : Prop :=
  ∀ s₀ : M, ∃ (U : Opens M) (n : ℕ), s₀ ∈ U ∧ Nonempty (IsoOn U F (free I M n))

/-- The sheaf of the smooth sections of a vector bundle of finite rank is locally free. -/
theorem isLocallyFree_ofBundle (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (W : M → Type) [TopologicalSpace (TotalSpace F W)]
    [∀ s, TopologicalSpace (W s)] [∀ s, AddCommGroup (W s)] [∀ s, Module ℝ (W s)] [FiberBundle F W]
    [VectorBundle ℝ F W] [ContMDiffVectorBundle ∞ F W I] : (ofBundle I F W).IsLocallyFree := by
  intro s₀
  let e := trivializationAt F W s₀
  let b : F ≃L[ℝ] (Fin (Module.finrank ℝ F) → ℝ) := (Module.finBasis ℝ F).equivFunL
  refine ⟨⟨e.baseSet, e.open_baseSet⟩, Module.finrank ℝ F,
    FiberBundle.mem_baseSet_trivializationAt' s₀,
    ⟨fun s ↦ (e.linearEquivAt ℝ s s.2).trans b.toLinearEquiv, fun {σ τ} h s ↦ ?_⟩⟩
  -- near `s` the section `τ` consists of the coordinates of `σ`
  have near : ∀ᶠ t in 𝓝 (s : M), τ t = b (e ⟨t, σ t⟩).2 :=
    (e.open_baseSet.eventually_mem s.2).mono fun t ht ↦ h ⟨t, ht⟩
  refine (e.contMDiffAt_section_iff s.2).trans ?_
  refine Iff.trans ⟨fun smooth ↦ ?_, fun smooth ↦ ?_⟩ smoothAt_trivial_iff.symm
  · exact (b.contDiff.contMDiff.contMDiffAt.comp (s : M) smooth).congr_of_eventuallyEq near
  · refine (b.symm.contDiff.contMDiff.contMDiffAt.comp (s : M) smooth).congr_of_eventuallyEq ?_
    exact near.mono fun t ht ↦ ((congrArg b.symm ht).trans (b.symm_apply_apply _)).symm

end SectionSheaf

end Resolution
