module

public import GlobalResolutions.VectorFieldDerivations
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame

/-!
# Singular foliations

A singular foliation on a manifold `M` is a sheaf `𝓕` of `C^∞`-submodules of the sheaf of smooth
vector fields which is locally finitely generated and closed under the Lie bracket.

A vector field on an open set `U` is given by a family of tangent vectors `X x ∈ T_x M`, for all
points `x` of `M`, of which only the values at the points of `U` are used.

## Main definitions

* `SingularFoliation`: the singular foliations, as sheaves of vector fields. The paper uses this
  notion without a definition. In the proof of Proposition 10.3 it checks the same conditions,
  locally finitely generated and involutive.
* `SingularFoliation.vectorFields`: the module `Γ(M, 𝓕)` of the global sections.
* `SingularFoliation.derivations`: the same module as a module `𝔣` of derivations of the smooth
  functions.
* `SingularFoliation.anchor`: the linear map from `Γ(M, 𝓕)` to the derivations. It gives the
  isomorphism `SingularFoliation.vectorFieldsEquiv` from `Γ(M, 𝓕)` to `𝔣`.
* `SingularFoliation.ofAnchor`: the image of a smooth bundle map `ρ : W → TM` as a singular
  foliation.

## Main results

Here `M` is finite-dimensional and Hausdorff.

* `SingularFoliation.anchor_injective`: the anchor of `Γ(M, 𝓕)` is injective.
* `SingularFoliation.commutator_mem_derivations`: `𝔣` is closed under the commutator.
* `SingularFoliation.mem_derivations_iff`: `𝔣` consists of the derivations which are locally
  derivations along sections of `𝓕`.
-/

@[expose] public section

noncomputable section

open Bundle TopologicalSpace
open scoped ContDiff Manifold Topology

namespace GlobalResolutions

open Kernel.Bar.MCFunctions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]

/-- A **singular foliation** on `M`: a sheaf of `C^∞`-submodules of the sheaf of smooth vector
fields which is locally finitely generated and closed under the Lie bracket. The sheaf is given by
the predicate `IsSection` for its sections over the open sets. -/
structure SingularFoliation (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] where
  /-- The vectors `X x`, for the points `x` of the open set `U`, form a section over `U`. -/
  IsSection : Opens M → (∀ x : M, TangentSpace I x) → Prop
  /-- The values outside `U` are not relevant for a section over `U`. -/
  congr {U : Opens M} {X Y : ∀ x : M, TangentSpace I x} :
    IsSection U X → (∀ x ∈ U, X x = Y x) → IsSection U Y
  /-- The sections are smooth vector fields. -/
  smooth {U : Opens M} {X : ∀ x : M, TangentSpace I x} : IsSection U X → IsSmoothSection I E U X
  /-- The restrictions of sections are sections. -/
  restrict {U V : Opens M} {X : ∀ x : M, TangentSpace I x} :
    IsSection U X → V ≤ U → IsSection V X
  /-- A vector field which is a section near each point is a section. -/
  glue {U : Opens M} {X : ∀ x : M, TangentSpace I x} :
    (∀ x ∈ U, ∃ V : Opens M, x ∈ V ∧ V ≤ U ∧ IsSection V X) → IsSection U X
  /-- The zero field is a section. -/
  zero_mem (U : Opens M) : IsSection U fun _ => 0
  /-- The sum of two sections is a section. -/
  add_mem {U : Opens M} {X Y : ∀ x : M, TangentSpace I x} :
    IsSection U X → IsSection U Y → IsSection U fun x => X x + Y x
  /-- The product of a smooth function and a section is a section. -/
  smul_mem {U : Opens M} {f : M → ℝ} {X : ∀ x : M, TangentSpace I x} :
    ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U → IsSection U X → IsSection U fun x => f x • X x
  /-- Each point has an open neighbourhood `U` with finitely many sections `X i` over `U` which
  generate the sheaf on `U`: each section over an open subset of `U` is near each point of this
  subset a combination of the sections `X i` with smooth coefficients. -/
  locally_finitely_generated (x : M) : ∃ U : Opens M, x ∈ U ∧
    ∃ (n : ℕ) (X : Fin n → ∀ x : M, TangentSpace I x), (∀ i, IsSection U (X i)) ∧
      ∀ (V : Opens M) (Y : ∀ x : M, TangentSpace I x), V ≤ U → IsSection V Y →
        ∀ y ∈ V, ∃ V' : Opens M, y ∈ V' ∧ V' ≤ V ∧ ∃ f : Fin n → M → ℝ,
          (∀ i, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (f i) V') ∧ ∀ z ∈ V', Y z = ∑ i, f i z • X i z
  /-- The Lie bracket of two sections is a section. -/
  bracket_mem {U : Opens M} {X Y : ∀ x : M, TangentSpace I x} :
    IsSection U X → IsSection U Y → IsSection U (VectorField.mlieBracket I X Y)

namespace SingularFoliation

variable {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] (𝓕 : SingularFoliation I M)

/-- The module `Γ(M, 𝓕)` of the global sections of the sheaf `𝓕`. -/
def vectorFields : Submodule C^∞⟮I, M; ℝ⟯ (SmoothVectorField I M) where
  carrier := {X | 𝓕.IsSection ⊤ X}
  zero_mem' := 𝓕.zero_mem ⊤
  add_mem' hX hY := 𝓕.add_mem hX hY
  smul_mem' f _ hX := 𝓕.smul_mem f.contMDiff.contMDiffOn hX

theorem mem_vectorFields {X : SmoothVectorField I M} :
    X ∈ 𝓕.vectorFields ↔ 𝓕.IsSection ⊤ X := Iff.rfl

/-- The anchor of `Γ(M, 𝓕)`: a section is mapped to the derivation along it. -/
def anchor : 𝓕.vectorFields →ₗ[C^∞⟮I, M; ℝ⟯] Derivation ℝ C^∞⟮I, M; ℝ⟯ C^∞⟮I, M; ℝ⟯ :=
  vectorFieldDerivation ∘ₗ 𝓕.vectorFields.subtype

/-- The module `𝔣 = Γ(M, 𝓕)` as a module of derivations of the smooth functions: the derivations
along the global sections of `𝓕`. -/
def derivations : Submodule C^∞⟮I, M; ℝ⟯ (Derivation ℝ C^∞⟮I, M; ℝ⟯ C^∞⟮I, M; ℝ⟯) :=
  𝓕.vectorFields.map vectorFieldDerivation

theorem range_anchor : LinearMap.range 𝓕.anchor = 𝓕.derivations := by
  rw [anchor, LinearMap.range_comp, Submodule.range_subtype, derivations]

variable [FiniteDimensional ℝ E] [T2Space M]

/-- The anchor `Γ(M, 𝓕) → Der(C^∞(M))` is injective if `M` is finite-dimensional and Hausdorff. -/
theorem anchor_injective : Function.Injective 𝓕.anchor :=
  vectorFieldDerivation_injective.comp Subtype.val_injective

/-- On a finite-dimensional Hausdorff manifold the module `Γ(M, 𝓕)` of vector fields is the module
`𝔣` of derivations. -/
def vectorFieldsEquiv : 𝓕.vectorFields ≃ₗ[C^∞⟮I, M; ℝ⟯] 𝓕.derivations :=
  Submodule.equivMapOfInjective vectorFieldDerivation vectorFieldDerivation_injective _

theorem vectorFieldsEquiv_apply (X : 𝓕.vectorFields) :
    (𝓕.vectorFieldsEquiv X : Derivation ℝ C^∞⟮I, M; ℝ⟯ C^∞⟮I, M; ℝ⟯) = 𝓕.anchor X := rfl

/-- The module of derivations of a singular foliation on a finite-dimensional Hausdorff manifold is
closed under the commutator. -/
theorem commutator_mem_derivations : ∀ D ∈ 𝓕.derivations, ∀ D' ∈ 𝓕.derivations,
    ⁅D, D'⁆ ∈ 𝓕.derivations := by
  rintro _ ⟨X, hX, rfl⟩ _ ⟨Y, hY, rfl⟩
  exact ⟨vectorFieldBracket X Y, 𝓕.bracket_mem hX hY, vectorFieldDerivation_bracket X Y⟩

/-- Let `M` be a finite-dimensional Hausdorff manifold. The derivations along global sections of `𝓕`
are the derivations of the smooth functions which are locally derivations along sections of `𝓕`. -/
theorem mem_derivations_iff {D : Derivation ℝ C^∞⟮I, M; ℝ⟯ C^∞⟮I, M; ℝ⟯} :
    D ∈ 𝓕.derivations ↔ ∀ x₀ : M, ∃ U : Opens M, x₀ ∈ U ∧ ∃ X : ∀ x : M, TangentSpace I x,
      𝓕.IsSection U X ∧ ∀ x ∈ U, ∀ f : C^∞⟮I, M; ℝ⟯, D f x = mfderiv I 𝓘(ℝ, ℝ) f x (X x) := by
  constructor
  · rintro ⟨X, hX, rfl⟩ x₀
    exact ⟨⊤, trivial, X, hX, fun x _ f => rfl⟩
  · intro h
    obtain ⟨Y, rfl⟩ : ∃ Y : SmoothVectorField I M, vectorFieldDerivation Y = D := by
      refine exists_vectorFieldDerivation_eq fun x₀ => ?_
      obtain ⟨U, mem, X, hX, value⟩ := h x₀
      obtain ⟨Y, hY⟩ := exists_section_eventuallyEq U.isOpen (𝓕.smooth hX) mem
      refine ⟨Y, (hY.and (U.isOpen.mem_nhds mem)).mono fun x hx f => ?_⟩
      rw [value x hx.2, ← hx.1]
      rfl
    refine ⟨Y, 𝓕.glue fun x₀ _ => ?_, rfl⟩
    obtain ⟨U, mem, X, hX, value⟩ := h x₀
    exact ⟨U, mem, le_top, 𝓕.congr hX fun x hx => tangent_ext fun f => (value x hx f).symm⟩

/-! ### The image of an anchor -/

section Image

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {W : M → Type*}
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
  [TopologicalSpace (TotalSpace F W)] [FiberBundle F W] [VectorBundle ℝ F W]
  [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F W I] {ρ : ∀ x, W x →ₗ[ℝ] TangentSpace I x}

/-- Let `ρ : W → TM` be a smooth bundle map on a vector bundle with fibres of finite dimension such
that the Lie brackets of the images of smooth sections are locally images of smooth sections. Then
the image of `ρ`, as a map of sheaves, is a singular foliation. Its sections over `U` are the vector
fields which are near each point of `U` the image of a smooth section of `W`. -/
def ofAnchor (hρ : IsSmoothBundleMap I F E ρ)
    (bracket : ∀ (U : Opens M) (s t : ∀ x, W x), IsSmoothSection I F U s → IsSmoothSection I F U t →
      IsLocallyImage I F (sheafMap ρ) U
        (VectorField.mlieBracket I (fun x => ρ x (s x)) fun x => ρ x (t x))) :
    SingularFoliation I M where
  IsSection := IsLocallyImage I F (sheafMap ρ)
  congr h eq := h.congr eq
  smooth h := h.isSmoothSection hρ
  restrict h le := h.mono le
  glue h := .of_forall_exists h
  zero_mem _ := isLocallyImage_zero
  add_mem h h' := h.add h'
  smul_mem hf h := h.smul hf
  locally_finitely_generated x := by
    let e := trivializationAt F W x
    let b := Module.finBasis ℝ F
    refine ⟨⟨e.baseSet, e.open_baseSet⟩, mem_baseSet_trivializationAt F W x, _,
      fun i y => ρ y (e.localFrame b i y),
      fun i => isLocallyImage_map (e.contMDiffOn_localFrame_baseSet ∞ b i),
      fun V Y le hY y hy => ?_⟩
    obtain ⟨V', mem, le', t, ht, value⟩ := hY y hy
    refine ⟨V', mem, le', fun i z => e.localFrameCoeff I b i z (t z), fun i =>
      contMDiffOn_localFrameCoeff b V'.isOpen (le'.trans le) ht i, fun z hz => ?_⟩
    refine (value z hz).symm.trans ((congrArg (ρ z)
      (e.eq_sum_localFrameCoeff_smul (I := I) (b := b) (le (le' hz)))).trans ?_)
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul (ρ z) _ _
  bracket_mem {U X Y} hX hY := .of_forall_exists fun x hx => by
    obtain ⟨V, mem, le, s, hs, value⟩ := hX x hx
    obtain ⟨V', mem', -, t, ht, value'⟩ := hY x hx
    refine ⟨V ⊓ V', ⟨mem, mem'⟩, inf_le_left.trans le, (bracket (V ⊓ V') s t (hs.mono inf_le_left)
      (ht.mono inf_le_right)).congr fun y hy => ?_⟩
    exact Filter.EventuallyEq.mlieBracket_vectorField_eq
      (Filter.mem_of_superset (V.isOpen.mem_nhds hy.1) value)
      (Filter.mem_of_superset (V'.isOpen.mem_nhds hy.2) value')

end Image

end SingularFoliation

end GlobalResolutions
