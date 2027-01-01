module

public import Resolution.Quadratic.Geometric
public import Resolution.Quadratic.Pullback
public import Resolution.Quadratic.Restriction
public import Resolution.Quadratic.Values
public import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
public import Mathlib.Geometry.Manifold.ContMDiffMap
public import Mathlib.Geometry.Manifold.VectorBundle.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Sections of the exterior powers over the total space of a vector bundle

Let `W → S` be a smooth real vector bundle of finite rank over a manifold, with the projection
`π : Tot W → S`. The terms of the exterior dg model of Proposition 9.3 are the pulled-back bundles
`π^*⋀ᵖ W`, `p ≥ 2`, over the total space. This file defines the module of their smooth sections over
the algebra of smooth functions on the total space.

A smooth map from an open subset of a normed space to the domain of a trivialization pulls back
functions and sections to the trivial bundle, where the sections are the elements of `exteriorTail`.
This is used for the charts of the bundle and for the single fibres. A function or a section is
determined by its restrictions to the fibres (`toFibre_ext`, `toFibreSection_ext`), and it is smooth
if it is smooth in the charts (`exists_toFibre_eq`, `exists_toFibreSection_eq`).
-/

@[expose] public section

noncomputable section

open Bundle MvPolynomial TopologicalSpace
open scoped ContDiff Manifold Matrix

namespace Resolution

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Type} [TopologicalSpace S]
  [ChartedSpace E S] (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] (W : S → Type)
  [∀ s, AddCommGroup (W s)] [∀ s, Module ℝ (W s)] [∀ s, TopologicalSpace (W s)]
  [TopologicalSpace (TotalSpace F W)] [FiberBundle F W] [VectorBundle ℝ F W]

/-- The algebra of smooth real functions on the total space of the bundle `W`. -/
abbrev TotalFunction : Type := C^∞⟮𝓘(ℝ, E).prod 𝓘(ℝ, F), TotalSpace F W; ℝ⟯

variable {F W} in
/-- A section of the pull-back of the exterior algebra bundle of `W` to the total space is smooth if
its components in the trivializations of `W` are smooth functions. -/
def SmoothExterior (a : ∀ x : TotalSpace F W, ExteriorAlgebra ℝ (W x.proj)) : Prop :=
  ∀ (e : Trivialization F (π F W)) [MemTrivializationAtlas e]
    (ℓ : Module.Dual ℝ (ExteriorAlgebra ℝ F)),
    ContMDiffOn (𝓘(ℝ, E).prod 𝓘(ℝ, F)) 𝓘(ℝ, ℝ) ∞
      (fun x ↦ ℓ (ExteriorAlgebra.map (e.linearMapAt ℝ x.proj) (a x))) e.source

/-- The smooth sections over the total space of the pull-backs of the exterior powers of `W` of
degree at least two. -/
def exteriorSections : AddSubgroup (∀ x : TotalSpace F W, ExteriorAlgebra ℝ (W x.proj)) where
  carrier := {a | (∀ x, a x ∈ ⨆ i : ℕ, ⋀[ℝ]^(i + 2) (W x.proj)) ∧ SmoothExterior E a}
  add_mem' := fun {a b} ha hb ↦ ⟨fun x ↦ add_mem (ha.1 x) (hb.1 x), fun e _ ℓ ↦
    ((ha.2 e ℓ).add (hb.2 e ℓ)).congr fun x _ ↦ by simp only [Pi.add_apply, map_add]⟩
  zero_mem' := ⟨fun x ↦ zero_mem _, fun e _ ℓ ↦
    (contMDiffOn_const (c := (0 : ℝ))).congr fun x _ ↦ by simp only [Pi.zero_apply, map_zero]⟩
  neg_mem' := fun {a} ha ↦ ⟨fun x ↦ neg_mem (ha.1 x), fun e _ ℓ ↦
    (ha.2 e ℓ).neg.congr fun x _ ↦ by simp only [Pi.neg_apply, map_neg]⟩

/-- The multiplication of a section by a smooth function on the total space. -/
instance : SMul (TotalFunction E F W) (exteriorSections E F W) where
  smul h a := ⟨fun x ↦ h x • a.1 x, fun x ↦ Submodule.smul_mem _ _ (a.2.1 x), fun e _ ℓ ↦
    (h.contMDiff.contMDiffOn.mul (a.2.2 e ℓ)).congr fun x _ ↦ by
      simp only [map_smul, smul_eq_mul, Pi.mul_apply]⟩

variable {E F W}

@[simp] theorem exteriorSections_smul_apply (h : TotalFunction E F W) (a : exteriorSections E F W)
    (x : TotalSpace F W) : (h • a).1 x = h x • a.1 x := rfl

@[simp] theorem exteriorSections_add_apply (a b : exteriorSections E F W) (x : TotalSpace F W) :
    (a + b).1 x = a.1 x + b.1 x := rfl

theorem exteriorSections_ext {a b : exteriorSections E F W} (h : ∀ x, a.1 x = b.1 x) : a = b :=
  Subtype.ext (funext h)

instance : Module (TotalFunction E F W) (exteriorSections E F W) where
  one_smul a := exteriorSections_ext fun x ↦ one_smul ℝ (a.1 x)
  mul_smul h k a := exteriorSections_ext fun x ↦ mul_smul (h x) (k x) (a.1 x)
  smul_zero h := exteriorSections_ext fun x ↦ smul_zero (h x)
  smul_add h a b := exteriorSections_ext fun x ↦ smul_add (h x) (a.1 x) (b.1 x)
  add_smul h k a := exteriorSections_ext fun x ↦ add_smul (h x) (k x) (a.1 x)
  zero_smul a := exteriorSections_ext fun x ↦ zero_smul ℝ (a.1 x)

/-! ### Frames of the fibres -/

variable [FiniteDimensional ℝ F]

variable (F) in
/-- The coordinates of the model fibre with respect to a basis. -/
def modelCoordinates : F ≃L[ℝ] Coord (Module.finrank ℝ F) := (Module.finBasis ℝ F).equivFunL

/-- The components of the vectors of a fibre in the frame that is given by a trivialization. -/
def frameMap (e : Trivialization F (π F W)) [MemTrivializationAtlas e] (s : S) :
    W s →ₗ[ℝ] Coord (Module.finrank ℝ F) :=
  (modelCoordinates F).toLinearMap ∘ₗ e.linearMapAt ℝ s

/-- The vector of a fibre with given components in the frame that is given by a trivialization. -/
def coframeMap (e : Trivialization F (π F W)) [MemTrivializationAtlas e] (s : S) :
    Coord (Module.finrank ℝ F) →ₗ[ℝ] W s :=
  e.symmₗ ℝ s ∘ₗ (modelCoordinates F).symm.toLinearMap

variable {e : Trivialization F (π F W)} [MemTrivializationAtlas e] {s : S}

theorem frameMap_coframeMap (hs : s ∈ e.baseSet) (y : Coord (Module.finrank ℝ F)) :
    frameMap e s (coframeMap e s y) = y := by
  change modelCoordinates F (e.linearMapAt ℝ s (e.symmₗ ℝ s ((modelCoordinates F).symm y))) = y
  rw [e.linearMapAt_symmₗ hs, ContinuousLinearEquiv.apply_symm_apply]

theorem coframeMap_frameMap (hs : s ∈ e.baseSet) (w : W s) :
    coframeMap e s (frameMap e s w) = w := by
  change e.symmₗ ℝ s ((modelCoordinates F).symm (modelCoordinates F (e.linearMapAt ℝ s w))) = w
  rw [ContinuousLinearEquiv.symm_apply_apply, e.symmₗ_linearMapAt hs]

theorem frameMap_apply (hs : s ∈ e.baseSet) (w : W s) :
    frameMap e s w = modelCoordinates F (e ⟨s, w⟩).2 := by
  change modelCoordinates F (e.linearMapAt ℝ s w) = _
  rw [e.coe_linearMapAt_of_mem hs]

/-- The exterior elements of a fibre and their components correspond to each other. -/
theorem map_coframeMap_frameMap (hs : s ∈ e.baseSet) (a : ExteriorAlgebra ℝ (W s)) :
    ExteriorAlgebra.map (coframeMap e s) (ExteriorAlgebra.map (frameMap e s) a) = a := by
  have : coframeMap e s ∘ₗ frameMap e s = LinearMap.id :=
    LinearMap.ext (coframeMap_frameMap hs)
  rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, this, ExteriorAlgebra.map_id]
  rfl

theorem map_frameMap_coframeMap (hs : s ∈ e.baseSet)
    (a : ExteriorAlgebra ℝ (Coord (Module.finrank ℝ F))) :
    ExteriorAlgebra.map (frameMap e s) (ExteriorAlgebra.map (coframeMap e s) a) = a := by
  have : frameMap e s ∘ₗ coframeMap e s = LinearMap.id :=
    LinearMap.ext (frameMap_coframeMap hs)
  rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, this, ExteriorAlgebra.map_id]
  rfl

/-- Linear maps preserve the exterior powers. -/
theorem map_mem_exteriorPower {M N : Type} [AddCommGroup M] [Module ℝ M] [AddCommGroup N]
    [Module ℝ N] (f : M →ₗ[ℝ] N) {k : ℕ} {a : ExteriorAlgebra ℝ M} (ha : a ∈ ⋀[ℝ]^k M) :
    ExteriorAlgebra.map f a ∈ ⋀[ℝ]^k N := by
  rw [← exteriorHom_eq_map]
  exact exteriorHom_mem _ ha

/-- Linear maps preserve the exterior elements without components of degree zero and one. -/
theorem map_mem_iSup {M N : Type} [AddCommGroup M] [Module ℝ M] [AddCommGroup N]
    [Module ℝ N] (f : M →ₗ[ℝ] N) {a : ExteriorAlgebra ℝ M} (ha : a ∈ ⨆ i : ℕ, ⋀[ℝ]^(i + 2) M) :
    ExteriorAlgebra.map f a ∈ ⨆ i : ℕ, ⋀[ℝ]^(i + 2) N := by
  induction ha using Submodule.iSup_induction' with
  | mem i a ha => exact Submodule.mem_iSup_of_mem i (map_mem_exteriorPower f ha)
  | zero => rw [map_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb

theorem map_mem_exteriorTail {M : Type} [AddCommGroup M] [Module ℝ M] {n : ℕ}
    (f : M →ₗ[ℝ] (Fin n → ℝ)) {a : ExteriorAlgebra ℝ M} (ha : a ∈ ⨆ i : ℕ, ⋀[ℝ]^(i + 2) M) :
    ExteriorAlgebra.map f a ∈ exteriorTail ℝ n := map_mem_iSup f ha

/-! ### Parametrizations -/

variable (E F W) in
/-- A smooth map from an open subset of a normed space `E'` to the part of the base over which a
given trivialization of the bundle is defined. It need not be injective. It defines a map from the
trivial bundle over the open set to the bundle. -/
structure Parametrization (E' : Type) [NormedAddCommGroup E'] [NormedSpace ℝ E'] where
  /-- The trivialization. -/
  triv : Trivialization F (π F W)
  [mem : MemTrivializationAtlas triv]
  /-- The open set. -/
  domain : Opens E'
  /-- The map to the base of the bundle. -/
  base : E' → S
  smooth : ContMDiffOn 𝓘(ℝ, E') 𝓘(ℝ, E) ∞ base domain
  maps : ∀ z ∈ domain, base z ∈ triv.baseSet

namespace Parametrization

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] (κ : Parametrization E F W E')

instance : MemTrivializationAtlas κ.triv := κ.mem

/-- The map from the trivial bundle to the total space. -/
abbrev point (p : E' × Coord (Module.finrank ℝ F)) : TotalSpace F W :=
  ⟨κ.base p.1, coframeMap κ.triv (κ.base p.1) p.2⟩

theorem point_mem_source {p : E' × Coord (Module.finrank ℝ F)}
    (hp : p ∈ tube κ.domain (Module.finrank ℝ F)) : κ.point p ∈ κ.triv.source :=
  κ.triv.mem_source.mpr (κ.maps _ hp)

variable [ContMDiffVectorBundle ∞ F W 𝓘(ℝ, E)]

theorem contMDiffOn_point : ContMDiffOn 𝓘(ℝ, E' × Coord (Module.finrank ℝ F))
    (𝓘(ℝ, E).prod 𝓘(ℝ, F)) ∞ κ.point (tube κ.domain (Module.finrank ℝ F)) := by
  have maps : ∀ p ∈ tube κ.domain (Module.finrank ℝ F),
      (κ.base p.1, (modelCoordinates F).symm p.2) ∈ κ.triv.target :=
    fun p hp ↦ κ.triv.mem_target.mpr (κ.maps _ hp)
  have smooth : ContMDiffOn 𝓘(ℝ, E' × Coord (Module.finrank ℝ F)) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) ∞
      (fun p : E' × Coord (Module.finrank ℝ F) ↦ (κ.base p.1, (modelCoordinates F).symm p.2))
      (tube κ.domain (Module.finrank ℝ F)) :=
    (κ.smooth.comp contDiff_fst.contMDiff.contMDiffOn fun _ hp ↦ hp).prodMk
      ((modelCoordinates F).symm.contDiff.comp contDiff_snd).contMDiff.contMDiffOn
  refine (κ.triv.contMDiffOn_symm.comp smooth maps).congr fun p hp ↦ ?_
  refine Eq.trans ?_ (κ.triv.mk_symm (κ.maps _ hp) _)
  exact congrArg (TotalSpace.mk _) (κ.triv.symmₗ_apply (κ.maps _ hp) _)

/-- The pull-back of the smooth functions on the total space to the trivial bundle. -/
def pullFun : TotalFunction E F W →ₐ[ℝ] smoothOn (tube κ.domain (Module.finrank ℝ F)) where
  toFun h := ⟨fun p ↦ h (κ.point p), fun p ↦ h (κ.point p),
    contMDiffOn_iff_contDiffOn.mp (h.contMDiff.comp_contMDiffOn κ.contMDiffOn_point), fun _ ↦ rfl⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

@[simp] theorem pullFun_apply (h : TotalFunction E F W)
    (p : tube κ.domain (Module.finrank ℝ F)) : (κ.pullFun h).1 p = h (κ.point p) := rfl

/-- The components of a smooth section in the frame that is given by the trivialization are the
values of an element of `exteriorTail`. -/
theorem exists_pullSection (a : exteriorSections E F W) :
    ∃ b : exteriorTail (smoothOn (tube κ.domain (Module.finrank ℝ F))) (Module.finrank ℝ F),
      ∀ p, (tailAt p b : ExteriorAlgebra ℝ (Coord (Module.finrank ℝ F))) =
        ExteriorAlgebra.map (frameMap κ.triv (κ.base p.1.1)) (a.1 (κ.point p)) := by
  let α (p : tube κ.domain (Module.finrank ℝ F)) : exteriorTail ℝ (Module.finrank ℝ F) :=
    ⟨ExteriorAlgebra.map (frameMap κ.triv (κ.base p.1.1)) (a.1 (κ.point p)),
      map_mem_exteriorTail (frameMap κ.triv (κ.base p.1.1)) (a.2.1 (κ.point p))⟩
  have smooth (ℓ : Module.Dual ℝ (ExteriorAlgebra ℝ (Coord (Module.finrank ℝ F)))) :
      (fun p ↦ ℓ (α p)) ∈ smoothOn (tube κ.domain (Module.finrank ℝ F)) := by
    let ℓ' : Module.Dual ℝ (ExteriorAlgebra ℝ F) :=
      ℓ ∘ₗ (ExteriorAlgebra.map (modelCoordinates F).toLinearMap).toLinearMap
    let f (p : E' × Coord (Module.finrank ℝ F)) : ℝ :=
      ℓ' (ExteriorAlgebra.map (κ.triv.linearMapAt ℝ (κ.point p).proj) (a.1 (κ.point p)))
    have hf : ContMDiffOn 𝓘(ℝ, E' × Coord (Module.finrank ℝ F)) 𝓘(ℝ, ℝ) ∞ f
        (tube κ.domain (Module.finrank ℝ F)) :=
      (a.2.2 κ.triv ℓ').comp κ.contMDiffOn_point fun p hp ↦ κ.point_mem_source hp
    refine ⟨f, contMDiffOn_iff_contDiffOn.mp hf, fun p ↦ congrArg ℓ ?_⟩
    exact DFunLike.congr_fun (ExteriorAlgebra.map_comp_map (κ.triv.linearMapAt ℝ (κ.base p.1.1))
      (modelCoordinates F).toLinearMap) (a.1 (κ.point p))
  obtain ⟨b, hb⟩ := exists_tailAt_eq smooth
  exact ⟨b, fun p ↦ congrArg Subtype.val (hb p)⟩

/-- The pull-back of the sections to the trivial bundle, described by the components in the frame
that is given by the trivialization. -/
def pullSection : exteriorSections E F W →ₛₗ[
      (κ.pullFun : TotalFunction E F W →+* smoothOn (tube κ.domain (Module.finrank ℝ F)))]
    exteriorTail (smoothOn (tube κ.domain (Module.finrank ℝ F))) (Module.finrank ℝ F) where
  toFun a := (κ.exists_pullSection a).choose
  map_add' a b := tailAt_ext fun p ↦ Subtype.ext <| by
    rw [map_add, Submodule.coe_add, (κ.exists_pullSection _).choose_spec,
      (κ.exists_pullSection _).choose_spec, (κ.exists_pullSection _).choose_spec]
    exact map_add (ExteriorAlgebra.map (frameMap κ.triv (κ.base p.1.1))) _ _
  map_smul' h a := tailAt_ext fun p ↦ Subtype.ext <| by
    rw [map_smulₛₗ, Submodule.coe_smul, (κ.exists_pullSection _).choose_spec,
      (κ.exists_pullSection _).choose_spec]
    exact map_smul (ExteriorAlgebra.map (frameMap κ.triv (κ.base p.1.1))) (h (κ.point p)) _

/-- The values of the pull-back of a section are the components of the values of the section. -/
theorem coe_tailAt_pullSection (a : exteriorSections E F W)
    (p : tube κ.domain (Module.finrank ℝ F)) :
    (tailAt p (κ.pullSection a) : ExteriorAlgebra ℝ (Coord (Module.finrank ℝ F))) =
      ExteriorAlgebra.map (frameMap κ.triv (κ.base p.1.1)) (a.1 (κ.point p)) :=
  (κ.exists_pullSection a).choose_spec p

end Parametrization

end Resolution
