module

public import Resolution.Bundle.Stalk
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.Topology.VectorBundle.FiniteDimensional

/-!
# The groups Tor of the stalks of the quadratic-orbit foliation over a vector bundle

Let `W` be a smooth real vector bundle of rank `n` over a finite-dimensional `σ`-compact Hausdorff
manifold `S`, and let `B` be a smooth family of symmetric bilinear forms of corank at most one on
the fibres. For a point `s` of the base let `𝒜_x` be the ring of the germs at the point `x = (s, 0)`
of the smooth functions on the total space, and let `ℬ_s` be the ring of the germs at `s` of the
smooth functions on the base. The restriction to the zero section is a homomorphism `𝒜_x → ℬ_s`
(`restrictGerm`). The stalk at `s` of the sheaf of the smooth sections of `⋀ᵖ W` is the `ℬ_s`-module
`exteriorPowerStalk E F W p s`. For `p ≥ 2` it is a free module whose rank is the binomial
coefficient of `n` and `p` (`nonempty_exteriorPowerStalk_equiv`).

Theorem 9.1 says that the sheaf `Torᵢ(ℬ, 𝓕_B)` on the zero section is isomorphic to the sheaf of the
sections of `⋀ⁱ⁺² W`, and that it is zero for `i > n - 2`. This file proves the corresponding
statement for the stalks at every point `s`: the group `Torᵢ(ℬ_s, (𝓕_B)_x)` over `𝒜_x` is isomorphic
to the stalk at `s` of the sheaf of the sections of `⋀ⁱ⁺² W` (`FibreForm.tor_foliationStalk`), and
it is zero for `i > n - 2` (`FibreForm.isZero_tor_foliationStalk`). The statement for the modules of
global sections is `FibreForm.tor_foliation`. In both cases the differentials of the resolution
vanish after the restriction to the zero section.

The theorems say that isomorphisms exist. They do not say that the isomorphisms at different points
and the one for the global sections are compatible with each other, so an isomorphism of the two
sheaves is not stated.

The statements on the stalks only depend on the restriction of the bundle to a neighborhood of `s`.
The base is assumed to be `σ`-compact because the proofs start from the global resolution.
-/

@[expose] public section

noncomputable section

open Bundle CategoryTheory Filter TopologicalSpace Topology
open scoped ContDiff Manifold TensorProduct

namespace Resolution

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Type} [TopologicalSpace S]
  [ChartedSpace E S] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {W : S → Type}
  [∀ s, AddCommGroup (W s)] [∀ s, Module ℝ (W s)] [∀ s, TopologicalSpace (W s)]
  [TopologicalSpace (TotalSpace F W)] [FiberBundle F W] [VectorBundle ℝ F W]

/-! ### Restriction of germs to the zero section -/

variable (F W) in
/-- The zero section is continuous at every point `s` of the base. -/
theorem tendsto_zeroSection (s : S) :
    Tendsto (fun t : S ↦ (⟨t, 0⟩ : TotalSpace F W)) (𝓝 s) (𝓝 ⟨s, 0⟩) :=
  (Trivialization.continuous_zeroSection ℝ (F := F) (E := W)).continuousAt

variable (E F W) in
/-- The restriction to the zero section of the germs at the point `(s, 0)` of smooth functions on
the total space. The values are germs at `s` of smooth functions on the base. -/
def restrictGerm (s : S) : TotalGerm E (⟨s, 0⟩ : TotalSpace F W) →+* ManifoldGerm 𝓘(ℝ, E) s where
  toFun g := ⟨g.1.compTendsto _ (tendsto_zeroSection F W s), by
    obtain ⟨_, f, hf, rfl⟩ := g
    refine ⟨fun t ↦ f ⟨t, 0⟩, ?_, rfl⟩
    filter_upwards [(tendsto_zeroSection F W s).eventually hf] with t ht
    exact ht.comp t (contMDiff_zeroSection ℝ W).contMDiffAt⟩
  map_one' := rfl
  map_mul' g g' := by
    obtain ⟨_, f, -, rfl⟩ := g
    obtain ⟨_, f', -, rfl⟩ := g'
    rfl
  map_zero' := rfl
  map_add' g g' := by
    obtain ⟨_, f, -, rfl⟩ := g
    obtain ⟨_, f', -, rfl⟩ := g'
    rfl

/-- Every germ at `s` of a smooth function on the base is the restriction to the zero section of a
germ at `(s, 0)`, for example of the germ of the function that is constant along the fibres. -/
theorem restrictGerm_surjective (s : S) : Function.Surjective (restrictGerm E F W s) := by
  rintro ⟨_, f, hf, rfl⟩
  refine ⟨⟨_, fun x ↦ f x.proj, ?_, rfl⟩, Subtype.ext rfl⟩
  filter_upwards [(FiberBundle.continuous_proj F W).continuousAt.eventually hf] with x hx
  exact hx.comp x (Bundle.contMDiff_proj W).contMDiffAt

/-- The germs at `s` of smooth functions on the base form an algebra over the germs at `(s, 0)` of
smooth functions on the total space: a germ on the total space acts by the multiplication with its
restriction to the zero section. -/
instance zeroGermAlgebra (s : S) :
    Algebra (TotalGerm E (⟨s, 0⟩ : TotalSpace F W)) (ManifoldGerm 𝓘(ℝ, E) s) :=
  (restrictGerm E F W s).toAlgebra

/-- The restriction of germs to the zero section is compatible with the restriction of functions. -/
theorem algebraMap_zeroGerm_algebraMap (s : S) (r : TotalFunction E F W) :
    algebraMap (TotalGerm E (⟨s, 0⟩ : TotalSpace F W)) (ManifoldGerm 𝓘(ℝ, E) s)
      (algebraMap (TotalFunction E F W) _ r) =
        algebraMap C^∞⟮𝓘(ℝ, E), S; ℝ⟯ (ManifoldGerm 𝓘(ℝ, E) s)
          (algebraMap (TotalFunction E F W) C^∞⟮𝓘(ℝ, E), S; ℝ⟯ r) := rfl

/-- If a smooth function vanishes on the zero section, then the restriction of its germ at `(s, 0)`
to the zero section is zero. -/
theorem algebraMap_mem_ker_zeroGerm (s : S) {r : TotalFunction E F W} (hr : r ∈ zeroIdeal E F W) :
    algebraMap (TotalFunction E F W) (TotalGerm E (⟨s, 0⟩ : TotalSpace F W)) r ∈
      RingHom.ker (algebraMap (TotalGerm E (⟨s, 0⟩ : TotalSpace F W))
        (ManifoldGerm 𝓘(ℝ, E) s)) := by
  rw [RingHom.mem_ker, algebraMap_zeroGerm_algebraMap, RingHom.mem_ker.mp hr, map_zero]

/-- The smooth functions on the total space act on the germs at `s` of smooth functions on the base
by the multiplication with their restriction to the zero section. -/
instance zeroGermFunctionAlgebra (s : S) :
    Algebra (TotalFunction E F W) (ManifoldGerm 𝓘(ℝ, E) s) :=
  ((algebraMap C^∞⟮𝓘(ℝ, E), S; ℝ⟯ (ManifoldGerm 𝓘(ℝ, E) s)).comp
    (algebraMap (TotalFunction E F W) C^∞⟮𝓘(ℝ, E), S; ℝ⟯)).toAlgebra

instance (s : S) : IsScalarTower (TotalFunction E F W) (TotalGerm E (⟨s, 0⟩ : TotalSpace F W))
    (ManifoldGerm 𝓘(ℝ, E) s) :=
  .of_algebraMap_eq fun r ↦ (algebraMap_zeroGerm_algebraMap s r).symm

/-! ### The stalks of the exterior powers -/

variable (E F W) in
/-- The module of the smooth sections of `⋀ᵖ W` over the base that vanish near the point `s`. -/
def exteriorPowerVanishing (p : ℕ) (s : S) :
    Submodule C^∞⟮𝓘(ℝ, E), S; ℝ⟯ (exteriorPowerSections E F W p) where
  carrier := {b | ∀ᶠ t in 𝓝 s, b.1 t = 0}
  add_mem' := by
    intro b c hb hc
    filter_upwards [hb, hc] with t h h'
    rw [exteriorPowerSections_add_apply, h, h', add_zero]
  zero_mem' := .of_forall fun _ ↦ rfl
  smul_mem' θ b hb := by
    filter_upwards [hb] with t h
    rw [exteriorPowerSections_smul_apply, h, smul_zero]

variable (E F W) in
/-- The quotient of the module of the smooth sections of `⋀ᵖ W` over the base in which two sections
are identified if they agree near the point `s`. If the base is a finite-dimensional Hausdorff
manifold, then this is the stalk at `s` of the sheaf of the smooth sections of `⋀ᵖ W`: there are
smooth bump functions, so the germ at `s` of a section over a neighborhood of `s` is the germ of a
section over the whole base (`exists_exteriorPowerSections_eventually_eq`). In this case it is the
localization of the module of the sections over the base (`isBaseChange_exteriorPowerStalk`). -/
abbrev exteriorPowerStalk (p : ℕ) (s : S) : Type :=
  exteriorPowerSections E F W p ⧸ exteriorPowerVanishing E F W p s

variable {p : ℕ} {s : S}

/-- The functions that vanish near `s` annihilate the stalks at `s`. -/
theorem isTorsionBySet_exteriorPowerStalk : Module.IsTorsionBySet C^∞⟮𝓘(ℝ, E), S; ℝ⟯
    (exteriorPowerStalk E F W p s)
    (RingHom.ker (algebraMap C^∞⟮𝓘(ℝ, E), S; ℝ⟯ (ManifoldGerm 𝓘(ℝ, E) s))) := by
  rintro q ⟨θ, hθ⟩
  obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective _ q
  refine (Submodule.Quotient.mk_eq_zero _).mpr ?_
  filter_upwards [algebraMap_manifoldGerm_eq_zero_iff.mp hθ] with t ht
  exact (congrArg (· • b.1 t) ht).trans (zero_smul ℝ _)

/-- The germ at `s` of the restriction to the zero section of a smooth section of `π^*⋀ⁱ⁺² W` over
the total space. -/
def restrictSectionGerm (i : ℕ) (s : S) :
    exteriorPart E F W i →ₗ[TotalFunction E F W] exteriorPowerStalk E F W (i + 2) s :=
  (exteriorPowerVanishing E F W (i + 2) s).mkQ.restrictScalars (TotalFunction E F W) ∘ₗ
    restrictSection i

variable [FiniteDimensional ℝ E] [T2Space S] [IsManifold 𝓘(ℝ, E) ∞ S]

/-- Let `b` be a smooth section of `⋀ᵖ W` over an open subset `U` of the base. Near every point of
`U` it agrees with a smooth section over the whole base. -/
theorem exists_exteriorPowerSections_eventually_eq {U : Set S} (hU : IsOpen U)
    {b : ∀ t, ExteriorAlgebra ℝ (W t)} (mem : ∀ t ∈ U, b t ∈ ⋀[ℝ]^p (W t))
    (smooth : ∀ (e : Trivialization F (π F W)) [MemTrivializationAtlas e]
      (ℓ : Module.Dual ℝ (ExteriorAlgebra ℝ F)), ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞
        (fun t ↦ ℓ (ExteriorAlgebra.map (e.linearMapAt ℝ t) (b t))) (U ∩ e.baseSet))
    (hs : s ∈ U) : ∃ c : exteriorPowerSections E F W p, ∀ᶠ t in 𝓝 s, c.1 t = b t := by
  obtain ⟨χ, one, hχ⟩ := exists_bump 𝓘(ℝ, E) (hU.mem_nhds hs)
  have mem' (t : S) : χ t • b t ∈ ⋀[ℝ]^p (W t) := by
    by_cases h : t ∈ tsupport χ
    · exact Submodule.smul_mem _ _ (mem t (hχ h))
    · rw [image_eq_zero_of_notMem_tsupport h, zero_smul]
      exact zero_mem _
  refine ⟨⟨fun t ↦ χ t • b t, mem', fun e _ ℓ t ht ↦ ContMDiffAt.contMDiffWithinAt ?_⟩, ?_⟩
  · by_cases h : t ∈ tsupport χ
    · refine (χ.contMDiff.contMDiffAt.mul ((smooth e ℓ).contMDiffAt
        ((hU.inter e.open_baseSet).mem_nhds ⟨hχ h, ht⟩))).congr_of_eventuallyEq
          (.of_forall fun t ↦ ?_)
      change ℓ (ExteriorAlgebra.map _ (χ t • b t)) = χ t * _
      rw [map_smul, map_smul, smul_eq_mul]
    · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds h] with t ht
      rw [image_eq_zero_of_notMem_tsupport ht, zero_smul, map_zero, map_zero]
  · filter_upwards [one] with t ht
    exact (congrArg (· • b t) ht).trans (one_smul ℝ _)

/-- The stalk at `s` of the sheaf of the smooth sections of `⋀ᵖ W` is a module over the ring of the
germs at `s` of smooth functions. -/
instance exteriorPowerStalkModule (p : ℕ) (s : S) :
    Module (ManifoldGerm 𝓘(ℝ, E) s) (exteriorPowerStalk E F W p s) :=
  let := (isTorsionBySet_exteriorPowerStalk (E := E) (F := F) (W := W) (p := p) (s := s)).module
  Module.compHom _ (RingHom.quotientKerEquivOfSurjective
    (algebraMap_manifoldGerm_surjective (I := 𝓘(ℝ, E)) (x := s))).symm.toRingHom

/-- The product of the germs of a smooth function and of a section is the germ of the product. -/
theorem algebraMap_smul_exteriorPowerStalk (θ : C^∞⟮𝓘(ℝ, E), S; ℝ⟯)
    (q : exteriorPowerStalk E F W p s) :
    algebraMap C^∞⟮𝓘(ℝ, E), S; ℝ⟯ (ManifoldGerm 𝓘(ℝ, E) s) θ • q = θ • q := by
  let := (isTorsionBySet_exteriorPowerStalk (E := E) (F := F) (W := W) (p := p) (s := s)).module
  let e := RingHom.quotientKerEquivOfSurjective
    (algebraMap_manifoldGerm_surjective (I := 𝓘(ℝ, E)) (x := s))
  have value : e.symm (algebraMap C^∞⟮𝓘(ℝ, E), S; ℝ⟯ (ManifoldGerm 𝓘(ℝ, E) s) θ) =
      Ideal.Quotient.mk _ θ := e.symm_apply_eq.mpr rfl
  exact congrArg (· • q) value

instance (p : ℕ) (s : S) : IsScalarTower C^∞⟮𝓘(ℝ, E), S; ℝ⟯ (ManifoldGerm 𝓘(ℝ, E) s)
    (exteriorPowerStalk E F W p s) :=
  .of_algebraMap_smul algebraMap_smul_exteriorPowerStalk

/-- The stalk at `s` of the sheaf of the smooth sections of `⋀ᵖ W` is the base change of the module
of the sections over the whole base to the ring of the germs at `s`. In other words, it is the
localization of this module at the maximal ideal of the functions that vanish at `s`. -/
theorem isBaseChange_exteriorPowerStalk (p : ℕ) (s : S) :
    IsBaseChange (ManifoldGerm 𝓘(ℝ, E) s) (exteriorPowerVanishing E F W p s).mkQ := by
  refine isBaseChange_of_surjective algebraMap_manifoldGerm_surjective
    (Submodule.mkQ_surjective _) fun b hb ↦ ?_
  have near : ∀ᶠ t in 𝓝 s, b.1 t = 0 := (Submodule.Quotient.mk_eq_zero _).mp hb
  obtain ⟨χ, one, hχ⟩ := exists_bump 𝓘(ℝ, E) near
  have zero : χ • b = 0 := exteriorPowerSections_ext fun t ↦ by
    change χ t • b.1 t = 0
    by_cases h : χ t = 0
    · rw [h, zero_smul]
    · rw [show b.1 t = 0 from hχ (subset_tsupport _ h), smul_zero]
  have eq : b = (1 - χ) • b := by rw [sub_smul, one_smul, zero, sub_zero]
  rw [eq]
  refine Submodule.smul_mem_smul (RingHom.mem_ker.mpr
    (algebraMap_manifoldGerm_eq_zero_iff.mpr ?_)) trivial
  filter_upwards [one] with t ht
  change 1 - χ t = 0
  rw [ht, sub_self]

/-- The stalk at `s` of the sheaf of the smooth sections of `⋀ᵖ W` is a module over the ring of the
germs at `(s, 0)` of smooth functions on the total space: a germ acts by the multiplication with its
restriction to the zero section. -/
instance zeroStalkModule (p : ℕ) (s : S) :
    Module (TotalGerm E (⟨s, 0⟩ : TotalSpace F W)) (exteriorPowerStalk E F W p s) :=
  Module.compHom _ (restrictGerm E F W s)

instance (p : ℕ) (s : S) : IsScalarTower (TotalGerm E (⟨s, 0⟩ : TotalSpace F W))
    (ManifoldGerm 𝓘(ℝ, E) s) (exteriorPowerStalk E F W p s) :=
  .of_algebraMap_smul fun _ _ ↦ rfl

instance (p : ℕ) (s : S) : IsScalarTower (TotalFunction E F W) (ManifoldGerm 𝓘(ℝ, E) s)
    (exteriorPowerStalk E F W p s) :=
  .of_algebraMap_smul fun r q ↦ algebraMap_smul_exteriorPowerStalk
    (algebraMap (TotalFunction E F W) C^∞⟮𝓘(ℝ, E), S; ℝ⟯ r) q

variable [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F W 𝓘(ℝ, E)] [SigmaCompactSpace S]
  {B : FibreForm E F W}

/-- The stalk at `s` of the sheaf of the smooth sections of `⋀ⁱ⁺² W` is the base change of the
module of the smooth sections of `π^*⋀ⁱ⁺² W` over the total space to the ring of the germs at `s` of
smooth functions on the base. -/
theorem isBaseChange_restrictSectionGerm (i : ℕ) (s : S) :
    IsBaseChange (ManifoldGerm 𝓘(ℝ, E) s)
      (restrictSectionGerm (E := E) (F := F) (W := W) i s) :=
  have : IsScalarTower (TotalFunction E F W) C^∞⟮𝓘(ℝ, E), S; ℝ⟯ (ManifoldGerm 𝓘(ℝ, E) s) :=
    .of_algebraMap_eq fun _ ↦ rfl
  (isBaseChange_restrictSection i).comp (isBaseChange_exteriorPowerStalk (i + 2) s)

/-- The stalk at `s` of the sheaf of the smooth sections of `⋀ⁱ⁺² W` is a free module of the rank
`n.choose (i + 2)` over the ring of the germs at `s` of smooth functions, where `n` is the rank of
the bundle. -/
theorem nonempty_exteriorPowerStalk_equiv (i : ℕ) (s : S) :
    Nonempty (exteriorPowerStalk E F W (i + 2) s ≃ₗ[ManifoldGerm 𝓘(ℝ, E) s]
      (Fin ((Module.finrank ℝ F).choose (i + 2)) → ManifoldGerm 𝓘(ℝ, E) s)) := by
  let R := TotalFunction E F W
  let K := ManifoldGerm 𝓘(ℝ, E) s
  let V := ⋀[ℝ]^(i + 2) (W s)
  have base := isBaseChange_restrictSectionGerm (E := E) (F := F) (W := W) i s
  have : Module.Finite K (exteriorPowerStalk E F W (i + 2) s) := Module.Finite.equiv base.equiv
  have : Module.Projective K (exteriorPowerStalk E F W (i + 2) s) :=
    Module.Projective.of_equiv base.equiv
  have : Module.Free K (exteriorPowerStalk E F W (i + 2) s) := Module.free_of_flat_of_isLocalRing
  let : Algebra K ℝ := (manifoldGermValue 𝓘(ℝ, E) s).toAlgebra
  let : Algebra R ℝ := ((algebraMap K ℝ).comp (algebraMap R K)).toAlgebra
  have : IsScalarTower R K ℝ := .of_algebraMap_eq fun _ ↦ rfl
  let : Module R V := Module.compHom V (algebraMap R ℝ)
  have : IsScalarTower R ℝ V := .of_algebraMap_smul fun _ _ ↦ rfl
  have value (r : R) : algebraMap R ℝ r = r ⟨s, 0⟩ := rfl
  let ev : exteriorPart E F W i →ₗ[R] V :=
    { toFun a := ⟨a.1.1 ⟨s, 0⟩, a.2 ⟨s, 0⟩⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have hev : IsBaseChange ℝ ev := by
    refine isBaseChange_of_surjective (fun c ↦ ⟨algebraMap ℝ R c, value _⟩) (fun y ↦ ?_)
      fun a ha ↦ ?_
    · obtain ⟨a, ha⟩ := exists_exteriorPart_apply_eq (E := E) i (⟨s, 0⟩ : TotalSpace F W) y.2
      exact ⟨a, Subtype.ext ha⟩
    · refine mem_smul_top_of_forall_eq_zero (Z := {⟨s, 0⟩})
        (fun r hr ↦ RingHom.mem_ker.mpr ((value r).trans (hr _ rfl))) ?_
      rintro _ rfl
      exact congrArg Subtype.val (LinearMap.mem_ker.mp ha)
  have rank : Module.finrank K (exteriorPowerStalk E F W (i + 2) s) =
      (Module.finrank ℝ F).choose (i + 2) := by
    let e : ℝ ⊗[K] exteriorPowerStalk E F W (i + 2) s ≃ₗ[ℝ] V :=
      (base.equiv.symm.baseChange K ℝ _ _).trans
        ((TensorProduct.AlgebraTensorModule.cancelBaseChange R K ℝ ℝ
          (exteriorPart E F W i)).trans hev.equiv)
    have := VectorBundle.finiteDimensional ℝ F W s
    rw [← Module.finrank_baseChange (R := ℝ), e.finrank_eq, exteriorPower.finrank_eq,
      VectorBundle.finrank_eq ℝ F W]
  exact ⟨(Module.finBasisOfFinrankEq K _ rank).equivFun⟩

/-! ### The groups Tor -/

attribute [local instance] t2Space_totalSpace

/-- **The groups Tor of Theorem 9.1 of the paper**, for the stalks. Let `W` be a smooth real vector
bundle of finite rank over a finite-dimensional `σ`-compact Hausdorff manifold `S`, and let `B` be a
smooth family of symmetric bilinear forms of corank at most one on the fibres. Let `x = (s, 0)` be a
point of the zero section, let `𝒜_x` be the ring of the germs at `x` of smooth functions on the
total space, and let `ℬ_s` be the ring of the germs at `s` of smooth functions on the base. Then for
every `i` the group `Torᵢ(ℬ_s, (𝓕_B)_x)` over `𝒜_x` is isomorphic to the stalk at `s` of the sheaf
of the smooth sections of `⋀ⁱ⁺² W`. The isomorphism is linear over `𝒜_x`, hence also over `ℬ_s`,
because the restriction of germs to the zero section is surjective (`restrictGerm_surjective`). -/
theorem FibreForm.tor_foliationStalk (hB : B.CorankLEOne) (s : S) (i : ℕ) :
    Nonempty (((Tor (ModuleCat (TotalGerm E (⟨s, 0⟩ : TotalSpace F W))) i).obj
      (ModuleCat.of _ (ManifoldGerm 𝓘(ℝ, E) s))).obj (ModuleCat.of _ (B.foliationStalk ⟨s, 0⟩)) ≅
        ModuleCat.of (TotalGerm E (⟨s, 0⟩ : TotalSpace F W))
          (exteriorPowerStalk E F W (i + 2) s)) := by
  obtain ⟨A, h⟩ := exists_isBundleModel B
  let R := TotalFunction E F W
  let G := TotalGerm E (⟨s, 0⟩ : TotalSpace F W)
  let K := ManifoldGerm 𝓘(ℝ, E) s
  have small (j : ℕ) (t : G ⊗[R] exteriorPart E F W (j + 1)) : (h.partD j).baseChange G t ∈
      RingHom.ker (algebraMap G K) • (⊤ : Submodule G (G ⊗[R] exteriorPart E F W j)) :=
    baseChange_mem_smul (A := G) (h.partD_mem j) (fun r hr ↦ algebraMap_mem_ker_zeroGerm s hr) t
  have kill (g : G) (hg : g ∈ RingHom.ker (algebraMap G K)) (k : K) : g • k = 0 := by
    rw [Algebra.smul_def, RingHom.mem_ker.mp hg, zero_mul]
  have zero (j : ℕ) : ((h.partD j).baseChange G).lTensor K = 0 :=
    lTensor_eq_zero_of_mem_smul (small j) kill
  obtain ⟨e⟩ := ((h.isExactResolution hB).baseChange G
    (B.isBaseChange_foliationToStalk ⟨s, 0⟩)).nonempty_tor_iso
      (P := fun i ↦ G ⊗[R] exteriorPart E F W i) K zero i
  let e' := (TensorProduct.AlgebraTensorModule.cancelBaseChange R G G K
    (exteriorPart E F W i)).trans
      ((isBaseChange_restrictSectionGerm i s).equiv.restrictScalars G)
  exact ⟨e ≪≫ e'.toModuleIso⟩

/-- The groups Tor of Theorem 9.1 for the stalks vanish in the degrees `i > n - 2`, where `n` is the
rank of the bundle. -/
theorem FibreForm.isZero_tor_foliationStalk (hB : B.CorankLEOne) (s : S) {i : ℕ}
    (hi : Module.finrank ℝ F < i + 2) :
    Limits.IsZero (((Tor (ModuleCat (TotalGerm E (⟨s, 0⟩ : TotalSpace F W))) i).obj
      (ModuleCat.of _ (ManifoldGerm 𝓘(ℝ, E) s))).obj
        (ModuleCat.of _ (B.foliationStalk ⟨s, 0⟩))) := by
  obtain ⟨e⟩ := FibreForm.tor_foliationStalk hB s i
  have := subsingleton_exteriorPowerSections (E := E) (F := F) (W := W) hi
  have : Subsingleton (exteriorPowerStalk E F W (i + 2) s) :=
    (Submodule.mkQ_surjective _).subsingleton
  exact (ModuleCat.isZero_of_subsingleton _).of_iso e

end Resolution
