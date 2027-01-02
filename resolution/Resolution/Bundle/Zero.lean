module

public import Resolution.Algebra.ProjectiveResolution
public import Resolution.Bundle.Projective
import Mathlib.Topology.VectorBundle.FiniteDimensional

/-!
# Restriction to the zero section

Let `W → S` be a smooth real vector bundle of finite rank over a manifold, with the projection
`π : Tot W → S`. The restriction to the zero section is a surjective homomorphism from the algebra
of smooth functions on the total space to the algebra of smooth functions on the base. Its kernel is
the ideal `I_S` of the functions which vanish on the zero section.

Let `p ≥ 2`, and let `Γ(S, ⋀ᵖ W)` be the module of the smooth sections of the exterior power of `W`
over the base. If the base is a finite-dimensional `σ`-compact Hausdorff manifold, then the
restriction of the smooth sections of `π^*⋀ᵖ W` to the zero section is a surjective map onto
`Γ(S, ⋀ᵖ W)`, and its kernel is the product of the ideal `I_S` with the module of sections
(`ker_restrictSection`). So `Γ(S, ⋀ᵖ W)` is isomorphic to the tensor product, over the algebra of
smooth functions on the total space, of the module of sections over the total space with the algebra
of smooth functions on the base (`zeroSectionEquiv`). These statements are used for the groups Tor
in Theorem 9.1.

For the kernel, finitely many smooth sections of `W` that generate all fibres are used. The products
of these sections generate the exterior powers, and the coefficients of a section `a` of
`π^*⋀ᵖ W` with respect to these products can be chosen such that their values at a point depend
linearly on the value of `a` at this point. So they vanish on the zero section if `a` does.
-/

@[expose] public section

noncomputable section

open Bundle TopologicalSpace
open scoped ContDiff Manifold TensorProduct

namespace Resolution

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Type} [TopologicalSpace S]
  [ChartedSpace E S] (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] (W : S → Type)
  [∀ s, AddCommGroup (W s)] [∀ s, Module ℝ (W s)] [∀ s, TopologicalSpace (W s)]
  [TopologicalSpace (TotalSpace F W)] [FiberBundle F W] [VectorBundle ℝ F W]

/-! ### Sections of the exterior powers over the base -/

/-- The smooth sections of the exterior power of degree `p` of the bundle `W` over the base. A
section is smooth if its components in the trivializations of `W` are smooth functions. -/
def exteriorPowerSections (p : ℕ) : AddSubgroup (∀ s, ExteriorAlgebra ℝ (W s)) where
  carrier := {b | (∀ s, b s ∈ ⋀[ℝ]^p (W s)) ∧
    ∀ (e : Trivialization F (π F W)) [MemTrivializationAtlas e]
      (ℓ : Module.Dual ℝ (ExteriorAlgebra ℝ F)), ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞
        (fun s ↦ ℓ (ExteriorAlgebra.map (e.linearMapAt ℝ s) (b s))) e.baseSet}
  add_mem' := fun {b c} hb hc ↦ ⟨fun s ↦ add_mem (hb.1 s) (hc.1 s), fun e _ ℓ ↦
    ((hb.2 e ℓ).add (hc.2 e ℓ)).congr fun s _ ↦ by simp only [Pi.add_apply, map_add]⟩
  zero_mem' := ⟨fun s ↦ zero_mem _, fun e _ ℓ ↦
    (contMDiffOn_const (c := (0 : ℝ))).congr fun s _ ↦ by simp only [Pi.zero_apply, map_zero]⟩
  neg_mem' := fun {b} hb ↦ ⟨fun s ↦ neg_mem (hb.1 s), fun e _ ℓ ↦
    (hb.2 e ℓ).neg.congr fun s _ ↦ by simp only [Pi.neg_apply, map_neg]⟩

variable {E F W} {p : ℕ}

/-- The multiplication of a section over the base by a smooth function on the base. -/
instance : SMul C^∞⟮𝓘(ℝ, E), S; ℝ⟯ (exteriorPowerSections E F W p) where
  smul θ b := ⟨fun s ↦ θ s • b.1 s, fun s ↦ Submodule.smul_mem _ _ (b.2.1 s), fun e _ ℓ ↦
    (θ.contMDiff.contMDiffOn.mul (b.2.2 e ℓ)).congr fun s _ ↦ by
      simp only [map_smul, smul_eq_mul, Pi.mul_apply]⟩

@[simp] theorem exteriorPowerSections_smul_apply (θ : C^∞⟮𝓘(ℝ, E), S; ℝ⟯)
    (b : exteriorPowerSections E F W p) (s : S) : (θ • b).1 s = θ s • b.1 s := rfl

@[simp] theorem exteriorPowerSections_add_apply (b c : exteriorPowerSections E F W p) (s : S) :
    (b + c).1 s = b.1 s + c.1 s := rfl

theorem exteriorPowerSections_ext {b c : exteriorPowerSections E F W p}
    (h : ∀ s, b.1 s = c.1 s) : b = c :=
  Subtype.ext (funext h)

instance : Module C^∞⟮𝓘(ℝ, E), S; ℝ⟯ (exteriorPowerSections E F W p) where
  one_smul b := exteriorPowerSections_ext fun s ↦ one_smul ℝ (b.1 s)
  mul_smul θ η b := exteriorPowerSections_ext fun s ↦ mul_smul (θ s) (η s) (b.1 s)
  smul_zero θ := exteriorPowerSections_ext fun s ↦ smul_zero (θ s)
  smul_add θ b c := exteriorPowerSections_ext fun s ↦ smul_add (θ s) (b.1 s) (c.1 s)
  add_smul θ η b := exteriorPowerSections_ext fun s ↦ add_smul (θ s) (η s) (b.1 s)
  zero_smul b := exteriorPowerSections_ext fun s ↦ zero_smul ℝ (b.1 s)

/-! ### Restriction of functions -/

variable (E F W) in
/-- The restriction of the smooth functions on the total space to the zero section, which is
identified with the base. -/
def restrictZero : TotalFunction E F W →ₐ[ℝ] C^∞⟮𝓘(ℝ, E), S; ℝ⟯ where
  toFun r := ⟨fun s ↦ r ⟨s, 0⟩, r.contMDiff.comp (contMDiff_zeroSection ℝ W)⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

@[simp] theorem restrictZero_apply (r : TotalFunction E F W) (s : S) :
    restrictZero E F W r s = r ⟨s, 0⟩ := rfl

/-- The smooth functions on the base form an algebra over the smooth functions on the total space: a
function on the total space acts by the multiplication with its restriction to the zero section. -/
instance zeroSectionAlgebra : Algebra (TotalFunction E F W) C^∞⟮𝓘(ℝ, E), S; ℝ⟯ :=
  (restrictZero E F W).toRingHom.toAlgebra

@[simp] theorem algebraMap_zeroSection_apply (r : TotalFunction E F W) (s : S) :
    algebraMap (TotalFunction E F W) C^∞⟮𝓘(ℝ, E), S; ℝ⟯ r s = r ⟨s, 0⟩ := rfl

variable (E F W) in
/-- The ideal of the smooth functions on the total space that vanish on the zero section. -/
def zeroIdeal : Ideal (TotalFunction E F W) :=
  RingHom.ker (algebraMap (TotalFunction E F W) C^∞⟮𝓘(ℝ, E), S; ℝ⟯)

theorem mem_zeroIdeal {r : TotalFunction E F W} : r ∈ zeroIdeal E F W ↔ ∀ s, r ⟨s, 0⟩ = 0 :=
  RingHom.mem_ker.trans DFunLike.ext_iff

/-- The sections over the base form a module over the smooth functions on the total space: a
function on the total space acts by the multiplication with its restriction to the zero section. -/
instance zeroSectionModule : Module (TotalFunction E F W) (exteriorPowerSections E F W p) :=
  Module.compHom _ (restrictZero E F W).toRingHom

@[simp] theorem zeroSectionModule_smul_apply (r : TotalFunction E F W)
    (b : exteriorPowerSections E F W p) (s : S) : (r • b).1 s = r ⟨s, 0⟩ • b.1 s := rfl

instance : IsScalarTower (TotalFunction E F W) C^∞⟮𝓘(ℝ, E), S; ℝ⟯
    (exteriorPowerSections E F W p) where
  smul_assoc r θ b := exteriorPowerSections_ext fun s ↦ mul_smul (r ⟨s, 0⟩) (θ s) (b.1 s)

theorem smul_eq_zero_of_mem_zeroIdeal {r : TotalFunction E F W} (hr : r ∈ zeroIdeal E F W)
    (b : exteriorPowerSections E F W p) : r • b = 0 :=
  exteriorPowerSections_ext fun s ↦
    (congrArg (· • b.1 s) (mem_zeroIdeal.mp hr s)).trans (zero_smul ℝ _)

/-! ### Restriction of sections -/

/-- The restriction to the zero section of the smooth sections of `π^*⋀ⁱ⁺² W` over the total
space. -/
def restrictSection (i : ℕ) :
    exteriorPart E F W i →ₗ[TotalFunction E F W] exteriorPowerSections E F W (i + 2) where
  toFun a := ⟨fun s ↦ a.1.1 ⟨s, 0⟩, fun s ↦ a.2 ⟨s, 0⟩, fun e _ ℓ ↦
    (a.1.2.2 e ℓ).comp (contMDiff_zeroSection ℝ W).contMDiffOn fun _ hs ↦ e.mem_source.mpr hs⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem restrictSection_apply {i : ℕ} (a : exteriorPart E F W i) (s : S) :
    (restrictSection i a).1 s = a.1.1 ⟨s, 0⟩ := rfl

/-- The pull-back of a smooth section of `⋀ⁱ⁺² W` along the projection of the total space. It is
constant along the fibres. -/
def pullExterior {i : ℕ} (b : exteriorPowerSections E F W (i + 2)) : exteriorPart E F W i :=
  ⟨⟨fun x ↦ b.1 x.proj, fun x ↦ Submodule.mem_iSup_of_mem i (b.2.1 x.proj), fun e _ ℓ ↦
    (b.2.2 e ℓ).comp (Bundle.contMDiff_proj W).contMDiffOn fun _ hx ↦ e.mem_source.mp hx⟩,
    fun x ↦ b.2.1 x.proj⟩

/-- The restriction to the zero section is a left inverse of the pull-back of sections along the
projection. -/
@[simp] theorem restrictSection_pullExterior {i : ℕ} (b : exteriorPowerSections E F W (i + 2)) :
    restrictSection i (pullExterior b) = b := rfl

theorem restrictSection_surjective (i : ℕ) :
    Function.Surjective (restrictSection (E := E) (F := F) (W := W) i) :=
  fun b ↦ ⟨pullExterior b, rfl⟩

/-- The restriction to the zero section is a left inverse of the pull-back of functions along the
projection. -/
@[simp] theorem restrictZero_pullBase (θ : C^∞⟮𝓘(ℝ, E), S; ℝ⟯) :
    restrictZero E F W (pullBase F W θ) = θ := rfl

theorem algebraMap_zeroSection_surjective :
    Function.Surjective (algebraMap (TotalFunction E F W) C^∞⟮𝓘(ℝ, E), S; ℝ⟯) :=
  fun θ ↦ ⟨pullBase F W θ, rfl⟩

/-! ### The kernel of the restriction -/

variable [ContMDiffVectorBundle ∞ F W 𝓘(ℝ, E)] [FiniteDimensional ℝ F] [FiniteDimensional ℝ E]
  [T2Space S] [IsManifold 𝓘(ℝ, E) ∞ S] [SigmaCompactSpace S]

/-- The product of `i + 2` smooth sections of `W`, as a smooth section of `π^*⋀ⁱ⁺² W`. -/
def wedgePart {i : ℕ} (u : Fin (i + 2) → Cₛ^∞⟮𝓘(ℝ, E); F, W⟯) : exteriorPart E F W i :=
  ⟨basicWedge u, fun _ ↦ ExteriorAlgebra.ιMulti_range ℝ (i + 2) ⟨_, rfl⟩⟩

variable (E F W) in
/-- There are finitely many products `w j = wedgePart (u j)` of `i + 2` smooth sections of `W`,
linear maps `c j` from the smooth sections of `π^*⋀ⁱ⁺² W` to the smooth functions, and linear forms
`κ j x` on the exterior algebra of the fibre of `W` at the point `x` of the total space, with two
properties. The value of `c j a` at `x` is `κ j x (a x)`, and every element `y` of degree `i + 2` of
this exterior algebra is the sum of the `κ j x y • w j x`. In particular every section `a` of
`π^*⋀ⁱ⁺² W` is the sum of the `c j a • w j`. -/
theorem exists_pointwise_splitting (i : ℕ) : ∃ (J : Type) (_ : Fintype J)
    (u : J → Fin (i + 2) → Cₛ^∞⟮𝓘(ℝ, E); F, W⟯)
    (c : J → exteriorPart E F W i →ₗ[TotalFunction E F W] TotalFunction E F W)
    (κ : J → ∀ x : TotalSpace F W, Module.Dual ℝ (ExteriorAlgebra ℝ (W x.proj))),
      (∀ j a x, c j a x = κ j x (a.1.1 x)) ∧ ∀ x : TotalSpace F W,
        ∀ y ∈ ⋀[ℝ]^(i + 2) (W x.proj), ∑ j, κ j x y • (wedgePart (u j)).1.1 x = y := by
  obtain ⟨n, v, hv⟩ : ∃ (n : ℕ) (v : Fin n → Cₛ^∞⟮𝓘(ℝ, E); F, W⟯), ∀ s, GeneratesAt v s :=
    ⟨_, exists_generatesAt⟩
  obtain ⟨θ, hθ⟩ := exists_coframe hv
  obtain ⟨ℓ, hℓ⟩ := exists_coefficients n (i + 2)
  let t (s : S) : W s →ₗ[ℝ] (Fin n → ℝ) := (θ s : W s →L[ℝ] (Fin n → ℝ))
  refine ⟨Fin (i + 2) → Fin n, inferInstance, fun I j ↦ v (I j),
    fun I ↦ coframeCoefficient θ (ℓ I) ∘ₗ (exteriorPart E F W i).subtype,
    fun I x ↦ ℓ I ∘ₗ (ExteriorAlgebra.map (t x.proj)).toLinearMap,
    fun I a x ↦ rfl, fun x y hy ↦ ?_⟩
  exact sum_coefficients_ιMulti hℓ (v := fun i ↦ v i x.proj) (t := t x.proj) (hθ x.proj) hy

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ E] [T2Space S] [IsManifold 𝓘(ℝ, E) ∞ S]
  [SigmaCompactSpace S] [ContMDiffVectorBundle ∞ F W 𝓘(ℝ, E)] in
/-- The values of a combination of smooth sections. -/
theorem exteriorPart_sum_smul_apply {i : ℕ} {J : Type} [Fintype J] (c : J → TotalFunction E F W)
    (w : J → exteriorPart E F W i) (x : TotalSpace F W) :
    (∑ j, c j • w j).1.1 x = ∑ j, c j x • (w j).1.1 x :=
  map_sum (AddMonoidHom.mk' (fun a : exteriorPart E F W i ↦ a.1.1 x) fun _ _ ↦ rfl) _ _

/-- Let `I` be an ideal of smooth functions on the total space that contains all functions which
vanish at the points of a set `Z`. Then a smooth section of `π^*⋀ⁱ⁺² W` that vanishes at the points
of `Z` is a combination of smooth sections with coefficients in `I`. -/
theorem mem_smul_top_of_forall_eq_zero {I : Ideal (TotalFunction E F W)} {Z : Set (TotalSpace F W)}
    (hI : ∀ r : TotalFunction E F W, (∀ x ∈ Z, r x = 0) → r ∈ I) {i : ℕ} {a : exteriorPart E F W i}
    (ha : ∀ x ∈ Z, a.1.1 x = 0) :
    a ∈ I • (⊤ : Submodule (TotalFunction E F W) (exteriorPart E F W i)) := by
  obtain ⟨J, _, u, c, κ, hκ, sum⟩ := exists_pointwise_splitting E F W i
  have eq : ∑ j, c j a • wedgePart (u j) = a := Subtype.ext (exteriorSections_ext fun x ↦ by
    rw [exteriorPart_sum_smul_apply]
    simp only [hκ]
    exact sum x _ (a.2 x))
  rw [← eq]
  refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem_smul (hI _ fun x hx ↦ ?_) trivial
  rw [hκ, ha x hx, map_zero]

/-- A smooth section of `π^*⋀ⁱ⁺² W` that vanishes on the zero section is a combination of smooth
sections whose coefficients are smooth functions that vanish on the zero section. -/
theorem ker_restrictSection (i : ℕ) : LinearMap.ker (restrictSection (E := E) (F := F) (W := W) i) =
    zeroIdeal E F W • (⊤ : Submodule (TotalFunction E F W) (exteriorPart E F W i)) := by
  refine le_antisymm (fun a ha ↦ ?_) (Submodule.smul_le.mpr fun r hr a _ ↦ ?_)
  · refine mem_smul_top_of_forall_eq_zero (Z := Set.range fun s ↦ ⟨s, 0⟩)
      (fun r hr ↦ mem_zeroIdeal.mpr fun s ↦ hr _ ⟨s, rfl⟩) ?_
    rintro _ ⟨s, rfl⟩
    exact congrFun (congrArg Subtype.val (LinearMap.mem_ker.mp ha)) s
  · rw [LinearMap.mem_ker, map_smul, smul_eq_zero_of_mem_zeroIdeal hr]

/-- The module of the smooth sections of `⋀ⁱ⁺² W` over the base is the base change of the module of
the smooth sections of `π^*⋀ⁱ⁺² W` over the total space, along the restriction of smooth functions
to the zero section. -/
theorem isBaseChange_restrictSection (i : ℕ) :
    IsBaseChange C^∞⟮𝓘(ℝ, E), S; ℝ⟯ (restrictSection (E := E) (F := F) (W := W) i) :=
  isBaseChange_of_surjective algebraMap_zeroSection_surjective (restrictSection_surjective i)
    (ker_restrictSection i).le

/-- The restriction to the zero section as an isomorphism
`C^∞(S) ⊗ Γ(Tot W, π^*⋀ⁱ⁺² W) ≃ Γ(S, ⋀ⁱ⁺² W)` of modules over the smooth functions on the base. The
tensor product is taken over the smooth functions on the total space. -/
def zeroSectionEquiv (i : ℕ) :
    C^∞⟮𝓘(ℝ, E), S; ℝ⟯ ⊗[TotalFunction E F W] exteriorPart E F W i ≃ₗ[C^∞⟮𝓘(ℝ, E), S; ℝ⟯]
      exteriorPowerSections E F W (i + 2) :=
  (isBaseChange_restrictSection i).equiv

@[simp] theorem zeroSectionEquiv_tmul {i : ℕ} (θ : C^∞⟮𝓘(ℝ, E), S; ℝ⟯) (a : exteriorPart E F W i) :
    zeroSectionEquiv i (θ ⊗ₜ a) = θ • restrictSection i a :=
  (isBaseChange_restrictSection i).equiv_tmul θ a

/-! ### Values of sections -/

/-- Every element of the exterior power of degree `i + 2` of a fibre is the value of a smooth
section at a given point of the total space over this fibre. -/
theorem exists_exteriorPart_apply_eq (i : ℕ) (x : TotalSpace F W)
    {y : ExteriorAlgebra ℝ (W x.proj)} (hy : y ∈ ⋀[ℝ]^(i + 2) (W x.proj)) :
    ∃ a : exteriorPart E F W i, a.1.1 x = y := by
  obtain ⟨J, _, u, -, κ, -, sum⟩ := exists_pointwise_splitting E F W i
  exact ⟨∑ j, algebraMap ℝ (TotalFunction E F W) (κ j x y) • wedgePart (u j),
    (exteriorPart_sum_smul_apply _ _ x).trans (sum x y hy)⟩

/-- If `i + 2` is at most the rank of the bundle, then at each point of the total space some smooth
section of `π^*⋀ⁱ⁺² W` is different from zero. -/
theorem exists_exteriorPart_apply_ne_zero {i : ℕ} (hi : i + 2 ≤ Module.finrank ℝ F)
    (x : TotalSpace F W) : ∃ a : exteriorPart E F W i, a.1.1 x ≠ 0 := by
  have := VectorBundle.finiteDimensional ℝ F W x.proj
  have pos : 0 < Module.finrank ℝ (⋀[ℝ]^(i + 2) (W x.proj)) := by
    rw [exteriorPower.finrank_eq, VectorBundle.finrank_eq ℝ F W]
    exact Nat.choose_pos hi
  obtain ⟨y, hy⟩ := Module.finrank_pos_iff_exists_ne_zero.mp pos
  obtain ⟨a, ha⟩ := exists_exteriorPart_apply_eq (E := E) i x y.2
  exact ⟨a, fun zero ↦ hy (Subtype.ext (ha.symm.trans zero))⟩

/-- If the base is not empty and `i + 2` is at most the rank of the bundle, then the exterior power
of degree `i + 2` has a smooth section over the base which is not zero. -/
theorem nontrivial_exteriorPowerSections [Nonempty S] {i : ℕ} (hi : i + 2 ≤ Module.finrank ℝ F) :
    Nontrivial (exteriorPowerSections E F W (i + 2)) := by
  obtain ⟨s⟩ := ‹Nonempty S›
  obtain ⟨a, ha⟩ := exists_exteriorPart_apply_ne_zero (E := E) hi (⟨s, 0⟩ : TotalSpace F W)
  exact ⟨restrictSection i a, 0, fun zero ↦ ha (congrFun (congrArg Subtype.val zero) s)⟩

omit [FiniteDimensional ℝ E] [T2Space S] [IsManifold 𝓘(ℝ, E) ∞ S] [SigmaCompactSpace S]
  [ContMDiffVectorBundle ∞ F W 𝓘(ℝ, E)] in
/-- The exterior powers of degree larger than the rank of the bundle have no sections over the total
space except zero. -/
theorem subsingleton_exteriorPart {i : ℕ} (hi : Module.finrank ℝ F < i + 2) :
    Subsingleton (exteriorPart E F W i) := by
  refine subsingleton_of_forall_eq 0 fun a ↦ Subtype.ext (exteriorSections_ext fun x ↦ ?_)
  have := VectorBundle.finiteDimensional ℝ F W x.proj
  rw [← exteriorComponent_of_mem (a.2 x), exteriorComponent_eq_zero_of_lt
    (by rwa [VectorBundle.finrank_eq ℝ F W])]
  rfl

omit [FiniteDimensional ℝ E] [T2Space S] [IsManifold 𝓘(ℝ, E) ∞ S] [SigmaCompactSpace S]
  [ContMDiffVectorBundle ∞ F W 𝓘(ℝ, E)] in
/-- The exterior powers of degree larger than the rank of the bundle have no sections over the base
except zero. -/
theorem subsingleton_exteriorPowerSections (hp : Module.finrank ℝ F < p) :
    Subsingleton (exteriorPowerSections E F W p) := by
  refine subsingleton_of_forall_eq 0 fun b ↦ exteriorPowerSections_ext fun s ↦ ?_
  have := VectorBundle.finiteDimensional ℝ F W s
  rw [← exteriorComponent_of_mem (b.2.1 s), exteriorComponent_eq_zero_of_lt
    (by rwa [VectorBundle.finrank_eq ℝ F W])]
  rfl

end Resolution
