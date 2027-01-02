module

public import Resolution.Bundle.Germs
public import Resolution.Bundle.Sheaf
public import Resolution.Bundle.Topology

/-!
# The stalks of the quadratic-orbit foliation over a vector bundle

Let `W` be a smooth real vector bundle of rank `n` over a finite-dimensional `σ`-compact Hausdorff
manifold `S`, and let `B` be a smooth family of symmetric bilinear forms on the fibres. For a point
`x` of the total space, `TotalGerm E x` is the ring of the germs at `x` of smooth functions on the
total space, and `FibreForm.foliationStalk B x` is the stalk at `x` of the quadratic-orbit foliation
of `B`, a module of derivations of this ring. Its elements are given by the sections of the
foliation over the neighborhoods of `x` (`FibreForm.mem_foliationStalk`), and it is closed under the
Lie bracket (`FibreForm.lie_mem_foliationStalk`).

The stalk is the base change of the module of the global sections
(`FibreForm.isBaseChange_foliationToStalk`), and the ring of germs is flat over the ring of smooth
functions. So the resolution of the global module by the sections of the exterior powers induces a
resolution of the stalk. If the forms have corank at most one and `n ≥ 2`, then the projective
dimension of the stalk at every point of the zero section is `n - 2`
(`FibreForm.projectiveDimension_foliationStalk_zero`). This is the last statement of Theorem 9.1 of
the paper. It holds more generally at all points `ξ` where the covector `B(ξ, ·)` is zero, because
there the differentials of the resolution vanish (`FibreForm.projectiveDimension_foliationStalk`).

The statements on the stalk at `x` only depend on a neighborhood of `x` in the total space. The base
is assumed to be `σ`-compact because the proofs start from the global resolution.
-/

@[expose] public section

noncomputable section

open Bundle CategoryTheory CliffordAlgebra TopologicalSpace
open scoped ContDiff Manifold TensorProduct

namespace Resolution

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Type} [TopologicalSpace S]
  [ChartedSpace E S] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {W : S → Type}
  [∀ s, AddCommGroup (W s)] [∀ s, Module ℝ (W s)] [∀ s, TopologicalSpace (W s)]
  [TopologicalSpace (TotalSpace F W)] [FiberBundle F W] [VectorBundle ℝ F W]

variable (E) in
/-- The stalk of the sheaf of smooth functions at the point `x` of the total space. -/
abbrev TotalGerm (x : TotalSpace F W) : Type := ManifoldGerm (𝓘(ℝ, E).prod 𝓘(ℝ, F)) x

/-- The stalk of the quadratic-orbit foliation of `B` at the point `x` of the total space: the
derivations of the ring of germs of smooth functions at `x` which are combinations, with germs as
coefficients, of the derivations along the vertical vector fields `B(ξ, u) v - B(ξ, v) u`, for
smooth sections `u` and `v` of `W`. -/
def FibreForm.foliationStalk (B : FibreForm E F W) (x : TotalSpace F W) :
    Submodule (TotalGerm E x) (Derivation ℝ (TotalGerm E x) (TotalGerm E x)) :=
  Submodule.span (TotalGerm E x) {D | ∃ u v : Cₛ^∞⟮𝓘(ℝ, E); F, W⟯, ∀ r : TotalFunction E F W,
    (D (algebraMap (TotalFunction E F W) (TotalGerm E x) r) : Filter.Germ (nhds x) ℝ) =
      ((fun y ↦ verticalDerivative r y (quadraticVector B u v y) : TotalSpace F W → ℝ) :
        Filter.Germ (nhds x) ℝ)}

variable [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F W 𝓘(ℝ, E)] [FiniteDimensional ℝ E]
  [T2Space S] [IsManifold 𝓘(ℝ, E) ∞ S] [SigmaCompactSpace S] {B : FibreForm E F W}
  {x : TotalSpace F W}

attribute [local instance] t2Space_totalSpace

/-- The global sections of the quadratic-orbit foliation induce derivations of the ring of germs at
`x` that belong to the stalk of the foliation. -/
theorem FibreForm.germDerivation_mem_foliationStalk
    {D : Derivation ℝ (TotalFunction E F W) (TotalFunction E F W)} (hD : D ∈ B.foliation) :
    germDerivation (𝓘(ℝ, E).prod 𝓘(ℝ, F)) x D ∈ B.foliationStalk x := by
  rw [B.foliation_eq_span] at hD
  induction hD using Submodule.span_induction with
  | mem D hD =>
    obtain ⟨u, v, hD⟩ := hD
    refine Submodule.subset_span ⟨u, v, fun r ↦ ?_⟩
    rw [germDerivation_algebraMap]
    exact congrArg _ (funext (hD r))
  | zero =>
    rw [map_zero]
    exact zero_mem _
  | add D D' _ _ h h' =>
    rw [map_add]
    exact add_mem h h'
  | smul r D _ h =>
    rw [map_smul, ← algebraMap_smul (TotalGerm E x) r]
    exact Submodule.smul_mem _ _ h

/-- The map from the global sections of the quadratic-orbit foliation to its stalk at `x`. -/
def FibreForm.foliationToStalk (B : FibreForm E F W) (x : TotalSpace F W) :
    B.foliation →ₗ[TotalFunction E F W] B.foliationStalk x where
  toFun D := ⟨germDerivation (𝓘(ℝ, E).prod 𝓘(ℝ, F)) x D.1,
    FibreForm.germDerivation_mem_foliationStalk D.2⟩
  map_add' D D' := Subtype.ext (map_add (germDerivation (𝓘(ℝ, E).prod 𝓘(ℝ, F)) x) D.1 D'.1)
  map_smul' r D := Subtype.ext (map_smul (germDerivation (𝓘(ℝ, E).prod 𝓘(ℝ, F)) x) r D.1)

/-- Every element of the stalk at `x` of the quadratic-orbit foliation is the germ of a global
section. -/
theorem FibreForm.foliationToStalk_surjective (B : FibreForm E F W) (x : TotalSpace F W) :
    Function.Surjective (B.foliationToStalk x) := by
  rintro ⟨D', hD'⟩
  suffices ∃ D ∈ B.foliation, germDerivation (𝓘(ℝ, E).prod 𝓘(ℝ, F)) x D = D' by
    obtain ⟨D, hD, eq⟩ := this
    exact ⟨⟨D, hD⟩, Subtype.ext eq⟩
  induction hD' using Submodule.span_induction with
  | mem D' hD' =>
    obtain ⟨u, v, hD'⟩ := hD'
    obtain ⟨D, hD, value⟩ :=
      FibreForm.exists_mem_foliation (isQuadraticField_quadraticVector B u v)
    refine ⟨D, hD, derivation_manifoldGerm_ext fun r ↦ Subtype.ext ?_⟩
    rw [germDerivation_algebraMap, hD']
    exact congrArg _ (funext (value r))
  | zero => exact ⟨0, zero_mem _, map_zero _⟩
  | add D' D'' _ _ h h' =>
    obtain ⟨D, hD, rfl⟩ := h
    obtain ⟨D₁, hD₁, rfl⟩ := h'
    exact ⟨D + D₁, add_mem hD hD₁, map_add _ _ _⟩
  | smul g D' _ h =>
    obtain ⟨D, hD, rfl⟩ := h
    obtain ⟨r, rfl⟩ := algebraMap_manifoldGerm_surjective g
    exact ⟨r • D, Submodule.smul_mem _ _ hD, by rw [map_smul, algebraMap_smul]⟩

/-- The elements of the stalk at `x` of the quadratic-orbit foliation are the derivations of the
ring of germs that are given by the sections of the foliation over the open neighborhoods of
`x`. -/
theorem FibreForm.mem_foliationStalk {D : Derivation ℝ (TotalGerm E x) (TotalGerm E x)} :
    D ∈ B.foliationStalk x ↔ ∃ U : Set (TotalSpace F W), IsOpen U ∧ x ∈ U ∧
      ∃ Y : ∀ y : TotalSpace F W, W y.proj, IsQuadraticFieldOn B U Y ∧ ∀ r : TotalFunction E F W,
        (D (algebraMap (TotalFunction E F W) (TotalGerm E x) r) : Filter.Germ (nhds x) ℝ) =
          ((fun y ↦ verticalDerivative r y (Y y) : TotalSpace F W → ℝ) :
            Filter.Germ (nhds x) ℝ) := by
  constructor
  · intro hD
    obtain ⟨⟨D', Y, hY, eq⟩, hD'⟩ := B.foliationToStalk_surjective x ⟨D, hD⟩
    obtain rfl : germDerivation _ x D' = D := congrArg Subtype.val hD'
    refine ⟨Set.univ, isOpen_univ, trivial, Y, isQuadraticFieldOn_univ_iff.mpr hY, fun r ↦ ?_⟩
    rw [germDerivation_algebraMap]
    exact congrArg _ (funext (eq r))
  · rintro ⟨U, hU, hx, Y, hY, eq⟩
    obtain ⟨A, h⟩ := exists_isBundleModel B
    obtain ⟨a, ha, value⟩ := (isQuadraticFieldOn_iff hU).mp hY
    obtain ⟨b, hb⟩ := ha.exists_eventually_eq (i := 0) hU hx
    have : D = germDerivation _ x (A.anchor b.1) := by
      refine derivation_manifoldGerm_ext fun r ↦ Subtype.ext ?_
      rw [eq r, germDerivation_algebraMap]
      refine Filter.Germ.coe_eq.mpr ?_
      filter_upwards [hb, hU.mem_nhds hx] with y hy mem
      rw [h.anchor_apply, hy, value y mem]
    rw [this]
    exact FibreForm.germDerivation_mem_foliationStalk
      (h.range_anchor.le (LinearMap.mem_range_self _ _))

/-- The stalks of the quadratic-orbit foliation are closed under the Lie bracket. -/
theorem FibreForm.lie_mem_foliationStalk {D D' : Derivation ℝ (TotalGerm E x) (TotalGerm E x)}
    (hD : D ∈ B.foliationStalk x) (hD' : D' ∈ B.foliationStalk x) :
    ⁅D, D'⁆ ∈ B.foliationStalk x := by
  obtain ⟨⟨D₀, h₀⟩, eq⟩ := B.foliationToStalk_surjective x ⟨D, hD⟩
  obtain ⟨⟨D₁, h₁⟩, eq'⟩ := B.foliationToStalk_surjective x ⟨D', hD'⟩
  obtain rfl : germDerivation _ x D₀ = D := congrArg Subtype.val eq
  obtain rfl : germDerivation _ x D₁ = D' := congrArg Subtype.val eq'
  rw [← germDerivation_lie]
  exact FibreForm.germDerivation_mem_foliationStalk (FibreForm.lie_mem_foliation h₀ h₁)

/-- If the germ at `x` of a global section of the quadratic-orbit foliation is zero, then this
section vanishes near `x`. -/
theorem FibreForm.eventually_eq_zero_of_germDerivation
    {D : Derivation ℝ (TotalFunction E F W) (TotalFunction E F W)} (hD : D ∈ B.foliation)
    (zero : germDerivation (𝓘(ℝ, E).prod 𝓘(ℝ, F)) x D = 0) :
    ∀ᶠ y in nhds x, ∀ r : TotalFunction E F W, D r y = 0 := by
  obtain ⟨Y, -, hY⟩ := hD
  have near (r : TotalFunction E F W) : ∀ᶠ y in nhds x, D r y = 0 :=
    algebraMap_manifoldGerm_eq_zero_iff.mp
      ((germDerivation_algebraMap D r).symm.trans (DFunLike.congr_fun zero _))
  let e := trivializationAt F W x.proj
  have mem : e.baseSet ∈ nhds x.proj :=
    e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt F W x.proj)
  obtain ⟨χ, one, hχ⟩ := exists_bump 𝓘(ℝ, E) mem
  have continuous := (FiberBundle.continuous_proj F W).continuousAt (x := x)
  filter_upwards [Filter.eventually_all.mpr fun j ↦ near (fibreCoordinate χ hχ j),
    continuous.eventually one, continuous mem] with y hy hone hmem r
  have value : frameMap e y.proj (Y y) = 0 := funext fun j ↦ by
    have := (hY (fibreCoordinate χ hχ j) y).symm.trans (hy j)
    rwa [verticalDerivative_fibreCoordinate, show χ y.proj = 1 from hone, one_mul] at this
  have : Y y = 0 := by rw [← coframeMap_frameMap hmem (Y y), value, map_zero]
  rw [hY, this]
  simp [verticalDerivative]

/-- The stalk at `x` of the quadratic-orbit foliation is the base change of the module of the global
sections to the ring of germs at `x`. -/
theorem FibreForm.isBaseChange_foliationToStalk (B : FibreForm E F W) (x : TotalSpace F W) :
    IsBaseChange (TotalGerm E x) (B.foliationToStalk x) := by
  refine isBaseChange_of_surjective algebraMap_manifoldGerm_surjective
    (B.foliationToStalk_surjective x) fun D hD ↦ ?_
  have near := FibreForm.eventually_eq_zero_of_germDerivation D.2
    (congrArg Subtype.val (LinearMap.mem_ker.mp hD))
  obtain ⟨χ, one, hχ⟩ := exists_bump (𝓘(ℝ, E).prod 𝓘(ℝ, F)) near
  have zero : χ • D = 0 := Subtype.ext (Derivation.ext fun r ↦ ContMDiffMap.ext fun y ↦ by
    change χ y * D.1 r y = 0
    by_cases hy : χ y = 0
    · rw [hy, zero_mul]
    · rw [show D.1 r y = 0 from hχ (subset_tsupport _ hy) r, mul_zero])
  have eq : D = (1 - χ) • D := by rw [sub_smul, one_smul, zero, sub_zero]
  rw [eq]
  refine Submodule.smul_mem_smul (RingHom.mem_ker.mpr
    (algebraMap_manifoldGerm_eq_zero_iff.mpr ?_)) trivial
  filter_upwards [one] with y hy
  change 1 - χ y = 0
  rw [hy, sub_self]

/-! ### The projective dimension of the stalks -/

/-- Let the bundle have the rank `n ≥ 2`, and let the forms have corank at most one. At every point
`ξ` of the total space where the covector `B(ξ, ·)` is zero, the stalk of the quadratic-orbit
foliation has the projective dimension `n - 2` over the ring of germs of smooth functions. -/
theorem FibreForm.projectiveDimension_foliationStalk (hn : 2 ≤ Module.finrank ℝ F)
    (hB : B.CorankLEOne) (hx : B.form x.proj x.2 = 0) :
    projectiveDimension (ModuleCat.of (TotalGerm E x) (B.foliationStalk x)) =
      (Module.finrank ℝ F - 2 : ℕ) := by
  obtain ⟨A, h⟩ := exists_isBundleModel B
  let I := 𝓘(ℝ, E).prod 𝓘(ℝ, F)
  let R := TotalFunction E F W
  let G := TotalGerm E x
  -- the exterior algebra of the fibre, on which functions and germs act by their values at `x`
  let N := ExteriorAlgebra ℝ (W x.proj)
  let : Module G N := Module.compHom N (manifoldGermValue I x)
  let : Module R N := Module.compHom N ((manifoldGermValue I x).comp (algebraMap R G))
  have smul (r : R) (g : G) : manifoldGermValue I x (r • g) = r x * manifoldGermValue I x g :=
    (congrArg _ (Algebra.smul_def r g)).trans (map_mul (manifoldGermValue I x) _ g)
  have : IsScalarTower R G N := ⟨fun r g y ↦
    (congrArg (· • y) (smul r g)).trans (mul_smul (r x) (manifoldGermValue I x g) y)⟩
  let ev : exteriorPart E F W (Module.finrank ℝ F - 2) →ₗ[R] N :=
    { toFun a := a.1.1 x
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have nonzero : ev.liftBaseChange G ≠ 0 := by
    obtain ⟨a, ha⟩ := exists_exteriorPart_apply_ne_zero (E := E)
      (i := Module.finrank ℝ F - 2) (by omega) x
    intro zero
    have := LinearMap.congr_fun zero (1 ⊗ₜ[R] a)
    rw [LinearMap.liftBaseChange_tmul, one_smul] at this
    exact ha this
  have small (i : ℕ) (a : exteriorPart E F W (i + 1)) : h.partD i a ∈
      manifoldPointIdeal I x • (⊤ : Submodule R (exteriorPart E F W i)) := by
    refine mem_smul_top_of_forall_eq_zero (Z := {x}) (fun r hr ↦ hr x rfl) ?_
    rintro _ rfl
    exact h.partD_apply_eq_zero i a hx
  have mem (i : ℕ) (t : G ⊗[R] exteriorPart E F W (i + 1)) :
      (h.partD i).baseChange G t ∈
        RingHom.ker (manifoldGermValue I x) • (⊤ : Submodule G (G ⊗[R] exteriorPart E F W i)) :=
    baseChange_mem_smul (A := G) (small i) (fun r hr ↦ hr) t
  refine ((h.isExactResolution hB).baseChange G
    (B.isBaseChange_foliationToStalk x)).projectiveDimension_eq
      (P := fun i ↦ G ⊗[R] exteriorPart E F W i) (fun i hi ↦ ?_) (fun i _ ↦ mem i)
      (N := N) (fun g hg y ↦ ?_) nonzero
  · have : Subsingleton (exteriorPart E F W i) := subsingleton_exteriorPart (by omega)
    infer_instance
  · change manifoldGermValue I x g • y = 0
    rw [RingHom.mem_ker.mp hg, zero_smul]

/-- **The projective dimension in Theorem 9.1 of the paper**, for the stalks. Let `W` be a smooth
real vector bundle of rank `n ≥ 2` over a finite-dimensional `σ`-compact Hausdorff manifold, and let
`B` be a smooth family of symmetric bilinear forms of corank at most one on the fibres. At every
point `x = (s, 0)` of the zero section, the stalk at `x` of the quadratic-orbit foliation of `B` has
the projective dimension `n - 2` over the ring of the germs at `x` of smooth functions on the total
space. -/
theorem FibreForm.projectiveDimension_foliationStalk_zero (hn : 2 ≤ Module.finrank ℝ F)
    (hB : B.CorankLEOne) (s : S) :
    projectiveDimension (ModuleCat.of (TotalGerm E (⟨s, 0⟩ : TotalSpace F W))
      (B.foliationStalk ⟨s, 0⟩)) = (Module.finrank ℝ F - 2 : ℕ) :=
  FibreForm.projectiveDimension_foliationStalk hn hB (map_zero (B.form s))

end Resolution
