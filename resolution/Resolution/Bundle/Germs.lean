module

public import Resolution.Bundle.Unique
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.Topology.Germ

/-!
# Germs of smooth functions on a manifold

Let `M` be a finite-dimensional Hausdorff manifold, and let `x` be a point of `M`. The germs at `x`
of the smooth real functions form the stalk `ManifoldGerm I x` of the sheaf of smooth functions.
Since there are smooth bump functions, every germ is the germ of a smooth function on `M`, and the
ring of germs is the localization of the algebra of smooth functions at the maximal ideal of the
functions that vanish at `x` (`isLocalization_manifoldGerm`). So it is a flat algebra over the
smooth functions. The derivations of the algebra of smooth functions, which are the vector fields,
induce derivations of the ring of germs (`germDerivation`).
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ContDiff Manifold

namespace Resolution

variable {K H M : Type} [NormedAddCommGroup K] [NormedSpace ℝ K] [TopologicalSpace H]
  (I : ModelWithCorners ℝ K H) [TopologicalSpace M] [ChartedSpace H M]

/-- The germs at the point `x` of a manifold of the real functions that are smooth near `x`, as a
subring of the ring of all germs of real functions. -/
def manifoldGerms (x : M) : Subring (Germ (𝓝 x) ℝ) where
  carrier := {g | ∃ f : M → ℝ, (∀ᶠ y in 𝓝 x, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ f y) ∧
    (f : Germ (𝓝 x) ℝ) = g}
  mul_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨fun y ↦ f y * g y, by filter_upwards [hf, hg] with y a b using a.mul b, rfl⟩
  one_mem' := ⟨fun _ ↦ 1, .of_forall fun _ ↦ contMDiffAt_const, rfl⟩
  add_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨fun y ↦ f y + g y, by filter_upwards [hf, hg] with y a b using a.add b, rfl⟩
  zero_mem' := ⟨fun _ ↦ 0, .of_forall fun _ ↦ contMDiffAt_const, rfl⟩
  neg_mem' := by
    rintro _ ⟨f, hf, rfl⟩
    exact ⟨fun y ↦ -f y, by filter_upwards [hf] with y a using a.neg, rfl⟩

/-- The stalk at the point `x` of the sheaf of smooth real functions on a manifold, as a subring of
the ring of the germs at `x` of all real functions. In Mathlib the stalks of this sheaf are the
colimits `(smoothSheafCommRing I 𝓘(ℝ, ℝ) M ℝ).presheaf.stalk x`, which are not used here. -/
abbrev ManifoldGerm (x : M) : Type := manifoldGerms I x

/-- Over a normed space the germs in the sense of manifolds are the germs of `SmoothGerm`. -/
theorem manifoldGerms_eq_smoothGerms {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (p : X) :
    manifoldGerms 𝓘(ℝ, X) p = smoothGerms p := by
  ext g
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact ⟨f, hf.mono fun y hy ↦ hy.contDiffAt, rfl⟩
  · rintro ⟨f, hf, rfl⟩
    exact ⟨f, hf.mono fun y hy ↦ hy.contMDiffAt, rfl⟩

/-- The value of a germ at the point. -/
def manifoldGermValue (x : M) : ManifoldGerm I x →+* ℝ :=
  Germ.valueRingHom.comp (manifoldGerms I x).subtype

/-- The germ at `x` of a smooth function on the manifold. -/
def toManifoldGerm (x : M) : C^∞⟮I, M; ℝ⟯ →+* ManifoldGerm I x where
  toFun r := ⟨((r : M → ℝ) : Germ (𝓝 x) ℝ), r, .of_forall fun _ ↦ r.contMDiff.contMDiffAt, rfl⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The germs of smooth functions form an algebra over the smooth functions on the manifold. -/
instance manifoldGermAlgebra (x : M) : Algebra C^∞⟮I, M; ℝ⟯ (ManifoldGerm I x) :=
  (toManifoldGerm I x).toAlgebra

/-- The germs of smooth functions form a real algebra. -/
instance manifoldGermRealAlgebra (x : M) : Algebra ℝ (ManifoldGerm I x) :=
  ((toManifoldGerm I x).comp (algebraMap ℝ C^∞⟮I, M; ℝ⟯)).toAlgebra

instance (x : M) : IsScalarTower ℝ C^∞⟮I, M; ℝ⟯ (ManifoldGerm I x) :=
  .of_algebraMap_eq fun _ ↦ rfl

variable {I} {x : M}

theorem algebraMap_manifoldGerm_coe (r : C^∞⟮I, M; ℝ⟯) :
    (algebraMap C^∞⟮I, M; ℝ⟯ (ManifoldGerm I x) r : Germ (𝓝 x) ℝ) = ((r : M → ℝ) : Germ (𝓝 x) ℝ) :=
  rfl

@[simp] theorem manifoldGermValue_algebraMap (r : C^∞⟮I, M; ℝ⟯) :
    manifoldGermValue I x (algebraMap C^∞⟮I, M; ℝ⟯ (ManifoldGerm I x) r) = r x := rfl

/-- Two smooth functions have the same germ at `x` if and only if they agree near `x`. -/
theorem algebraMap_manifoldGerm_eq_iff {r s : C^∞⟮I, M; ℝ⟯} :
    algebraMap C^∞⟮I, M; ℝ⟯ (ManifoldGerm I x) r = algebraMap C^∞⟮I, M; ℝ⟯ (ManifoldGerm I x) s ↔
      ∀ᶠ y in 𝓝 x, r y = s y :=
  Subtype.ext_iff.trans Germ.coe_eq

theorem algebraMap_manifoldGerm_eq_zero_iff {r : C^∞⟮I, M; ℝ⟯} :
    algebraMap C^∞⟮I, M; ℝ⟯ (ManifoldGerm I x) r = 0 ↔ ∀ᶠ y in 𝓝 x, r y = 0 := by
  rw [← map_zero (algebraMap C^∞⟮I, M; ℝ⟯ (ManifoldGerm I x))]
  exact algebraMap_manifoldGerm_eq_iff

variable (I) in
/-- The maximal ideal of the smooth functions that vanish at the point `x`. -/
def manifoldPointIdeal (x : M) : Ideal C^∞⟮I, M; ℝ⟯ :=
  RingHom.ker ((manifoldGermValue I x).comp (algebraMap C^∞⟮I, M; ℝ⟯ (ManifoldGerm I x)))

theorem mem_manifoldPointIdeal {r : C^∞⟮I, M; ℝ⟯} : r ∈ manifoldPointIdeal I x ↔ r x = 0 := Iff.rfl

/-- The functions that vanish at `x` form a maximal ideal. -/
instance isMaximal_manifoldPointIdeal (x : M) : (manifoldPointIdeal I x).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ fun c ↦ ⟨algebraMap ℝ C^∞⟮I, M; ℝ⟯ c, rfl⟩

variable [FiniteDimensional ℝ K] [IsManifold I ∞ M] [T2Space M]

/-- Every germ of a smooth function is the germ of a smooth function on the whole manifold. -/
theorem algebraMap_manifoldGerm_surjective :
    Function.Surjective (algebraMap C^∞⟮I, M; ℝ⟯ (ManifoldGerm I x)) := by
  rintro ⟨_, f, hf, rfl⟩
  obtain ⟨χ, one, hχ⟩ := exists_bump I hf
  refine ⟨⟨fun y ↦ χ y * f y, contMDiff_of_tsupport fun y hy ↦ ?_⟩,
    Subtype.ext (Germ.coe_eq.mpr ?_)⟩
  · exact χ.contMDiff.contMDiffAt.mul (hχ (closure_mono (fun z hz ↦ left_ne_zero_of_mul hz) hy))
  · filter_upwards [one] with y hy
    exact (congrArg (· * f y) hy).trans (one_mul _)

/-- The ring of the germs at `x` is the localization of the algebra of smooth functions at the
maximal ideal of the functions that vanish at `x`. -/
instance isLocalization_manifoldGerm (x : M) :
    IsLocalization.AtPrime (ManifoldGerm I x) (manifoldPointIdeal I x) := by
  refine (isLocalization_iff _ _).mpr ⟨fun s ↦ ?_, fun g ↦ ?_, fun {r s} h ↦ ?_⟩
  · have ne : (s : C^∞⟮I, M; ℝ⟯) x ≠ 0 := s.2
    have near : ∀ᶠ y in 𝓝 x, (s : C^∞⟮I, M; ℝ⟯) y ≠ 0 :=
      (s : C^∞⟮I, M; ℝ⟯).contMDiff.continuous.continuousAt.eventually_ne ne
    refine IsUnit.of_mul_eq_one ⟨_, fun y ↦ ((s : C^∞⟮I, M; ℝ⟯) y)⁻¹, ?_, rfl⟩
      (Subtype.ext (Germ.coe_eq.mpr ?_))
    · filter_upwards [near] with y hy
      exact (s : C^∞⟮I, M; ℝ⟯).contMDiff.contMDiffAt.inv₀ hy
    · filter_upwards [near] with y hy
      exact mul_inv_cancel₀ hy
  · obtain ⟨r, rfl⟩ := algebraMap_manifoldGerm_surjective g
    exact ⟨⟨r, 1⟩, by rw [OneMemClass.coe_one, map_one, mul_one]⟩
  · obtain ⟨χ, one, hχ⟩ := exists_bump I (algebraMap_manifoldGerm_eq_iff.mp h)
    refine ⟨⟨χ, fun zero ↦ one_ne_zero (one.self_of_nhds.symm.trans zero)⟩,
      ContMDiffMap.ext fun y ↦ ?_⟩
    change χ y * r y = χ y * s y
    by_cases hy : χ y = 0
    · rw [hy, zero_mul, zero_mul]
    · rw [show r y = s y from hχ (subset_tsupport _ hy)]

/-- The ring of the germs at `x` is flat over the algebra of smooth functions. -/
instance flat_manifoldGerm (x : M) : Module.Flat C^∞⟮I, M; ℝ⟯ (ManifoldGerm I x) :=
  IsLocalization.flat _ (manifoldPointIdeal I x).primeCompl

/-- The ring of the germs at `x` is a local ring. -/
instance isLocalRing_manifoldGerm (x : M) : IsLocalRing (ManifoldGerm I x) :=
  IsLocalization.AtPrime.isLocalRing _ (manifoldPointIdeal I x)

/-! ### Derivations -/

/-- A derivation of the algebra of smooth functions does not increase supports: if a function
vanishes near a point, then so does its image. -/
theorem eventually_derivation_eq_zero (D : Derivation ℝ C^∞⟮I, M; ℝ⟯ C^∞⟮I, M; ℝ⟯)
    {r : C^∞⟮I, M; ℝ⟯} (h : ∀ᶠ y in 𝓝 x, r y = 0) : ∀ᶠ y in 𝓝 x, D r y = 0 := by
  obtain ⟨χ, one, hχ⟩ := exists_bump I h
  have zero : χ * r = 0 := ContMDiffMap.ext fun y ↦ by
    change χ y * r y = 0
    by_cases hy : χ y = 0
    · rw [hy, zero_mul]
    · rw [show r y = 0 from hχ (subset_tsupport _ hy), mul_zero]
  filter_upwards [one, h] with y hy hr
  have value : χ y * D r y + r y * D χ y = 0 := by
    have := congrArg D zero
    rw [D.leibniz, map_zero] at this
    exact DFunLike.congr_fun this y
  rwa [hy, hr, one_mul, zero_mul, add_zero] at value

/-- A derivation of the algebra of smooth functions preserves the kernel of the map to the germs. -/
theorem algebraMap_derivation_eq_zero (D : Derivation ℝ C^∞⟮I, M; ℝ⟯ C^∞⟮I, M; ℝ⟯)
    (r : C^∞⟮I, M; ℝ⟯) (h : IsScalarTower.toAlgHom ℝ C^∞⟮I, M; ℝ⟯ (ManifoldGerm I x) r = 0) :
    IsScalarTower.toAlgHom ℝ C^∞⟮I, M; ℝ⟯ (ManifoldGerm I x) (D r) = 0 :=
  algebraMap_manifoldGerm_eq_zero_iff.mpr
    (eventually_derivation_eq_zero D (algebraMap_manifoldGerm_eq_zero_iff.mp h))

/-- The derivation of the ring of germs at `x` that is induced by a derivation of the algebra of
smooth functions. -/
def derivationGerm (x : M) (D : Derivation ℝ C^∞⟮I, M; ℝ⟯ C^∞⟮I, M; ℝ⟯) :
    Derivation ℝ (ManifoldGerm I x) (ManifoldGerm I x) :=
  Derivation.liftOfSurjective (f := IsScalarTower.toAlgHom ℝ C^∞⟮I, M; ℝ⟯ (ManifoldGerm I x))
    algebraMap_manifoldGerm_surjective (algebraMap_derivation_eq_zero D)

@[simp] theorem derivationGerm_algebraMap (D : Derivation ℝ C^∞⟮I, M; ℝ⟯ C^∞⟮I, M; ℝ⟯)
    (r : C^∞⟮I, M; ℝ⟯) :
    derivationGerm x D (algebraMap C^∞⟮I, M; ℝ⟯ (ManifoldGerm I x) r) =
      algebraMap C^∞⟮I, M; ℝ⟯ (ManifoldGerm I x) (D r) :=
  Derivation.liftOfSurjective_apply
    (f := IsScalarTower.toAlgHom ℝ C^∞⟮I, M; ℝ⟯ (ManifoldGerm I x))
    algebraMap_manifoldGerm_surjective (algebraMap_derivation_eq_zero D) r

/-- Two derivations of the ring of germs are equal if they agree on the germs of the smooth
functions on the manifold. -/
theorem derivation_manifoldGerm_ext {D D' : Derivation ℝ (ManifoldGerm I x) (ManifoldGerm I x)}
    (h : ∀ r : C^∞⟮I, M; ℝ⟯, D (algebraMap C^∞⟮I, M; ℝ⟯ (ManifoldGerm I x) r) =
      D' (algebraMap C^∞⟮I, M; ℝ⟯ (ManifoldGerm I x) r)) : D = D' :=
  Derivation.ext fun g ↦ by
    obtain ⟨r, rfl⟩ := algebraMap_manifoldGerm_surjective g
    exact h r

variable (I) in
/-- The derivations of the algebra of smooth functions are mapped to the induced derivations of the
ring of germs at `x`. This map is linear over the smooth functions. -/
def germDerivation (x : M) : Derivation ℝ C^∞⟮I, M; ℝ⟯ C^∞⟮I, M; ℝ⟯ →ₗ[C^∞⟮I, M; ℝ⟯]
    Derivation ℝ (ManifoldGerm I x) (ManifoldGerm I x) where
  toFun := derivationGerm x
  map_add' D D' := derivation_manifoldGerm_ext fun r ↦ by
    rw [_root_.add_apply, derivationGerm_algebraMap, derivationGerm_algebraMap,
      derivationGerm_algebraMap, _root_.add_apply, map_add]
  map_smul' s D := derivation_manifoldGerm_ext fun r ↦ by
    rw [RingHom.id_apply, _root_.smul_apply, derivationGerm_algebraMap,
      derivationGerm_algebraMap, _root_.smul_apply, smul_eq_mul, map_mul, Algebra.smul_def]

/-- The derivation of the ring of germs that is induced by `D` maps the germ of `r` to the germ of
`D r`. -/
@[simp] theorem germDerivation_algebraMap (D : Derivation ℝ C^∞⟮I, M; ℝ⟯ C^∞⟮I, M; ℝ⟯)
    (r : C^∞⟮I, M; ℝ⟯) :
    germDerivation I x D (algebraMap C^∞⟮I, M; ℝ⟯ (ManifoldGerm I x) r) =
      algebraMap C^∞⟮I, M; ℝ⟯ (ManifoldGerm I x) (D r) :=
  derivationGerm_algebraMap D r

/-- The map from the derivations of the algebra of smooth functions to those of the ring of germs is
compatible with the Lie brackets. -/
theorem germDerivation_lie (D D' : Derivation ℝ C^∞⟮I, M; ℝ⟯ C^∞⟮I, M; ℝ⟯) :
    germDerivation I x ⁅D, D'⁆ = ⁅germDerivation I x D, germDerivation I x D'⁆ :=
  derivation_manifoldGerm_ext fun r ↦ by
    change derivationGerm x ⁅D, D'⁆ _ = ⁅derivationGerm x D, derivationGerm x D'⁆ _
    rw [Derivation.commutator_apply, derivationGerm_algebraMap, derivationGerm_algebraMap,
      derivationGerm_algebraMap, derivationGerm_algebraMap, derivationGerm_algebraMap,
      Derivation.commutator_apply, map_sub]

end Resolution
