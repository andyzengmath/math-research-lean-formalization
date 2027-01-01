module

public import GlobalResolutions.MCTangentSeparation
public import GlobalResolutions.SectionExactness
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.Geometry.Manifold.VectorField.LieBracket
public import Mathlib.RingTheory.Derivation.Lie
import GlobalResolutions.BodyAnchor
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame

/-!
# Vector fields and derivations

A smooth vector field `X` on a manifold `M` gives the derivation `f ↦ X f` of the algebra of smooth
functions on `M`. In the results below `M` is finite-dimensional and Hausdorff. It can have a
boundary and corners, except where it is said otherwise.

## Main definitions

* `SmoothVectorField`: the module of smooth vector fields, which are the smooth sections of the
  tangent bundle.
* `vectorFieldDerivation`: the derivation along a vector field, as a linear map over the smooth
  functions.
* `vectorFieldBracket`: the Lie bracket of smooth vector fields, from Mathlib's `mlieBracket`.
* `vectorFieldEquiv`: on a manifold without boundary the smooth vector fields are the derivations.

## Main results

* `vectorFieldDerivation_injective`: a vector field is determined by its derivation.
* `vectorFieldDerivation_bracket`: the derivation along the Lie bracket is the commutator.
* `exists_vectorFieldDerivation_eq`: a derivation which is locally the derivation along a vector
  field is the derivation along a vector field.
* `vectorFieldDerivation_surjective`: on a manifold without boundary every derivation is the
  derivation along a vector field. The proof uses Hadamard's lemma in a chart.
* `anchorDerivation_eq`: the derivations `anchorDerivation` of an anchor are the derivations along
  the images of the sections.
-/

@[expose] public section

noncomputable section

open Bundle TopologicalSpace
open scoped ContDiff Manifold Topology

namespace GlobalResolutions

open Kernel.Bar.MCFunctions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

variable (I M) in
/-- The smooth vector fields on `M` are the smooth sections of the tangent bundle. -/
abbrev SmoothVectorField [IsManifold I 1 M] : Type _ :=
  Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯

section Derivation

variable [IsManifold I 1 M]

/-- The derivation of the smooth functions along a smooth vector field. -/
def vectorFieldDerivation : SmoothVectorField I M →ₗ[C^∞⟮I, M; ℝ⟯]
    Derivation ℝ C^∞⟮I, M; ℝ⟯ C^∞⟮I, M; ℝ⟯ :=
  anchorDerivation (ρ := fun _ => LinearMap.id) contMDiff_id

theorem vectorFieldDerivation_apply (X : SmoothVectorField I M) (f : C^∞⟮I, M; ℝ⟯) (x : M) :
    vectorFieldDerivation X f x = mfderiv I 𝓘(ℝ, ℝ) f x (X x) := rfl

/-- The derivation which a smooth anchor gives for a section is the derivation along the image of
the section. -/
theorem anchorDerivation_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {W : M → Type*}
    [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
    [TopologicalSpace (TotalSpace F W)] [FiberBundle F W] [VectorBundle ℝ F W]
    {ρ : ∀ x, W x →ₗ[ℝ] TangentSpace I x} (hρ : IsSmoothBundleMap I F E ρ) :
    anchorDerivation hρ = vectorFieldDerivation ∘ₗ sectionMap hρ := rfl

end Derivation

variable [IsManifold I ∞ M]

/-- A smooth vector field on a finite-dimensional Hausdorff manifold is determined by its
derivation. -/
theorem vectorFieldDerivation_injective [FiniteDimensional ℝ E] [T2Space M] :
    Function.Injective (vectorFieldDerivation (I := I) (M := M)) := fun _ _ h =>
  ContMDiffSection.ext fun x => tangent_ext fun f => DFunLike.congr_fun (DFunLike.congr_fun h f) x

/-! ### The Lie bracket -/

section Bracket

variable [FiniteDimensional ℝ E]

/-- The Lie bracket of smooth vector fields. -/
def vectorFieldBracket (X Y : SmoothVectorField I M) : SmoothVectorField I M :=
  ⟨VectorField.mlieBracket I X Y, by
    have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
    have : IsManifold I (∞ + 1) M := inferInstanceAs (IsManifold I ∞ M)
    have : IsManifold I (minSmoothness ℝ 2) M := by
      rw [minSmoothness_of_isRCLikeNormedField]
      infer_instance
    exact ContMDiff.mlieBracket_vectorField (m := ⊤) (n := ⊤) X.contMDiff Y.contMDiff (by simp)⟩

theorem vectorFieldBracket_apply (X Y : SmoothVectorField I M) (x : M) :
    vectorFieldBracket X Y x = VectorField.mlieBracket I X Y x := rfl

private theorem vectorFieldBracket_add_right (X Y Z : SmoothVectorField I M) :
    vectorFieldBracket X (Y + Z) = vectorFieldBracket X Y + vectorFieldBracket X Z := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  exact ContMDiffSection.ext fun x => VectorField.mlieBracket_add_right
    ((Y.contMDiff x).mdifferentiableAt (by simp)) ((Z.contMDiff x).mdifferentiableAt (by simp))

private theorem vectorFieldBracket_smul_right (X : SmoothVectorField I M) (f : C^∞⟮I, M; ℝ⟯)
    (Y : SmoothVectorField I M) :
    vectorFieldBracket X (f • Y) = vectorFieldDerivation X f • Y + f • vectorFieldBracket X Y := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  exact ContMDiffSection.ext fun x => VectorField.mlieBracket_smul_right
    ((f.contMDiff x).mdifferentiableAt (by simp)) ((Y.contMDiff x).mdifferentiableAt (by simp))

/-- The Jacobi identity for the Lie bracket of smooth vector fields. -/
theorem vectorFieldBracket_jacobi (X Y Z : SmoothVectorField I M) :
    vectorFieldBracket X (vectorFieldBracket Y Z) =
      vectorFieldBracket (vectorFieldBracket X Y) Z +
        vectorFieldBracket Y (vectorFieldBracket X Z) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have : IsManifold I (minSmoothness ℝ 3) M := by
    rw [minSmoothness_of_isRCLikeNormedField]
    infer_instance
  have le : minSmoothness ℝ 2 ≤ ∞ := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out
  exact ContMDiffSection.ext fun x => VectorField.leibniz_identity_mlieBracket_apply
    ((X.contMDiff x).of_le le) ((Y.contMDiff x).of_le le) ((Z.contMDiff x).of_le le)

/-- The derivation along the Lie bracket of two smooth vector fields is the commutator of the
derivations along the fields. -/
theorem vectorFieldDerivation_bracket [T2Space M] (X Y : SmoothVectorField I M) :
    vectorFieldDerivation (vectorFieldBracket X Y) =
      ⁅vectorFieldDerivation X, vectorFieldDerivation Y⁆ := by
  -- compare the two sides of the Jacobi identity for the fields `X`, `Y` and `f • Z`
  have key (f : C^∞⟮I, M; ℝ⟯) (Z : SmoothVectorField I M) :
      vectorFieldDerivation X (vectorFieldDerivation Y f) • Z =
        vectorFieldDerivation (vectorFieldBracket X Y) f • Z +
          vectorFieldDerivation Y (vectorFieldDerivation X f) • Z := by
    have jacobi := vectorFieldBracket_jacobi X Y (f • Z)
    simp only [vectorFieldBracket_smul_right, vectorFieldBracket_add_right] at jacobi
    rw [vectorFieldBracket_jacobi X Y Z, smul_add] at jacobi
    rw [← sub_eq_zero] at jacobi ⊢
    rw [← jacobi]
    abel
  refine Derivation.ext fun f => ContMDiffMap.ext fun x => ?_
  rw [Derivation.commutator_apply]
  rcases subsingleton_or_nontrivial E with h | h
  · have zero (X : SmoothVectorField I M) (f : C^∞⟮I, M; ℝ⟯) : vectorFieldDerivation X f x = 0 := by
      have : X x = 0 := Subsingleton.elim (α := E) _ _
      exact (congrArg (mfderiv I 𝓘(ℝ, ℝ) f x) this).trans (map_zero _)
    refine (zero _ f).trans (Eq.symm ?_)
    exact (congrArg₂ (· - ·) (zero _ _) (zero _ _)).trans (sub_zero 0)
  · obtain ⟨e, he⟩ := exists_ne (0 : E)
    obtain ⟨Z, hZ⟩ := exists_section_apply_eq (I := I) (F := E)
      (W := (TangentSpace I : M → Type _)) (x := x) e
    have value : vectorFieldDerivation X (vectorFieldDerivation Y f) x • Z x =
        vectorFieldDerivation (vectorFieldBracket X Y) f x • Z x +
          vectorFieldDerivation Y (vectorFieldDerivation X f) x • Z x :=
      DFunLike.congr_fun (key f Z) x
    rw [← add_smul, hZ] at value
    exact eq_sub_of_add_eq (smul_left_injective ℝ he value).symm

end Bracket

/-! ### Every derivation is a vector field -/

section Surjective

private theorem continuousLinearMapAt_localFrame {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {W : M → Type*} [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)]
    [∀ x, TopologicalSpace (W x)] [TopologicalSpace (TotalSpace F W)] [FiberBundle F W]
    [VectorBundle ℝ F W] (e : Trivialization F (TotalSpace.proj : TotalSpace F W → M))
    [MemTrivializationAtlas e] {ι : Type*} (b : Module.Basis ι ℝ F) {x : M} (hx : x ∈ e.baseSet)
    (i : ι) : e.continuousLinearMapAt ℝ x (e.localFrame b i x) = b i := by
  rw [e.localFrame_apply_of_mem_baseSet b hx]
  exact (congrFun (e.coe_linearMapAt_of_mem hx) _).trans
    ((e.linearEquivAt ℝ x hx).apply_symm_apply (b i))

variable [FiniteDimensional ℝ E] [T2Space M]

/-- A derivation of the smooth functions which is near each point the derivation along a smooth
vector field is the derivation along a smooth vector field. -/
theorem exists_vectorFieldDerivation_eq {D : Derivation ℝ C^∞⟮I, M; ℝ⟯ C^∞⟮I, M; ℝ⟯}
    (h : ∀ x₀ : M, ∃ X : SmoothVectorField I M, ∀ᶠ x in 𝓝 x₀, ∀ f : C^∞⟮I, M; ℝ⟯,
      vectorFieldDerivation X f x = D f x) :
    ∃ X : SmoothVectorField I M, vectorFieldDerivation X = D := by
  choose X hX using h
  have near (x₀ : M) : ∀ᶠ x in 𝓝 x₀, X x x = X x₀ x := (hX x₀).mono fun x hx =>
    tangent_ext fun f => ((hX x).self_of_nhds f).trans (hx f).symm
  refine ⟨⟨fun x => X x x, fun x₀ => ((X x₀).contMDiff x₀).congr_of_eventuallyEq
    ((near x₀).mono fun x hx => congrArg (TotalSpace.mk' E x) hx)⟩, ?_⟩
  exact Derivation.ext fun f => ContMDiffMap.ext fun x => (hX x).self_of_nhds f

/-- The value of a derivation at a point depends only on the function near the point. -/
private theorem derivation_congr (D : Derivation ℝ C^∞⟮I, M; ℝ⟯ C^∞⟮I, M; ℝ⟯)
    {f g : C^∞⟮I, M; ℝ⟯} {x : M} (h : ∀ᶠ y in 𝓝 x, f y = g y) : D f x = D g x := by
  obtain ⟨U, hU, open_U, mem⟩ := eventually_nhds_iff.mp h
  obtain ⟨χ, -, one, zero, -⟩ := exists_cutoff_section (I := I) (F := ℝ)
    (W := Bundle.Trivial M ℝ) open_U (s := fun _ => 0)
    (fun y _ => Bundle.contMDiffWithinAt_section_iff.mpr contMDiffWithinAt_const) mem
  have product : χ * (f - g) = 0 := ContMDiffMap.ext fun y => by
    change χ y * (f y - g y) = 0
    by_cases hy : y ∈ U
    · rw [hU y hy, sub_self, mul_zero]
    · rw [zero y hy, zero_mul]
  have value : χ x * (D f x - D g x) + (f x - g x) * D χ x = 0 := by
    have := DFunLike.congr_fun (congrArg D product) x
    rw [Derivation.leibniz, map_sub, map_zero] at this
    exact this
  rw [one.self_of_nhds, hU x mem, sub_self, zero_mul, add_zero, one_mul] at value
  exact sub_eq_zero.mp value

/-- Hadamard's lemma for the value of a derivation at a point `x` of the domain of the chart `φ`.
The functions `y i` are near `x` the coordinates, and the vectors `Z i x` have the coordinates
`b i`. -/
private theorem derivation_eq_sum (D : Derivation ℝ C^∞⟮I, M; ℝ⟯ C^∞⟮I, M; ℝ⟯) {x₀ x : M}
    (source : x ∈ (extChartAt I x₀).source)
    (target : (extChartAt I x₀).target ∈ 𝓝 (extChartAt I x₀ x)) {n : ℕ}
    (b : Module.Basis (Fin n) ℝ E) {y : Fin n → C^∞⟮I, M; ℝ⟯}
    (hy : ∀ i, ∀ᶠ z in 𝓝 x, y i z = b.equivFunL (extChartAt I x₀ z) i)
    {Z : Fin n → SmoothVectorField I M}
    (hZ : ∀ i, mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) x (Z i x) = b i) (f : C^∞⟮I, M; ℝ⟯) :
    D f x = ∑ i, D (y i) x * vectorFieldDerivation (Z i) f x := by
  let φ := extChartAt I x₀
  let L := b.equivFunL
  let a := L (φ x)
  have open_source : IsOpen φ.source := isOpen_extChartAt_source x₀
  have near_source : ∀ᶠ z in 𝓝 x, z ∈ φ.source := open_source.mem_nhds source
  have smooth_φ : ContMDiffOn I 𝓘(ℝ, E) ∞ φ φ.source := by
    rw [extChartAt_source]
    exact contMDiffOn_extChartAt
  have continuous_φ : ContinuousAt φ x := continuousAt_extChartAt' source
  -- the function in the coordinates, extended to the vector space
  obtain ⟨F, hF⟩ := exists_function_eventuallyEq (I := 𝓘(ℝ, E)) (M := E) isOpen_interior
    (f := fun z => f (φ.symm z)) (f.contMDiff.comp_contMDiffOn
      ((contMDiffOn_extChartAt_symm x₀).mono interior_subset))
    (mem_interior_iff_mem_nhds.mpr target)
  let G : (Fin n → ℝ) → ℝ := fun z => F (L.symm z)
  have smooth_G : ContDiff ℝ ∞ G := F.contMDiff.contDiff.comp L.symm.contDiff
  have hG : ∀ᶠ z in 𝓝 x, f z = G (L (φ z)) := by
    filter_upwards [near_source, continuous_φ.eventually hF] with z hz eq
    change _ = F (L.symm (L (φ z)))
    rw [L.symm_apply_apply, eq, φ.left_inv hz]
  obtain ⟨g, smooth_g, hg, expand⟩ := Smooth.hadamard smooth_G a
  choose r hr using fun i => exists_function_eventuallyEq open_source
    (f := fun z => g i (L (φ z)))
    (((smooth_g i).comp L.contDiff).contMDiff.comp_contMDiffOn smooth_φ) source
  have coordinate (i : Fin n) : y i x = a i := (hy i).self_of_nhds
  -- the expansion near the point and its derivation
  let c (t : ℝ) : C^∞⟮I, M; ℝ⟯ := algebraMap ℝ C^∞⟮I, M; ℝ⟯ t
  let ev (z : M) : C^∞⟮I, M; ℝ⟯ →+* ℝ := ContMDiffMap.evalRingHom z
  have hf : ∀ᶠ z in 𝓝 x, f z = (c (f x) + ∑ i, (y i - c (y i x)) * r i) z := by
    filter_upwards [hG, Filter.eventually_all.mpr hy, Filter.eventually_all.mpr hr]
      with z hz hyz hrz
    have value : (c (f x) + ∑ i, (y i - c (y i x)) * r i) z =
        f x + ∑ i, (y i z - y i x) * r i z :=
      (map_add (ev z) (c (f x)) (∑ i, (y i - c (y i x)) * r i)).trans (congrArg (f x + ·)
        (map_sum (ev z) (fun i => (y i - c (y i x)) * r i) Finset.univ))
    have sum : ∑ i, (y i z - y i x) * r i z = ∑ i, (L (φ z) i - a i) * g i (L (φ z)) :=
      Finset.sum_congr rfl fun i _ => by rw [hyz, hrz, coordinate]
    rw [value, sum, ← expand, hz, show f x = G a from hG.self_of_nhds, add_sub_cancel]
  have derivative : D f x = ∑ i, r i x * D (y i) x := by
    rw [derivation_congr D hf, map_add, D.map_algebraMap, zero_add, map_sum]
    change ev x _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Derivation.leibniz, map_sub, D.map_algebraMap, sub_zero]
    change (y i x - y i x) * D (r i) x + r i x * D (y i) x = _
    rw [sub_self, zero_mul, zero_add]
  -- the partial derivatives
  have chain : HasMFDerivAt I 𝓘(ℝ, ℝ) f x
      (((fderiv ℝ G a).comp L.toContinuousLinearMap).comp (mfderiv I 𝓘(ℝ, E) φ x)) := by
    have outer : HasFDerivAt (G ∘ L) ((fderiv ℝ G a).comp L.toContinuousLinearMap) (φ x) :=
      HasFDerivAt.comp (g := G) (φ x) (smooth_G.differentiable (by simp) a).hasFDerivAt
        L.hasFDerivAt
    have inner : HasMFDerivAt I 𝓘(ℝ, E) φ x (mfderiv I 𝓘(ℝ, E) φ x) :=
      (mdifferentiableAt_extChartAt (by rwa [← extChartAt_source I])).hasMFDerivAt
    exact (outer.hasMFDerivAt.comp x inner).congr_of_eventuallyEq hG
  rw [derivative]
  refine Finset.sum_congr rfl fun i _ => ?_
  have partial_deriv : vectorFieldDerivation (Z i) f x = r i x := by
    rw [vectorFieldDerivation_apply, chain.mfderiv]
    change fderiv ℝ G a (L (mfderiv I 𝓘(ℝ, E) φ x (Z i x))) = _
    have unit : L (b i) = Pi.single i 1 := funext fun j => (b.equivFun_self i j).trans <| by
      rw [Pi.single_apply]
      exact ite_congr (propext eq_comm) (fun _ => rfl) fun _ => rfl
    rw [hZ, unit, (hr i).self_of_nhds, hg]
  rw [mul_comm, partial_deriv]

/-- Near a point a derivation is the derivation along a smooth vector field. By Hadamard's lemma
the components of the field are the values of the derivation on the coordinate functions. -/
private theorem exists_local_vectorField [BoundarylessManifold I M]
    (D : Derivation ℝ C^∞⟮I, M; ℝ⟯ C^∞⟮I, M; ℝ⟯) (x₀ : M) :
    ∃ X : SmoothVectorField I M, ∀ᶠ x in 𝓝 x₀, ∀ f : C^∞⟮I, M; ℝ⟯,
      vectorFieldDerivation X f x = D f x := by
  let φ := extChartAt I x₀
  let b := Module.finBasis ℝ E
  let e := trivializationAt E (TangentSpace I : M → Type _) x₀
  have mem : x₀ ∈ φ.source := mem_extChartAt_source x₀
  have open_source : IsOpen φ.source := isOpen_extChartAt_source x₀
  have base : e.baseSet = φ.source := by
    rw [TangentBundle.trivializationAt_baseSet, extChartAt_source]
  have smooth_φ : ContMDiffOn I 𝓘(ℝ, E) ∞ φ φ.source := by
    rw [extChartAt_source]
    exact contMDiffOn_extChartAt
  -- global functions and vector fields which are near `x₀` the coordinates and their fields
  choose y hy using fun i => exists_function_eventuallyEq open_source
    (f := fun x => b.equivFunL (φ x) i)
    (((ContinuousLinearMap.proj i : (Fin _ → ℝ) →L[ℝ] ℝ).comp
      b.equivFunL.toContinuousLinearMap).contDiff.contMDiff.comp_contMDiffOn smooth_φ) mem
  choose Z hZ using fun i => exists_section_eventuallyEq (I := I) e.open_baseSet
    (e.contMDiffOn_localFrame_baseSet ∞ b i) (base ▸ mem)
  refine ⟨∑ i, D (y i) • Z i, ?_⟩
  have target₀ : φ.target ∈ 𝓝 (φ x₀) := mem_interior_iff_mem_nhds.mp
    (I.isInteriorPoint_iff.mp BoundarylessManifold.isInteriorPoint)
  have target : ∀ᶠ x in 𝓝 x₀, φ.target ∈ 𝓝 (φ x) :=
    (continuousAt_extChartAt x₀).eventually (eventually_mem_nhds_iff.mpr target₀)
  filter_upwards [open_source.mem_nhds mem, target, Filter.eventually_all.mpr fun i =>
    (hy i).eventually_nhds, Filter.eventually_all.mpr hZ] with x source target hy hZ f
  have hb : x ∈ e.baseSet := base ▸ source
  rw [derivation_eq_sum D source target b hy (fun i => ?_) f, vectorFieldDerivation_apply,
    section_sum_apply, map_sum]
  · exact Finset.sum_congr rfl fun i _ => map_smul (mfderiv I 𝓘(ℝ, ℝ) f x) (D (y i) x) (Z i x)
  · rw [extChartAt_source] at source
    rw [← TangentBundle.continuousLinearMapAt_trivializationAt source, hZ]
    exact continuousLinearMapAt_localFrame e b hb i

/-- **Derivations are vector fields.** On a finite-dimensional Hausdorff manifold without boundary
every derivation of the smooth functions is the derivation along a smooth vector field. -/
theorem vectorFieldDerivation_surjective [BoundarylessManifold I M] :
    Function.Surjective (vectorFieldDerivation (I := I) (M := M)) := fun D =>
  exists_vectorFieldDerivation_eq (exists_local_vectorField D)

variable (I M) in
/-- On a finite-dimensional Hausdorff manifold without boundary the module of the smooth vector
fields is the module of the derivations of the smooth functions. By `vectorFieldDerivation_bracket`
the Lie bracket of vector fields becomes the commutator. -/
def vectorFieldEquiv [BoundarylessManifold I M] : SmoothVectorField I M ≃ₗ[C^∞⟮I, M; ℝ⟯]
    Derivation ℝ C^∞⟮I, M; ℝ⟯ C^∞⟮I, M; ℝ⟯ :=
  LinearEquiv.ofBijective vectorFieldDerivation
    ⟨vectorFieldDerivation_injective, vectorFieldDerivation_surjective⟩

end Surjective

end GlobalResolutions
