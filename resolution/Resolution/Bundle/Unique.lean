module

public import Resolution.Bundle.Model
import Mathlib.Geometry.Manifold.BumpFunction

/-!
# The exterior dg model over a vector bundle: uniqueness

Let the base of the vector bundle `W` be a finite-dimensional Hausdorff manifold. The products of
smooth sections of `W` generate the exterior powers over the total space, after multiplication by
bump functions on the base. So the conditions of Proposition 9.3 determine the strict dg Lie
algebroid.
-/

@[expose] public section

noncomputable section

open Bundle CliffordAlgebra TopologicalSpace
open scoped ContDiff Manifold

namespace Resolution

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Type} [TopologicalSpace S]
  [ChartedSpace E S] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {W : S → Type}
  [∀ s, AddCommGroup (W s)] [∀ s, Module ℝ (W s)] [∀ s, TopologicalSpace (W s)]
  [TopologicalSpace (TotalSpace F W)] [FiberBundle F W] [VectorBundle ℝ F W]

/-! ### Functions on the base -/

variable (F W) in
/-- A smooth function on the base as a function on the total space. -/
def pullBase (θ : C^∞⟮𝓘(ℝ, E), S; ℝ⟯) : TotalFunction E F W :=
  θ.comp ⟨π F W, Bundle.contMDiff_proj W⟩

omit [∀ s, AddCommGroup (W s)] [∀ s, Module ℝ (W s)] [VectorBundle ℝ F W] in
@[simp] theorem pullBase_apply (θ : C^∞⟮𝓘(ℝ, E), S; ℝ⟯) (x : TotalSpace F W) :
    pullBase F W θ x = θ x.proj := rfl

omit [NormedSpace ℝ F] [∀ s, AddCommGroup (W s)] [∀ s, Module ℝ (W s)] [VectorBundle ℝ F W] in
/-- If a function on the total space vanishes at all points over the zeros of a function `χ` on the
base, then its support lies over the support of `χ`. -/
theorem proj_mem_tsupport {χ : S → ℝ} {h : TotalSpace F W → ℝ} (H : ∀ x, χ x.proj = 0 → h x = 0)
    {x : TotalSpace F W} (hx : x ∈ tsupport h) : x.proj ∈ tsupport χ := by
  have subset : Function.support h ⊆ π F W ⁻¹' tsupport χ := fun y hy ↦
    subset_tsupport χ fun zero ↦ hy (H y zero)
  exact closure_minimal subset
    ((isClosed_tsupport χ).preimage (FiberBundle.continuous_proj F W)) hx

/-- For every neighborhood of a point of a finite-dimensional Hausdorff manifold there is a smooth
function with support in the neighborhood which is equal to one near the point. -/
theorem exists_bump {K H M : Type} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
    [TopologicalSpace H] (I : ModelWithCorners ℝ K H) [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M] {x : M} {U : Set M} (hU : U ∈ nhds x) :
    ∃ χ : C^∞⟮I, M; ℝ⟯, (∀ᶠ y in nhds x, χ y = 1) ∧ tsupport χ ⊆ U := by
  obtain ⟨f, -, hf⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) x).mem_iff.mp hU
  exact ⟨⟨f, f.contMDiff⟩, f.eventuallyEq_one, hf⟩

variable [FiniteDimensional ℝ F]

/-! ### Products of sections generate the exterior powers -/

/-- The coefficients of the elements of an exterior power with respect to the products of standard
basis vectors can be chosen linearly. -/
theorem exists_coefficients (n k : ℕ) : ∃ ℓ : (Fin k → Fin n) →
    Module.Dual ℝ (ExteriorAlgebra ℝ (Fin n → ℝ)), ∀ y ∈ ⋀[ℝ]^k (Fin n → ℝ),
      y = ∑ I, ℓ I y • ExteriorAlgebra.ιMulti ℝ k fun j ↦ Pi.single (I j) 1 := by
  let f : ((Fin k → Fin n) → ℝ) →ₗ[ℝ] ExteriorAlgebra ℝ (Fin n → ℝ) :=
    Fintype.linearCombination ℝ fun I ↦ ExteriorAlgebra.ιMulti ℝ k fun j ↦ Pi.single (I j) 1
  have range : LinearMap.range f = ⋀[ℝ]^k (Fin n → ℝ) := by
    rw [Fintype.range_linearCombination, span_ιMulti_single]
  obtain ⟨g, hg⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨g', hg'⟩ := LinearMap.exists_extend g
  refine ⟨fun I ↦ LinearMap.proj I ∘ₗ g', fun y hy ↦ ?_⟩
  have mem : y ∈ LinearMap.range f := range ▸ hy
  have extended : g' y = g ⟨y, mem⟩ := LinearMap.congr_fun hg' ⟨y, mem⟩
  have value := congrArg Subtype.val (LinearMap.congr_fun hg ⟨y, mem⟩)
  change f (g ⟨y, mem⟩) = y at value
  rw [← extended] at value
  exact value.symm

variable [ContMDiffVectorBundle ∞ F W 𝓘(ℝ, E)] {e : Trivialization F (π F W)}
  [MemTrivializationAtlas e]

/-- The product of a frame section with a function supported in the domain of the frame. -/
def frameSection (χ : C^∞⟮𝓘(ℝ, E), S; ℝ⟯) (hχ : tsupport χ ⊆ e.baseSet)
    (j : Fin (Module.finrank ℝ F)) : Cₛ^∞⟮𝓘(ℝ, E); F, W⟯ :=
  ⟨fun s ↦ χ s • coframeMap e s (Pi.single j 1), by
    refine ContMDiffOn.smul_section_of_tsupport χ.contMDiff.contMDiffOn e.open_baseSet hχ ?_
    refine e.contMDiffOn_section_baseSet_iff.mpr ((contMDiffOn_const
      (c := (modelCoordinates F).symm (Pi.single j 1))).congr fun s hs ↦ ?_)
    exact (congrFun (e.coe_linearMapAt_of_mem (R := ℝ) hs) _).symm.trans (e.linearMapAt_symmₗ hs _)⟩

theorem frameSection_apply (χ : C^∞⟮𝓘(ℝ, E), S; ℝ⟯) (hχ : tsupport χ ⊆ e.baseSet)
    (j : Fin (Module.finrank ℝ F)) (s : S) :
    frameSection χ hχ j s = χ s • coframeMap e s (Pi.single j 1) := rfl

/-- The product of a function on the base that is supported in the domain of a frame with a
component of a smooth section in this frame. -/
def frameCoefficient (χ : C^∞⟮𝓘(ℝ, E), S; ℝ⟯) (hχ : tsupport χ ⊆ e.baseSet)
    (a : exteriorSections E F W)
    (ℓ : Module.Dual ℝ (ExteriorAlgebra ℝ (Coord (Module.finrank ℝ F)))) : TotalFunction E F W :=
  ⟨fun x ↦ χ x.proj * ℓ (ExteriorAlgebra.map (frameMap e x.proj) (a.1 x)), by
    refine contMDiff_of_tsupport fun x hx ↦ ?_
    have hs := hχ (proj_mem_tsupport (fun y zero ↦ by simp only [zero, zero_mul]) hx)
    have value := a.2.2 e (ℓ ∘ₗ (ExteriorAlgebra.map (modelCoordinates F).toLinearMap).toLinearMap)
    have smooth := (value.contMDiffAt (e.open_source.mem_nhds (e.mem_source.mpr hs)))
    refine ((pullBase F W χ).contMDiff.contMDiffAt.mul smooth).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ congrArg (χ y.proj * ℓ ·) ?_)
    exact (DFunLike.congr_fun (ExteriorAlgebra.map_comp_map (e.linearMapAt ℝ y.proj)
      (modelCoordinates F).toLinearMap) (a.1 y)).symm⟩

/-- A section of an exterior power, multiplied by a power of a function which is supported in the
domain of a frame, is a combination of products of smooth sections of `W`. -/
theorem smul_mem_span_basicWedge (χ : C^∞⟮𝓘(ℝ, E), S; ℝ⟯) (hχ : tsupport χ ⊆ e.baseSet) {i : ℕ}
    {a : exteriorSections E F W} (ha : a ∈ exteriorPart E F W i) :
    pullBase F W (χ ^ (i + 3)) • a ∈
      Submodule.span (TotalFunction E F W) (Set.range (basicWedge (k := i))) := by
  obtain ⟨ℓ, hℓ⟩ := exists_coefficients (Module.finrank ℝ F) (i + 2)
  have eq : pullBase F W (χ ^ (i + 3)) • a =
      ∑ I, frameCoefficient χ hχ a (ℓ I) • basicWedge fun k ↦ frameSection χ hχ (I k) := by
    refine exteriorSections_ext fun x ↦ ?_
    let value : exteriorSections E F W →+ ExteriorAlgebra ℝ (W x.proj) :=
      AddMonoidHom.mk' (fun a ↦ a.1 x) fun _ _ ↦ rfl
    refine Eq.trans ?_ (map_sum value _ _).symm
    change χ x.proj ^ (i + 3) • a.1 x = ∑ I, (χ x.proj *
      ℓ I (ExteriorAlgebra.map (frameMap e x.proj) (a.1 x))) •
        ExteriorAlgebra.ιMulti ℝ (i + 2) fun k ↦ χ x.proj • coframeMap e x.proj (Pi.single (I k) 1)
    by_cases hs : x.proj ∈ e.baseSet
    · have scalar (I : Fin (i + 2) → Fin (Module.finrank ℝ F)) :
          ExteriorAlgebra.ιMulti ℝ (i + 2) (fun k ↦
            χ x.proj • coframeMap e x.proj (Pi.single (I k) 1)) = χ x.proj ^ (i + 2) •
              ExteriorAlgebra.map (coframeMap e x.proj)
                (ExteriorAlgebra.ιMulti ℝ (i + 2) fun k ↦ Pi.single (I k) 1) := by
        rw [ExteriorAlgebra.map_apply_ιMulti]
        refine ((ExteriorAlgebra.ιMulti ℝ (i + 2)).toMultilinearMap.map_smul_univ
          (fun _ ↦ χ x.proj) _).trans ?_
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rfl
      have expand := congrArg (ExteriorAlgebra.map (coframeMap e x.proj))
        (hℓ _ (map_mem_exteriorPower (frameMap e x.proj) (ha x)))
      rw [map_coframeMap_frameMap hs, map_sum] at expand
      conv_lhs => rw [expand, Finset.smul_sum]
      refine Finset.sum_congr rfl fun I _ ↦ ?_
      rw [scalar, map_smul, smul_smul, smul_smul]
      congr 1
      ring
    · have zero : χ x.proj = 0 := by
        by_contra h
        exact hs (hχ (subset_tsupport _ h))
      simp only [zero, zero_mul, zero_smul, Finset.sum_const_zero, ne_eq, Nat.succ_ne_zero,
        not_false_eq_true, zero_pow]
  rw [eq]
  exact sum_mem fun I _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

/-! ### Uniqueness -/

variable [FiniteDimensional ℝ E] [T2Space S] [IsManifold 𝓘(ℝ, E) ∞ S]

omit [FiniteDimensional ℝ F] [∀ s, AddCommGroup (W s)] [∀ s, Module ℝ (W s)]
  [VectorBundle ℝ F W] [ContMDiffVectorBundle ∞ F W 𝓘(ℝ, E)] in
/-- Functions on the total space are determined by their products with powers of bump functions on
the base. -/
theorem eq_of_forall_pullBase_mul {r r' : TotalFunction E F W} (k : ℕ)
    (h : ∀ (s : S) (χ : C^∞⟮𝓘(ℝ, E), S; ℝ⟯), tsupport χ ⊆ (trivializationAt F W s).baseSet →
      pullBase F W (χ ^ k) * r = pullBase F W (χ ^ k) * r') : r = r' := by
  refine ContMDiffMap.ext fun x ↦ ?_
  obtain ⟨χ, one, hχ⟩ := exists_bump 𝓘(ℝ, E) ((trivializationAt F W x.proj).open_baseSet.mem_nhds
    (mem_baseSet_trivializationAt F W x.proj))
  have value : χ x.proj ^ k * r x = χ x.proj ^ k * r' x := DFunLike.congr_fun (h x.proj χ hχ) x
  rwa [one.self_of_nhds, one_pow, one_mul, one_mul] at value

omit [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F W 𝓘(ℝ, E)] in
/-- Sections over the total space are determined by their products with powers of bump functions on
the base. -/
theorem eq_of_forall_pullBase_smul {a b : exteriorSections E F W} (k : ℕ)
    (h : ∀ (s : S) (χ : C^∞⟮𝓘(ℝ, E), S; ℝ⟯), tsupport χ ⊆ (trivializationAt F W s).baseSet →
      pullBase F W (χ ^ k) • a = pullBase F W (χ ^ k) • b) : a = b := by
  refine exteriorSections_ext fun x ↦ ?_
  obtain ⟨χ, one, hχ⟩ := exists_bump 𝓘(ℝ, E) ((trivializationAt F W x.proj).open_baseSet.mem_nhds
    (mem_baseSet_trivializationAt F W x.proj))
  have value : χ x.proj ^ k • a.1 x = χ x.proj ^ k • b.1 x :=
    congrArg (fun c : exteriorSections E F W ↦ c.1 x) (h x.proj χ hχ)
  rwa [one.self_of_nhds, one_pow, one_smul, one_smul] at value

variable {B : FibreForm E F W}
  {A A' : StrictDGLieAlgebroid ℝ (TotalFunction E F W) (exteriorSections E F W)}

/-- The conditions of Proposition 9.3 determine the strict dg Lie algebroid. It is not assumed that
the anchor takes values in the vertical vector fields; this follows from the conditions
(`IsBundleModel.anchor_apply`). -/
theorem IsBundleModel.unique (h : IsBundleModel B A) (h' : IsBundleModel B A') : A = A' := by
  have part : A.part = A'.part := funext fun i ↦ (h.part_eq i).trans (h'.part_eq i).symm
  refine StrictDGLieAlgebroid.ext_of_generators part (G := fun i ↦ Set.range (basicWedge (k := i)))
    (Θ := fun i ↦ {θ | ∃ (s : S) (χ : C^∞⟮𝓘(ℝ, E), S; ℝ⟯),
      tsupport χ ⊆ (trivializationAt F W s).baseSet ∧ pullBase F W (χ ^ (i + 3)) = θ})
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rintro i _ ⟨u, rfl⟩
    exact h.basicWedge_mem u
  · exact fun i a b H ↦ eq_of_forall_pullBase_smul (i + 3) fun s χ hχ ↦ H _ ⟨s, χ, hχ, rfl⟩
  · exact fun r r' H ↦ eq_of_forall_pullBase_mul 3 fun s χ hχ ↦ H _ ⟨s, χ, hχ, rfl⟩
  · rintro i a ha _ ⟨s, χ, hχ, rfl⟩
    exact smul_mem_span_basicWedge χ hχ (h.part_eq i ▸ ha)
  · rintro i _ ⟨u, rfl⟩
    exact exteriorSections_ext fun x ↦ (h.d_eq i _ (h.basicWedge_mem u) x).trans
      (h'.d_eq i _ (h'.basicWedge_mem u) x).symm
  · rintro _ ⟨u, rfl⟩
    refine Derivation.ext fun r ↦ ContMDiffMap.ext fun x ↦ ?_
    rw [pair_eq u, h.anchor_eq, h'.anchor_eq]
  · rintro i j _ ⟨u, rfl⟩ _ ⟨v, rfl⟩
    exact exteriorSections_ext fun x ↦ (h.bracket_eq u v x).trans (h'.bracket_eq u v x).symm

variable (B) in
/-- **The exterior dg model over a vector bundle** (Proposition 9.3). Let `W` be a smooth real
vector bundle of finite rank over a finite-dimensional Hausdorff manifold `S`, and let `B` be a
smooth family of symmetric bilinear forms on the fibres. Then there is exactly one strict dg Lie
algebroid over the smooth functions on the total space of `W` with the smooth sections of
`π^*⋀ⁱ⁺² W` in degree `-i`, the contraction with `B(ξ, ·)` as differential, the anchor of the
quadratic-orbit fields, and the given brackets of products of smooth sections of `W`. No assumption
on the rank of the forms is used. -/
theorem existsUnique_isBundleModel : ∃! A, IsBundleModel B A :=
  existsUnique_of_exists_of_unique (exists_isBundleModel B) fun _ _ h h' ↦ h.unique h'

end Resolution
