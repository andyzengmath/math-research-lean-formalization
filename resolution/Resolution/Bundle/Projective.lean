module

public import Resolution.Bundle.Generators

/-!
# The module of sections is projective

Let `W` be a smooth real vector bundle of finite rank over a finite-dimensional `σ`-compact
Hausdorff manifold. The smooth sections over the total space of `W` of the exterior powers of degree
at least two, which are the elements of the exterior dg model of Proposition 9.3, form a finitely
generated projective module over the smooth functions on the total space.

If the smooth sections `vᵢ` generate the fibres of `W`, then their products generate the exterior
powers. A smooth right inverse `θ` of the map from the trivial bundle to `W` that is given by the
`vᵢ` defines the coefficients of a section `a` with respect to these products as linear functions of
`a` (`sum_coefficients_ιMulti`).
-/

@[expose] public section

noncomputable section

open Bundle TopologicalSpace
open scoped ContDiff Manifold

namespace Resolution

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Type} [TopologicalSpace S]
  [ChartedSpace E S] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {W : S → Type}
  [∀ s, AddCommGroup (W s)] [∀ s, Module ℝ (W s)] [∀ s, TopologicalSpace (W s)]
  [TopologicalSpace (TotalSpace F W)] [FiberBundle F W] [VectorBundle ℝ F W]
  [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F W 𝓘(ℝ, E)]

section Coefficients

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  (θ : Cₛ^∞⟮𝓘(ℝ, E); F →L[ℝ] G, fun s ↦ W s →L[ℝ] Bundle.Trivial S G s⟯)

/-- The image of a smooth section under a smooth family of linear maps from the fibres to a fixed
vector space has smooth components. -/
theorem smoothComponentsAt_map (a : exteriorSections E F W) (x : TotalSpace F W) :
    SmoothComponentsAt (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (fun y : TotalSpace F W ↦
      ExteriorAlgebra.map (θ y.proj : W y.proj →ₗ[ℝ] G) (a.1 y)) x := by
  let e := trivializationAt F W x.proj
  have hs : x.proj ∈ e.baseSet := mem_baseSet_trivializationAt F W x.proj
  have hx : x ∈ e.source := e.mem_source.mpr hs
  let T (s : S) : F →L[ℝ] G := (θ s : W s →L[ℝ] G) ∘L e.symmL ℝ s
  have smooth : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F →L[ℝ] G) ∞ T x.proj := by
    have := ((e.continuousLinearMap (RingHom.id ℝ)
      (trivializationAt G (Bundle.Trivial S G) x.proj)).contMDiffAt_section_iff
        ⟨hs, trivial⟩).mp θ.contMDiff.contMDiffAt
    refine this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
    change T s = (e.continuousLinearMap (RingHom.id ℝ)
      (trivializationAt G (Bundle.Trivial S G) x.proj) ⟨s, θ s⟩).2
    rw [Bundle.Trivialization.continuousLinearMap_apply]
    refine ContinuousLinearMap.ext fun y ↦ ?_
    simp [T]
  refine ((smoothExterior_iff.mp a.2.2 e x hx).map
    (smooth.comp x (Bundle.contMDiff_proj W).contMDiffAt)).congr ?_
  filter_upwards [e.open_source.mem_nhds hx] with y hy
  have : (θ y.proj : W y.proj →ₗ[ℝ] G) = (T y.proj : F →ₗ[ℝ] G) ∘ₗ e.linearMapAt ℝ y.proj :=
    LinearMap.ext fun w ↦
      congrArg (θ y.proj) (e.symmₗ_linearMapAt (e.mem_source.mp hy) w).symm
  rw [this, ← ExteriorAlgebra.map_comp_map]
  rfl

/-- The function `ℓ(⋀θ(a))` on the total space, for a linear form `ℓ` on an exterior algebra. It
depends linearly on the section `a`. -/
def coframeCoefficient (ℓ : Module.Dual ℝ (ExteriorAlgebra ℝ G)) :
    exteriorSections E F W →ₗ[TotalFunction E F W] TotalFunction E F W where
  toFun a := ⟨fun x ↦ ℓ (ExteriorAlgebra.map (θ x.proj : W x.proj →ₗ[ℝ] G) (a.1 x)),
    fun x ↦ smoothComponentsAt_map θ a x ℓ⟩
  map_add' a b := ContMDiffMap.ext fun x ↦ by
    change ℓ (ExteriorAlgebra.map _ (a.1 x + b.1 x)) = _
    rw [map_add, map_add]
    rfl
  map_smul' r a := ContMDiffMap.ext fun x ↦ by
    change ℓ (ExteriorAlgebra.map _ (r x • a.1 x)) = _
    rw [map_smul, map_smul]
    rfl

end Coefficients

/-- Let the vectors `v i` generate the space `M`, with coefficients that are given by a linear map
`t : M → ℝⁿ`. Then the elements of an exterior power of `M` are combinations of the products of the
vectors `v i`, whose coefficients are linear forms in their images under `⋀t`. -/
theorem sum_coefficients_ιMulti {n k : ℕ}
    {ℓ : (Fin k → Fin n) → Module.Dual ℝ (ExteriorAlgebra ℝ (Fin n → ℝ))}
    (hℓ : ∀ y ∈ ⋀[ℝ]^k (Fin n → ℝ),
      y = ∑ I, ℓ I y • ExteriorAlgebra.ιMulti ℝ k fun j ↦ Pi.single (I j) 1)
    {M : Type} [AddCommGroup M] [Module ℝ M] {v : Fin n → M} {t : M →ₗ[ℝ] (Fin n → ℝ)}
    (h : ∀ w, ∑ i, t w i • v i = w) {y : ExteriorAlgebra ℝ M} (hy : y ∈ ⋀[ℝ]^k M) :
    ∑ I, ℓ I (ExteriorAlgebra.map t y) • ExteriorAlgebra.ιMulti ℝ k (fun j ↦ v (I j)) = y := by
  let U : (Fin n → ℝ) →ₗ[ℝ] M := Fintype.linearCombination ℝ v
  have inverse : U ∘ₗ t = LinearMap.id := LinearMap.ext h
  have expand := congrArg (ExteriorAlgebra.map U) (hℓ _ (map_mem_exteriorPower t hy))
  rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, inverse, ExteriorAlgebra.map_id,
    map_sum] at expand
  refine Eq.trans (Finset.sum_congr rfl fun I _ ↦ ?_) expand.symm
  rw [map_smul, ExteriorAlgebra.map_apply_ιMulti]
  exact congrArg (fun u ↦ ℓ I (ExteriorAlgebra.map t y) • ExteriorAlgebra.ιMulti ℝ k u)
    (funext fun j ↦ ((Fintype.linearCombination_apply_single ℝ v (I j) 1).trans
      (one_smul ℝ _)).symm)

variable [FiniteDimensional ℝ E] [T2Space S] [IsManifold 𝓘(ℝ, E) ∞ S] [SigmaCompactSpace S]

variable (E F W) in
/-- There are finitely many sections `w j` over the total space such that every section `a` is a
combination of them whose coefficients depend linearly on `a`. In the proof the `w j` are products
of smooth sections of `W`. -/
theorem exists_splitting : ∃ (J : Type) (_ : Fintype J) (w : J → exteriorSections E F W)
    (c : exteriorSections E F W →ₗ[TotalFunction E F W] J → TotalFunction E F W),
      ∀ a, ∑ j, c a j • w j = a := by
  obtain ⟨n, v, hv⟩ : ∃ (n : ℕ) (v : Fin n → Cₛ^∞⟮𝓘(ℝ, E); F, W⟯), ∀ s, GeneratesAt v s :=
    ⟨_, exists_generatesAt⟩
  obtain ⟨θ, hθ⟩ := exists_coframe hv
  choose ℓ hℓ using fun k : ℕ ↦ exists_coefficients n (k + 2)
  refine ⟨Σ k : Fin (Module.finrank ℝ F), Fin (k + 2) → Fin n, inferInstance,
    fun j ↦ basicWedge fun i ↦ v (j.2 i),
    LinearMap.pi fun j ↦ coframeCoefficient θ (ℓ j.1 j.2 ∘ₗ exteriorComponent (j.1 + 2)),
    fun a ↦ exteriorSections_ext fun x ↦ ?_⟩
  let value : exteriorSections E F W →+ ExteriorAlgebra ℝ (W x.proj) :=
    AddMonoidHom.mk' (fun a ↦ a.1 x) fun _ _ ↦ rfl
  refine (map_sum value _ _).trans ?_
  rw [Fintype.sum_sigma]
  refine Eq.trans ?_ (sum_exteriorComponent_apply a x)
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  let t : W x.proj →ₗ[ℝ] (Fin n → ℝ) := (θ x.proj : W x.proj →L[ℝ] (Fin n → ℝ))
  have := sum_coefficients_ιMulti (hℓ k) (v := fun i ↦ v i x.proj) (t := t) (hθ x.proj)
    (exteriorComponent_mem (k + 2) (a.1 x))
  refine Eq.trans (Finset.sum_congr rfl fun I _ ↦ ?_) this
  rw [map_exteriorComponent]
  rfl

/-- The smooth sections over the total space of the exterior powers of degree at least two form a
projective module. -/
instance projective_exteriorSections :
    Module.Projective (TotalFunction E F W) (exteriorSections E F W) := by
  obtain ⟨J, _, w, c, h⟩ := exists_splitting E F W
  exact Module.Projective.of_split c (Fintype.linearCombination (TotalFunction E F W) w)
    (LinearMap.ext h)

/-- The smooth sections over the total space of the exterior powers of degree at least two form a
finitely generated module. -/
instance finite_exteriorSections :
    Module.Finite (TotalFunction E F W) (exteriorSections E F W) := by
  obtain ⟨J, _, w, c, h⟩ := exists_splitting E F W
  exact Module.Finite.of_surjective (Fintype.linearCombination (TotalFunction E F W) w)
    fun a ↦ ⟨c a, h a⟩

/-- The smooth sections of `π^*⋀ⁱ⁺² W` form a projective module. -/
instance projective_exteriorPart (i : ℕ) :
    Module.Projective (TotalFunction E F W) (exteriorPart E F W i) :=
  .of_split (exteriorPart E F W i).subtype (sectionComponent i)
    (LinearMap.ext sectionComponent_coe)

/-- The smooth sections of `π^*⋀ⁱ⁺² W` form a finitely generated module. -/
instance finite_exteriorPart (i : ℕ) :
    Module.Finite (TotalFunction E F W) (exteriorPart E F W i) :=
  .of_surjective (sectionComponent i) fun a ↦ ⟨a.1, sectionComponent_coe a⟩

end Resolution
