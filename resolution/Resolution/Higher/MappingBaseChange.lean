module

public import Resolution.Higher.FamilyBaseChange
public import Resolution.Higher.Mapping

/-!
# Extension of scalars for the spaces of morphisms of weight zero

Let `φ : 𝓐 → 𝓐'` be a homomorphism of dg algebras, and let `s'` and `t'` be the extensions of two
`L∞`-algebroids `s` and `t` from `𝓐` to `𝓐'`, as in `existsUnique_family_over`. Let the modules of
`s` and of `t` have weights. The elements of given weight over `𝓐'` are the images of those over
`𝓐`.

* `WeightZeroHomotopic.of_extends`: if two `L∞`-morphisms from `s` to `t` are homotopic with weight
  zero, then so are their extensions.
* `nonempty_weightZeroMaps_iso`: let `φ` and the maps of the modules be injective. Then the space of
  the `L∞`-morphisms of weight zero from `s` to `t` is isomorphic to the space of those from `s'` to
  `t'`. The isomorphism that is constructed in the proof is the extension of families of morphisms.
-/

@[expose] public section

noncomputable section

open CategoryTheory DirectSum HolFol HolFol.GSym TensorProduct Simplicial Opposite

universe u

namespace Resolution

section BaseChange

variable {k A A' W W' M M' L L' : Type u} [Field k] [CharZero k] [Ring A] [Algebra k A] [Ring A']
  [Algebra k A'] {𝓐 : Cdga k A} {𝓐' : Cdga k A'} {φ : CdgaHom 𝓐 𝓐'}
  [AddCommGroup W] [Module k W] [Module A W] [IsScalarTower k A W]
  [AddCommGroup W'] [Module k W'] [Module A' W'] [IsScalarTower k A' W']
  [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
  [AddCommGroup M'] [Module k M'] [Module A' M'] [IsScalarTower k A' M']
  [AddCommGroup L] [Module k L] [Module A L] [IsScalarTower k A L]
  [AddCommGroup L'] [Module k L'] [Module A' L'] [IsScalarTower k A' L']
  {𝓦 : DGModule 𝓐 W} {𝓦' : DGModule 𝓐' W'} {𝓜 : DGModule 𝓐 M} {𝓜' : DGModule 𝓐' M'}
  {𝓛 : DGModule 𝓐 L} {𝓛' : DGModule 𝓐' L'} {j : W →ₗ[k] W'} {i : M →ₗ[k] M'} {g : L →ₗ[k] L'}
  {s : LInfAlgebroid 𝓦.toGrModule} {hs : ∀ x, s.q (ι 𝓦.gr x) = 𝓦.d x}
  {s' : LInfAlgebroid 𝓦'.toGrModule} {hs' : ∀ x, s'.q (ι 𝓦'.gr x) = 𝓦'.d x}
  {t : LInfAlgebroid 𝓜.toGrModule} {ht : ∀ x, t.q (ι 𝓜.gr x) = 𝓜.d x}
  {t' : LInfAlgebroid 𝓜'.toGrModule} {ht' : ∀ x, t'.q (ι 𝓜'.gr x) = 𝓜'.d x}
  {ℓ : LInfAlgebroid 𝓛.toGrModule} {ℓ' : LInfAlgebroid 𝓛'.toGrModule}
  {p : W →ₗ[A] L} {q : M →ₗ[A] L} {p' : W' →ₗ[A'] L'} {q' : M' →ₗ[A'] L'}

/-- **Extension of scalars for homotopies of weight zero.** In the situation of
`existsUnique_family_over` let `Φ₀'` and `Φ₁'` be the extensions of two morphisms `Φ₀` and `Φ₁` that
are homotopic with weight zero. Then `Φ₀'` and `Φ₁'` are homotopic with weight zero, where the
elements of weight `d` of `𝓦'` and of `𝓜'` are the images of those of `𝓦` and of `𝓜`. -/
theorem WeightZeroHomotopic.of_extends (hj : IsBaseChange φ 𝓦.toGrModule 𝓦'.toGrModule j)
    (hjs : IsStrictHomOver φ s.toPreLInfAlgebroid s'.toPreLInfAlgebroid j)
    (hi : IsStrictHomOver φ t.toPreLInfAlgebroid t'.toPreLInfAlgebroid i)
    (hg : IsStrictHomOver φ ℓ.toPreLInfAlgebroid ℓ'.toPreLInfAlgebroid g)
    (hp : IsStrictHom s.toPreLInfAlgebroid ℓ.toPreLInfAlgebroid p)
    (hq : IsStrictHom t.toPreLInfAlgebroid ℓ.toPreLInfAlgebroid q)
    (hp' : IsStrictHom s'.toPreLInfAlgebroid ℓ'.toPreLInfAlgebroid p')
    (hq' : IsStrictHom t'.toPreLInfAlgebroid ℓ'.toPreLInfAlgebroid q')
    (hgp : ∀ x, p' (j x) = g (p x)) (hgq : ∀ y, q' (i y) = g (q y))
    (hℓ : ∀ x, ℓ.q (ι 𝓛.gr x) = 𝓛.d x) (hℓ' : ∀ x, ℓ'.q (ι 𝓛'.gr x) = 𝓛'.d x)
    (hinj : ∀ x, (∀ a, ℓ.Q a (ι 𝓛.gr x) = 0) → x = 0)
    {𝒰 : ℤ → Submodule k W} [Decomposition 𝒰] (h𝒰 : Compatible 𝓦.gr 𝒰) {𝒱 : ℤ → Submodule k M}
    {Φ₀ Φ₁ : LInfHom s.toPreLInfAlgebroid t.toPreLInfAlgebroid}
    (H : WeightZeroHomotopic 𝒰 𝒱 hs ht Φ₀ Φ₁)
    {Φ₀' Φ₁' : LInfHom s'.toPreLInfAlgebroid t'.toPreLInfAlgebroid}
    (h₀ : ∀ c, Φ₀'.F (GSym.map j hj.map_mem c) = i (Φ₀.F c))
    (h₁ : ∀ c, Φ₁'.F (GSym.map j hj.map_mem c) = i (Φ₁.F c)) :
    WeightZeroHomotopic (fun d ↦ (𝒰 d).map j) (fun d ↦ (𝒱 d).map i) hs' ht' Φ₀' Φ₁' := by
  obtain ⟨H, hH, H₀, H₁⟩ := H
  obtain ⟨H', hH', -⟩ := existsUnique_family_over (𝓑 := formCdga k 1) (hs' := hs') (ht' := ht')
    hℓ hℓ' hj hjs hi hg hp hq hp' hq' hgp hgq hinj H
  -- the restrictions of the extended family to the endpoints
  have key {ψ : CdgaHom (formCdga k 1) (formCdga k 0)}
      {Φ : LInfHom s.toPreLInfAlgebroid t.toPreLInfAlgebroid}
      {Φ' : LInfHom s'.toPreLInfAlgebroid t'.toPreLInfAlgebroid}
      (hΦ : ∀ c, Φ'.F (GSym.map j hj.map_mem c) = i (Φ.F c))
      (h : ∀ c, bmap 𝓜.toGrModule ψ (H.F (incS (formCdga k 1) 𝓦.toGrModule c)) =
        tmk (formCdga k 0) 𝓜.toGrModule 1 (Φ.F c)) (c : GSym 𝓦'.gr) :
      bmap 𝓜'.toGrModule ψ (H'.F (incS (formCdga k 1) 𝓦'.toGrModule c)) =
        tmk (formCdga k 0) 𝓜'.toGrModule 1 (Φ'.F c) := by
    refine map_eq_baseEquiv_iff.1 (family_ext_of_isBaseChange hj fun c ↦ ?_) c
    rw [LInfHom.baseEquiv_incS, hΦ, ← bmapS_incS (𝓑 := formCdga k 1) ψ, LInfHom.map_spec,
      (family_extends_iff hj.map_mem).1 hH', bmap_tensorMap, h, tensorMap_tmk]
  refine ⟨H', ?_, key h₀ H₀, key h₁ H₁⟩
  have hw := HasWeight.of_extends (compatible_tensorWeight (𝓑 := formCdga k 1) h𝒰)
    (tensorMap_mem hj.map_mem) hH' hH
  rwa [map_tensorWeight, map_tensorWeight] at hw

/-- **Extension of scalars for the spaces of morphisms of weight zero.** In the situation of
`existsUnique_family_over` let `φ` and the maps `i` and `g` be injective, and in `ℓ'` let every
element with zero anchor be zero. Let the modules of `s` and of `t` have weights, where the elements
of weight `d` of `𝓦'` and of `𝓜'` are the images of those of `𝓦` and of `𝓜`. Then the space of the
`L∞`-morphisms of weight zero from `s` to `t` is isomorphic to the space of those from `s'` to `t'`.
The isomorphism that is constructed in the proof is the extension of families of morphisms; the
statement does not record this. -/
theorem nonempty_weightZeroMaps_iso (hφ : Function.Injective φ.toAlgHom)
    (inj_i : Function.Injective i) (inj_g : Function.Injective g)
    (hj : IsBaseChange φ 𝓦.toGrModule 𝓦'.toGrModule j)
    (hjs : IsStrictHomOver φ s.toPreLInfAlgebroid s'.toPreLInfAlgebroid j)
    (hi : IsStrictHomOver φ t.toPreLInfAlgebroid t'.toPreLInfAlgebroid i)
    (hg : IsStrictHomOver φ ℓ.toPreLInfAlgebroid ℓ'.toPreLInfAlgebroid g)
    (hp : IsStrictHom s.toPreLInfAlgebroid ℓ.toPreLInfAlgebroid p)
    (hq : IsStrictHom t.toPreLInfAlgebroid ℓ.toPreLInfAlgebroid q)
    (hp' : IsStrictHom s'.toPreLInfAlgebroid ℓ'.toPreLInfAlgebroid p')
    (hq' : IsStrictHom t'.toPreLInfAlgebroid ℓ'.toPreLInfAlgebroid q')
    (hgp : ∀ x, p' (j x) = g (p x)) (hgq : ∀ y, q' (i y) = g (q y))
    (hℓ : ∀ x, ℓ.q (ι 𝓛.gr x) = 𝓛.d x) (hℓ' : ∀ x, ℓ'.q (ι 𝓛'.gr x) = 𝓛'.d x)
    (hinj : ∀ x, (∀ a, ℓ.Q a (ι 𝓛.gr x) = 0) → x = 0)
    (hinj' : ∀ x, (∀ a, ℓ'.Q a (ι 𝓛'.gr x) = 0) → x = 0)
    {𝒰 : ℤ → Submodule k W} [Decomposition 𝒰] (h𝒰 : Compatible 𝓦.gr 𝒰) (𝒱 : ℤ → Submodule k M) :
    Nonempty ((weightZeroMaps 𝒰 𝒱 hs ht h𝒰.symm : SSet.{u}) ≅
      weightZeroMaps (fun d ↦ (𝒰 d).map j) (fun d ↦ (𝒱 d).map i) hs' ht'
        (h𝒰.symm.map hj.map_mem)) := by
  choose e he using fun (a : SimplexCategoryᵒᵖ) (Φ : (mapSSet hs ht).obj a) ↦
    existsUnique_family_over (𝓑 := formCdga k a.unop.len) (hs' := hs') (ht' := ht') hℓ hℓ' hj hjs hi
      hg hp hq hp' hq' hgp hgq hinj Φ
  have weight (a : SimplexCategoryᵒᵖ) (Φ : (weightZeroMaps 𝒰 𝒱 hs ht h𝒰.symm).obj a) :
      e a Φ.1 ∈ (weightZeroMaps (fun d ↦ (𝒰 d).map j) (fun d ↦ (𝒱 d).map i) hs' ht'
        (h𝒰.symm.map hj.map_mem)).obj a := by
    have hw := HasWeight.of_extends (compatible_tensorWeight (𝓑 := formCdga k a.unop.len) h𝒰)
      (tensorMap_mem hj.map_mem) (he a Φ.1).1 Φ.2
    rwa [map_tensorWeight, map_tensorWeight] at hw
  refine ⟨NatIso.ofComponents (fun a ↦ Equiv.toIso (Equiv.ofBijective
    (fun Φ ↦ ⟨e a Φ.1, weight a Φ⟩) ⟨fun Φ Ψ h ↦ ?_, fun Φ' ↦ ?_⟩)) fun {a b} f ↦ ?_⟩
  · refine Subtype.ext (LInfHom.ext (LinearMap.ext fun z ↦
      tensorMap_injective (𝓜 := 𝓜.toGrModule) (𝓜' := 𝓜'.toGrModule) inj_i ?_))
    have h' : e a Φ.1 = e a Ψ.1 := congrArg Subtype.val h
    rw [← (he a Φ.1).1, ← (he a Ψ.1).1, h']
  · obtain ⟨Φ', hw⟩ := Φ'
    -- the values on the words over `𝓐` are elements over `𝓐`
    change HasWeight (𝓦'.tensor (formCdga k a.unop.len)).gr
      (tensorWeight (formCdga k a.unop.len) 𝓦'.toGrModule fun d ↦ (𝒰 d).map j)
      (tensorWeight (formCdga k a.unop.len) 𝓜'.toGrModule fun d ↦ (𝒱 d).map i) 0
      (LInfHom.F Φ') at hw
    rw [← map_tensorWeight (𝓜 := 𝓦.toGrModule), ← map_tensorWeight (𝓜 := 𝓜.toGrModule)] at hw
    have mem := tensorMap_mem (𝓑 := formCdga k a.unop.len) (𝓜 := 𝓦.toGrModule)
      (𝓜' := 𝓦'.toGrModule) hj.map_mem
    obtain ⟨Φ, hΦ⟩ := exists_family_restrict (𝓑 := formCdga k a.unop.len) (hs := hs) (ht := ht) hℓ
      hℓ' hφ inj_i inj_g hjs hi hg hq hp' hq' hgp hgq hinj' Φ' fun c ↦ by
        rw [← map_tensorMap_incS]
        exact hw.apply_mem_range (compatible_tensorWeight h𝒰) mem _
    exact ⟨⟨Φ, hw.restrict mem (tensorMap_injective inj_i) hΦ⟩,
      Subtype.ext ((he a Φ).2 Φ' hΦ).symm⟩
  · ext Φ
    exact Subtype.ext ((he b _).2 _
      (family_extends_map (formPullback k f.unop) hj.map_mem (he a Φ.1).1)).symm

end BaseChange

end Resolution
