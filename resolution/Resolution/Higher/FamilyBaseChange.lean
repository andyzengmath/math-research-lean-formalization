module

public import HolFol.PolynomialMappings
public import Resolution.Higher.HomBaseChange
public import Resolution.Higher.Parameters

/-!
# Extension of scalars for families of `L∞`-morphisms

Let `φ : 𝓐 → 𝓐'` be a homomorphism of dg algebras, let `𝓑` be a dg algebra of parameters, and let
`s'` and `t'` be extensions of two `L∞`-algebroids `s` and `t` from `𝓐` to `𝓐'`. The families of
`L∞`-morphisms from `s` to `t` with parameters in `𝓑` are the `L∞`-morphisms between the scalar
extensions by `𝓑`. The map `b ⊗ x ↦ b ⊗ i x` of the scalar extensions is `tensorMap`.

Let `s` and `t` have strict morphisms to an `L∞`-algebroid `ℓ` in which an element with zero anchor
is zero, and let `s'` and `t'` have strict morphisms to an extension `ℓ'` of `ℓ`. Then every family
of `L∞`-morphisms from `s` to `t` extends in exactly one way to a family from `s'` to `t'`
(`existsUnique_family_over`). For the proof, a family of morphisms from `s` to `t` is regarded as a
morphism from `s` to the `L∞`-algebroid of those elements of `𝓑 ⊗ t` whose image in `ℓ` is constant,
and the theorem for single morphisms is applied (`existsUnique_hom_of_isBaseChange`). The extension
commutes with homomorphisms of the parameters (`family_extends_map`).

Conversely, let `φ` and the maps of the modules be injective. Then a family from `s'` to `t'` is the
extension of a family from `s` to `t` if its values on the words in the elements of `s` come from
elements of `𝓑 ⊗ t` (`exists_family_restrict`).
-/

@[expose] public section

noncomputable section

open DirectSum HolFol HolFol.GSym TensorProduct

namespace Resolution

/-! ### Scalar extensions of maps -/

section TensorMap

variable {k A A' B B' : Type*} [CommRing k] [Ring A] [Algebra k A] [Ring A'] [Algebra k A']
  [Ring B] [Algebra k B] [Ring B'] [Algebra k B']
  {𝓐 : Cdga k A} {𝓐' : Cdga k A'} {𝓑 : Cdga k B} {𝓑' : Cdga k B'} {φ : CdgaHom 𝓐 𝓐'}
  {M : Type*} [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
  {M' : Type*} [AddCommGroup M'] [Module k M'] [Module A' M'] [IsScalarTower k A' M']
  {𝓜 : GrModule 𝓐 M} {𝓜' : GrModule 𝓐' M'} {i : M →ₗ[k] M'}

variable (𝓑 𝓜 𝓜' i) in
/-- The map `b ⊗ x ↦ b ⊗ i x` of the scalar extensions by parameters. -/
def tensorMap : TMod 𝓑 𝓜 →ₗ[k] TMod 𝓑 𝓜' :=
  (LinearMap.lTensor B i : B ⊗[k] M →ₗ[k] B ⊗[k] M')

omit [IsScalarTower k A M] [IsScalarTower k A' M'] in
theorem tensorMap_tmk (b : B) (x : M) :
    tensorMap 𝓑 𝓜 𝓜' i (tmk 𝓑 𝓜 b x) = tmk 𝓑 𝓜' b (i x) := rfl

omit [IsScalarTower k A M] [IsScalarTower k A' M'] in
/-- The map `tensorMap` is injective if `i` is injective. -/
theorem tensorMap_injective [Module.Flat k B] (hi : Function.Injective i) :
    Function.Injective (tensorMap 𝓑 𝓜 𝓜' i) :=
  Module.Flat.lTensor_preserves_injective_linearMap i hi

/-- The map `tensorMap` has degree zero if `i` has degree zero. -/
theorem tensorMap_mem (hi : ∀ l, ∀ x ∈ 𝓜.gr l, i x ∈ 𝓜'.gr l) (l : ℤ) (y : TMod 𝓑 𝓜)
    (hy : y ∈ (𝓜.tensor 𝓑).gr l) : tensorMap 𝓑 𝓜 𝓜' i y ∈ (𝓜'.tensor 𝓑).gr l :=
  map_mem_of_mem_tmodGr _ _ (fun _ _ hl b hb x hx ↦ by
    rw [tensorMap_tmk, ← hl]
    exact tmk_mem hb (hi _ x hx)) hy

theorem tensorMap_tm_one_smul (b : B) (y : TMod 𝓑 𝓜) :
    tensorMap 𝓑 𝓜 𝓜' i (tm 𝓑 𝓐 b 1 • y) = tm 𝓑 𝓐' b 1 • tensorMap 𝓑 𝓜 𝓜' i y := by
  refine LinearMap.congr_fun (f := tensorMap 𝓑 𝓜 𝓜' i ∘ₗ tensorSmulL 𝓑 𝓜 (tm 𝓑 𝓐 b 1))
    (g := tensorSmulL 𝓑 𝓜' (tm 𝓑 𝓐' b 1) ∘ₗ tensorMap 𝓑 𝓜 𝓜' i)
    (tmk_ext fun _ _ b' _ x _ ↦ ?_) y
  rw [LinearMap.comp_apply, LinearMap.comp_apply, tensorSmulL_apply, tensorSmulL_apply,
    ParamExt.tm_one_smul_tmk, tensorMap_tmk, tensorMap_tmk, ParamExt.tm_one_smul_tmk]

theorem tensorMap_one_tm_smul (hi : IsSemilinear φ 𝓜 𝓜' i) (a : A) (y : TMod 𝓑 𝓜) :
    tensorMap 𝓑 𝓜 𝓜' i (tm 𝓑 𝓐 1 a • y) =
      tm 𝓑 𝓐' 1 (φ.toAlgHom a) • tensorMap 𝓑 𝓜 𝓜' i y := by
  induction a using Decomposition.inductionOn 𝓐.gr with
  | zero => simp
  | add a b ha hb => simp only [map_add, add_smul, ha, hb]
  | homogeneous a =>
    refine LinearMap.congr_fun (f := tensorMap 𝓑 𝓜 𝓜' i ∘ₗ tensorSmulL 𝓑 𝓜 (tm 𝓑 𝓐 1 a))
      (g := tensorSmulL 𝓑 𝓜' (tm 𝓑 𝓐' 1 (φ.toAlgHom a)) ∘ₗ tensorMap 𝓑 𝓜 𝓜' i)
      (tmk_ext fun _ _ b hb x _ ↦ ?_) y
    rw [LinearMap.comp_apply, LinearMap.comp_apply, tensorSmulL_apply, tensorSmulL_apply,
      ParamExt.one_tm_smul_tmk a.2 hb, map_units_smul, tensorMap_tmk, tensorMap_tmk,
      ParamExt.one_tm_smul_tmk (φ.map_mem a.2) hb, hi.map_smul]

omit [IsScalarTower k A M] [IsScalarTower k A' M'] in
theorem bmap_tensorMap (ψ : CdgaHom 𝓑 𝓑') (y : TMod 𝓑 𝓜) :
    bmap 𝓜' ψ (tensorMap 𝓑 𝓜 𝓜' i y) = tensorMap 𝓑' 𝓜 𝓜' i (bmap 𝓜 ψ y) :=
  LinearMap.congr_fun (f := bmap 𝓜' ψ ∘ₗ tensorMap 𝓑 𝓜 𝓜' i)
    (g := tensorMap 𝓑' 𝓜 𝓜' i ∘ₗ bmap 𝓜 ψ) (tmk_ext fun _ _ _ _ _ _ ↦ rfl) y

/-- The map of words that is induced by `tensorMap`, on the words of `𝓜`. -/
theorem map_tensorMap_incS (hi : ∀ l, ∀ x ∈ 𝓜.gr l, i x ∈ 𝓜'.gr l) (c : GSym 𝓜.gr) :
    GSym.map (tensorMap 𝓑 𝓜 𝓜' i) (tensorMap_mem hi) (incS 𝓑 𝓜 c) =
      incS 𝓑 𝓜' (GSym.map i hi c) := by
  rw [incS, incS, GSym.map_map, GSym.map_map]
  congr 2

omit [IsScalarTower k A M] [IsScalarTower k A' M'] in
/-- The images of the elements of weight `d` under `tensorMap` are the elements of weight `d` for
the images of the weights. -/
theorem map_tensorWeight (𝒰 : ℤ → Submodule k M) :
    (fun d ↦ (tensorWeight 𝓑 𝓜 𝒰 d).map (tensorMap 𝓑 𝓜 𝓜' i)) =
      tensorWeight 𝓑 𝓜' fun d ↦ (𝒰 d).map i := funext fun d ↦ by
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 (Submodule.span_le.2 ?_))
    (Submodule.span_le.2 ?_)
  · rintro _ ⟨b, x, hx, rfl⟩
    exact tmk_mem_tensorWeight (𝒰 := fun d ↦ (𝒰 d).map i) b (Submodule.mem_map_of_mem hx)
  · rintro _ ⟨b, y, hy, rfl⟩
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.1 hy
    exact Submodule.mem_map_of_mem (f := tensorMap 𝓑 𝓜 𝓜' i) (tmk_mem_tensorWeight b hx)

end TensorMap

/-! ### Families of morphisms -/

section Families

variable {k A A' B B' : Type*} [Field k] [Algebra ℚ k] [Ring A] [Algebra k A] [Ring A']
  [Algebra k A'] [Ring B] [Algebra k B] [Ring B'] [Algebra k B']
  {𝓐 : Cdga k A} {𝓐' : Cdga k A'} {𝓑 : Cdga k B} {𝓑' : Cdga k B'} {φ : CdgaHom 𝓐 𝓐'}
  {W : Type*} [AddCommGroup W] [Module k W] [Module A W] [IsScalarTower k A W]
  {W' : Type*} [AddCommGroup W'] [Module k W'] [Module A' W'] [IsScalarTower k A' W']
  {M : Type*} [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
  {M' : Type*} [AddCommGroup M'] [Module k M'] [Module A' M'] [IsScalarTower k A' M']
  {𝓦 : DGModule 𝓐 W} {𝓦' : DGModule 𝓐' W'} {𝓜 : DGModule 𝓐 M} {𝓜' : DGModule 𝓐' M'}
  {j : W →ₗ[k] W'} {i : M →ₗ[k] M'}
  {s : LInfAlgebroid 𝓦.toGrModule} {hs : ∀ x, s.q (ι 𝓦.gr x) = 𝓦.d x}
  {s' : LInfAlgebroid 𝓦'.toGrModule} {hs' : ∀ x, s'.q (ι 𝓦'.gr x) = 𝓦'.d x}
  {t : LInfAlgebroid 𝓜.toGrModule} {ht : ∀ x, t.q (ι 𝓜.gr x) = 𝓜.d x}
  {t' : LInfAlgebroid 𝓜'.toGrModule} {ht' : ∀ x, t'.q (ι 𝓜'.gr x) = 𝓜'.d x}

omit [Algebra ℚ k] in
/-- The map `tensorMap` of a strict morphism over `φ` commutes with the brackets of the scalar
extensions. -/
theorem tensorMap_q (hi : IsStrictHomOver φ t.toPreLInfAlgebroid t'.toPreLInfAlgebroid i)
    (z : GSym (𝓜.tensor 𝓑).gr) :
    tensorMap 𝓑 𝓜.toGrModule 𝓜'.toGrModule i ((t.tensor 𝓑 ht).q z) =
      (t'.tensor 𝓑 ht').q (GSym.map _ (tensorMap_mem (𝓜 := 𝓜.toGrModule) (𝓜' := 𝓜'.toGrModule)
        hi.map_mem) z) := by
  let V : GrModule 𝓐 M := 𝓜.toGrModule
  let V' : GrModule 𝓐' M' := 𝓜'.toGrModule
  have hq : ParamExt.BLeib (𝓦 := V) (t.tensor 𝓑 ht).q :=
    ParamExt.bLeib_of_pre (𝓦 := V) (ParamExt.tensor_Q_tm_one (𝓑 := 𝓑) t ht)
  have hq' : ParamExt.BLeib (𝓦 := V') (t'.tensor 𝓑 ht').q :=
    ParamExt.bLeib_of_pre (𝓦 := V') (ParamExt.tensor_Q_tm_one (𝓑 := 𝓑) t' ht')
  refine LinearMap.congr_fun (f := tensorMap 𝓑 V V' i ∘ₗ (t.tensor 𝓑 ht).q)
    (g := (t'.tensor 𝓑 ht').q ∘ₗ
      (GSym.map (tensorMap 𝓑 V V' i) (tensorMap_mem hi.map_mem)).toLinearMap)
    (ParamExt.eq_of_parLin (𝓦 := V) (ρ := ParamExt.parAct 𝓐' (TMod 𝓑 V') (.id 𝓑)) (m := 1)
      (E := fun b x c ↦ counit (V.tensor 𝓑).gr c • tm 𝓑 𝓐' (𝓑.d b) 1 • tmk 𝓑 V' 1 (i x))
      (fun l b hb x c ↦ ?_) (fun l b hb x c ↦ ?_) fun c ↦ ?_) z
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, ← ParamExt.tm_one_smul_one_tmk b x, hq hb,
      map_add, map_units_smul, tensorMap_tm_one_smul, map_smul, tensorMap_tm_one_smul, one_mul,
      ParamExt.parAct_id_apply, tensorMap_tmk]
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      AlgHom.toLinearMap_apply, GSym.map_ι_mul, GSym.map_ι_mul, tensorMap_tmk, tensorMap_tmk,
      ← ParamExt.tm_one_smul_one_tmk b, hq' hb, counit_map, one_mul, ParamExt.parAct_id_apply]
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_tensorMap_incS,
      (t'.tensor_spec 𝓑 ht').2.1, (t.tensor_spec 𝓑 ht).2.1, tensorMap_tmk, hi.map_q]

omit [IsScalarTower k A W] in
/-- Two families of morphisms from `s'` to `t'` are equal if they agree on the words in the images
of the elements of `𝓦`. -/
theorem family_ext_of_isBaseChange (hj : IsBaseChange φ 𝓦.toGrModule 𝓦'.toGrModule j)
    {Φ Ψ : LInfHom (s'.tensor 𝓑 hs').toPreLInfAlgebroid (t'.tensor 𝓑 ht').toPreLInfAlgebroid}
    (h : ∀ c, Φ.F (incS 𝓑 𝓦'.toGrModule (GSym.map j hj.map_mem c)) =
      Ψ.F (incS 𝓑 𝓦'.toGrModule (GSym.map j hj.map_mem c))) : Φ = Ψ := by
  let _ : Module A' (TMod 𝓑 𝓜'.toGrModule) := Module.compHom _ (inclA 𝓑 𝓐').toAlgHom.toRingHom
  have lin (Φ : LInfHom (s'.tensor 𝓑 hs').toPreLInfAlgebroid
      (t'.tensor 𝓑 ht').toPreLInfAlgebroid) :
      IsLin 𝓦'.toGrModule 0 (Φ.F ∘ₗ (incS 𝓑 𝓦'.toGrModule).toLinearMap) := fun l a ha x c ↦ by
    change Φ.F (incS 𝓑 𝓦'.toGrModule (ι 𝓦'.gr (a • x) * c)) =
      (0 * l).negOnePow • tm 𝓑 𝓐' 1 a • Φ.F (incS 𝓑 𝓦'.toGrModule (ι 𝓦'.gr x * c))
    rw [ParamExt.incS_ι_mul, ParamExt.incS_ι_mul, ← ParamExt.one_tm_smul_one_tmk,
      Φ.isLin_F (ParamExt.one_tm_mem ha)]
  exact LInfHom.ext_incS fun c ↦
    LinearMap.congr_fun (eq_of_isBaseChange hj (lin Φ) (lin Ψ) h) c

/-- A family `Φ'` from `s'` to `t'` extends a family `Φ` from `s` to `t` on all words if this is
true on the words of `𝓦`. -/
theorem family_extends_iff (hj : ∀ l, ∀ x ∈ 𝓦.gr l, j x ∈ 𝓦'.gr l)
    {Φ : LInfHom (s.tensor 𝓑 hs).toPreLInfAlgebroid (t.tensor 𝓑 ht).toPreLInfAlgebroid}
    {Φ' : LInfHom (s'.tensor 𝓑 hs').toPreLInfAlgebroid (t'.tensor 𝓑 ht').toPreLInfAlgebroid} :
    (∀ z, Φ'.F (GSym.map (tensorMap 𝓑 𝓦.toGrModule 𝓦'.toGrModule j) (tensorMap_mem hj) z) =
      tensorMap 𝓑 𝓜.toGrModule 𝓜'.toGrModule i (Φ.F z)) ↔
    ∀ c, Φ'.F (incS 𝓑 𝓦'.toGrModule (GSym.map j hj c)) =
      tensorMap 𝓑 𝓜.toGrModule 𝓜'.toGrModule i (Φ.F (incS 𝓑 𝓦.toGrModule c)) := by
  let V : GrModule 𝓐 W := 𝓦.toGrModule
  let V' : GrModule 𝓐' W' := 𝓦'.toGrModule
  let U' : GrModule 𝓐' M' := 𝓜'.toGrModule
  refine ⟨fun h c ↦ by rw [← map_tensorMap_incS, h], fun h z ↦ ?_⟩
  refine LinearMap.congr_fun
    (f := Φ'.F ∘ₗ (GSym.map (tensorMap 𝓑 V V' j) (tensorMap_mem hj)).toLinearMap)
    (g := tensorMap 𝓑 𝓜.toGrModule U' i ∘ₗ Φ.F)
    (ParamExt.ParLin.ext (𝓦 := V) (ρ := ParamExt.parAct 𝓐' (TMod 𝓑 U') (.id 𝓑)) (m := 0)
      (fun l b hb x c ↦ ?_) (fun l b hb x c ↦ ?_) fun c ↦ ?_) z
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      AlgHom.toLinearMap_apply, GSym.map_ι_mul, GSym.map_ι_mul, tensorMap_tmk, tensorMap_tmk,
      ← ParamExt.tm_one_smul_one_tmk b, Φ'.isLin_F (ParamExt.tm_one_mem hb),
      ParamExt.parAct_id_apply]
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, ← ParamExt.tm_one_smul_one_tmk b x,
      Φ.isLin_F (ParamExt.tm_one_mem hb), map_units_smul, tensorMap_tm_one_smul,
      ParamExt.parAct_id_apply]
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      map_tensorMap_incS hj, h]

/-- The extension of families commutes with homomorphisms of the algebras of parameters. -/
theorem family_extends_map (ψ : CdgaHom 𝓑 𝓑') (hj : ∀ l, ∀ x ∈ 𝓦.gr l, j x ∈ 𝓦'.gr l)
    {Φ : LInfHom (s.tensor 𝓑 hs).toPreLInfAlgebroid (t.tensor 𝓑 ht).toPreLInfAlgebroid}
    {Φ' : LInfHom (s'.tensor 𝓑 hs').toPreLInfAlgebroid (t'.tensor 𝓑 ht').toPreLInfAlgebroid}
    (h : ∀ z, Φ'.F (GSym.map (tensorMap 𝓑 𝓦.toGrModule 𝓦'.toGrModule j) (tensorMap_mem hj) z) =
      tensorMap 𝓑 𝓜.toGrModule 𝓜'.toGrModule i (Φ.F z)) (z : GSym (𝓦.tensor 𝓑').gr) :
    (Φ'.map ψ).F (GSym.map (tensorMap 𝓑' 𝓦.toGrModule 𝓦'.toGrModule j) (tensorMap_mem hj) z) =
      tensorMap 𝓑' 𝓜.toGrModule 𝓜'.toGrModule i ((Φ.map ψ).F z) :=
  (family_extends_iff hj).2 (fun c ↦ by
    rw [← bmapS_incS (𝓑 := 𝓑) ψ, ← bmapS_incS (𝓑 := 𝓑) ψ, LInfHom.map_spec, LInfHom.map_spec,
      (family_extends_iff hj).1 h, bmap_tensorMap]) z

/-! ### Families of morphisms over a target with injective anchor -/

section Over

variable {L : Type*} [AddCommGroup L] [Module k L] [Module A L] [IsScalarTower k A L]
  {L' : Type*} [AddCommGroup L'] [Module k L'] [Module A' L'] [IsScalarTower k A' L']
  {𝓛 : DGModule 𝓐 L} {𝓛' : DGModule 𝓐' L'} {ℓ : LInfAlgebroid 𝓛.toGrModule}
  {ℓ' : LInfAlgebroid 𝓛'.toGrModule} {p : W →ₗ[A] L} {q : M →ₗ[A] L} {p' : W' →ₗ[A'] L'}
  {q' : M' →ₗ[A'] L'} {g : L →ₗ[k] L'}

section Cotensor

variable [Nontrivial B] (hℓ : ∀ x, ℓ.q (ι 𝓛.gr x) = 𝓛.d x)
  (hℓ' : ∀ x, ℓ'.q (ι 𝓛'.gr x) = 𝓛'.d x)

omit [Algebra ℚ k] [Nontrivial B] in
private theorem lmap_tensorMap (hgq : ∀ y, q' (i y) = g (q y)) (z : TMod 𝓑 𝓜.toGrModule) :
    lmap 𝓑 (𝓜 := 𝓛'.toGrModule) q' (tensorMap 𝓑 𝓜.toGrModule 𝓜'.toGrModule i z) =
      tensorMap 𝓑 𝓛.toGrModule 𝓛'.toGrModule g (lmap 𝓑 (𝓜 := 𝓛.toGrModule) q z) :=
  LinearMap.congr_fun
    (f := (lmap 𝓑 (𝓦 := 𝓜'.toGrModule) (𝓜 := 𝓛'.toGrModule) q').restrictScalars k ∘ₗ
      tensorMap 𝓑 𝓜.toGrModule 𝓜'.toGrModule i)
    (g := tensorMap 𝓑 𝓛.toGrModule 𝓛'.toGrModule g ∘ₗ
      (lmap 𝓑 (𝓦 := 𝓜.toGrModule) (𝓜 := 𝓛.toGrModule) q).restrictScalars k)
    (tmk_ext fun _ _ b _ y _ ↦ congrArg (tmk 𝓑 𝓛'.toGrModule b) (hgq y)) z

variable (𝓑) in
/-- The map `b ⊗ x ↦ b ⊗ i x` on the elements with constant image. -/
private def cotensorTensorMap (hgq : ∀ y, q' (i y) = g (q y)) :
    cotensorSub 𝓑 𝓜 𝓛 q →ₗ[k] cotensorSub 𝓑 𝓜' 𝓛' q' :=
  (tensorMap 𝓑 𝓜.toGrModule 𝓜'.toGrModule i).restrict fun z hz ↦ mem_cotensorSub.2 <|
    let ⟨m, hm⟩ := mem_cotensorSub.1 hz
    ⟨g m, by rw [lmap_tensorMap hgq, hm, tensorMap_tmk]⟩

omit [Algebra ℚ k] in
private theorem cotensorProj_cotensorTensorMap (hgq : ∀ y, q' (i y) = g (q y))
    (z : cotensorSub 𝓑 𝓜 𝓛 q) : cotensorProj 𝓑 𝓜' 𝓛' q' (cotensorTensorMap 𝓑 hgq z) =
      g (cotensorProj 𝓑 𝓜 𝓛 q z) := by
  refine tmk_one_injective (𝓑 := 𝓑) 𝓛'.toGrModule ?_
  rw [← lmap_cotensor]
  exact (lmap_tensorMap (𝓛 := 𝓛) hgq z.1).trans
    (congrArg (tensorMap 𝓑 𝓛.toGrModule 𝓛'.toGrModule g) (lmap_cotensor z))

omit [Algebra ℚ k] in
/-- The map on the elements with constant image is a strict morphism over `φ`. -/
private theorem isStrictHomOver_cotensorTensorMap
    (hi : IsStrictHomOver φ t.toPreLInfAlgebroid t'.toPreLInfAlgebroid i)
    (hg : IsStrictHomOver φ ℓ.toPreLInfAlgebroid ℓ'.toPreLInfAlgebroid g)
    (hq : IsStrictHom t.toPreLInfAlgebroid ℓ.toPreLInfAlgebroid q)
    (hq' : IsStrictHom t'.toPreLInfAlgebroid ℓ'.toPreLInfAlgebroid q')
    (hgq : ∀ y, q' (i y) = g (q y)) :
    IsStrictHomOver φ (LInfAlgebroid.cotensor 𝓑 ht hℓ hq).toPreLInfAlgebroid
      (LInfAlgebroid.cotensor 𝓑 ht' hℓ' hq').toPreLInfAlgebroid (cotensorTensorMap 𝓑 hgq) := by
  have hm (l : ℤ) (z : cotensorSub 𝓑 𝓜 𝓛 q)
      (hz : z ∈ (DGModule.cotensor 𝓑 hq.map_mem (hq.map_d ht hℓ)).gr l) :
      cotensorTensorMap 𝓑 hgq z ∈ (DGModule.cotensor 𝓑 hq'.map_mem (hq'.map_d ht' hℓ')).gr l :=
    tensorMap_mem hi.map_mem l z.1 hz
  have key (c : GSym (DGModule.cotensor 𝓑 hq.map_mem (hq.map_d ht hℓ)).gr) :
      GSym.map (tensorMap 𝓑 𝓜.toGrModule 𝓜'.toGrModule i) (tensorMap_mem hi.map_mem)
        (GSym.map (cotensorSub 𝓑 𝓜 𝓛 q).subtype (fun _ _ h ↦ h) c) =
      GSym.map (cotensorSub 𝓑 𝓜' 𝓛' q').subtype (fun _ _ h ↦ h)
        (GSym.map (cotensorTensorMap 𝓑 hgq) hm c) := by
    refine (GSym.map_map _ _ c).trans (Eq.trans ?_ (GSym.map_map _ _ c).symm)
    congr 2
  have key' (c : GSym (DGModule.cotensor 𝓑 hq.map_mem (hq.map_d ht hℓ)).gr) :
      GSym.map g hg.map_mem (GSym.map ((cotensorProj 𝓑 𝓜 𝓛 q).restrictScalars k)
        (cotensorProj_mem hq.map_mem (hq.map_d ht hℓ)) c) =
      GSym.map ((cotensorProj 𝓑 𝓜' 𝓛' q').restrictScalars k)
        (cotensorProj_mem hq'.map_mem (hq'.map_d ht' hℓ'))
        (GSym.map (cotensorTensorMap 𝓑 hgq) hm c) := by
    refine (GSym.map_map _ _ c).trans (Eq.trans ?_ (GSym.map_map _ _ c).symm)
    congr 2
    exact LinearMap.ext fun z ↦ (cotensorProj_cotensorTensorMap hgq z).symm
  refine ⟨⟨hm, fun a z ↦ Subtype.ext (tensorMap_one_tm_smul hi.toIsSemilinear a z.1)⟩,
    fun c ↦ Subtype.ext ?_, fun a c ↦ ?_⟩
  · refine (congrArg (tensorMap 𝓑 𝓜.toGrModule 𝓜'.toGrModule i)
      (LInfAlgebroid.coe_cotensor_q ht hℓ hq c)).trans ?_
    rw [tensorMap_q (ht' := ht') hi, LInfAlgebroid.coe_cotensor_q, key]
  · refine (congrArg φ.toAlgHom
      ((LInfAlgebroid.isStrictHom_cotensorProj ht hℓ hq).map_Q a c)).trans ?_
    refine (hg.map_Q _ _).trans (Eq.trans (congrArg (ℓ'.Q _) (key' c)) ?_)
    exact ((LInfAlgebroid.isStrictHom_cotensorProj ht' hℓ' hq').map_Q _ _).symm

include hℓ hℓ' in
/-- **Extension of scalars for families of `L∞`-morphisms over a target with injective anchor.** Let
`𝓦'` be the base change of `𝓦` along `φ`, and let `j`, `i` and `g` be strict morphisms over `φ` that
commute with strict morphisms to `ℓ` and `ℓ'`. In `ℓ` let every element with zero anchor be zero.
Then every family of `L∞`-morphisms from `s` to `t` with parameters in `𝓑` extends in exactly one
way to a family of `L∞`-morphisms from `s'` to `t'`. -/
theorem existsUnique_family_over (hj : IsBaseChange φ 𝓦.toGrModule 𝓦'.toGrModule j)
    (hjs : IsStrictHomOver φ s.toPreLInfAlgebroid s'.toPreLInfAlgebroid j)
    (hi : IsStrictHomOver φ t.toPreLInfAlgebroid t'.toPreLInfAlgebroid i)
    (hg : IsStrictHomOver φ ℓ.toPreLInfAlgebroid ℓ'.toPreLInfAlgebroid g)
    (hp : IsStrictHom s.toPreLInfAlgebroid ℓ.toPreLInfAlgebroid p)
    (hq : IsStrictHom t.toPreLInfAlgebroid ℓ.toPreLInfAlgebroid q)
    (hp' : IsStrictHom s'.toPreLInfAlgebroid ℓ'.toPreLInfAlgebroid p')
    (hq' : IsStrictHom t'.toPreLInfAlgebroid ℓ'.toPreLInfAlgebroid q')
    (hgp : ∀ x, p' (j x) = g (p x)) (hgq : ∀ y, q' (i y) = g (q y))
    (hinj : ∀ x, (∀ a, ℓ.Q a (ι 𝓛.gr x) = 0) → x = 0)
    (Φ : LInfHom (s.tensor 𝓑 hs).toPreLInfAlgebroid (t.tensor 𝓑 ht).toPreLInfAlgebroid) :
    ∃! Φ' : LInfHom (s'.tensor 𝓑 hs').toPreLInfAlgebroid (t'.tensor 𝓑 ht').toPreLInfAlgebroid,
      ∀ z, Φ'.F (GSym.map (tensorMap 𝓑 𝓦.toGrModule 𝓦'.toGrModule j)
        (tensorMap_mem hj.map_mem) z) = tensorMap 𝓑 𝓜.toGrModule 𝓜'.toGrModule i (Φ.F z) := by
  -- the family as a morphism to the elements with constant image
  have mem (c : GSym 𝓦.gr) : lmap 𝓑 (𝓜 := 𝓛.toGrModule) q (Φ.F (incS 𝓑 𝓦.toGrModule c)) =
      tmk 𝓑 𝓛.toGrModule 1 (p (letter 𝓦.gr c)) := by
    rw [LInfHom.lmap_eq_of_injective_anchor hℓ hinj hp hq Φ]
    exact congrArg (lmap 𝓑 (𝓦 := 𝓦.toGrModule) (𝓜 := 𝓛.toGrModule) p) (ParamExt.incS_letter c)
  obtain ⟨Ψ, hΨ⟩ := Φ.exists_cotensor_of_mem ht hℓ hq fun c ↦ mem_cotensorSub.2 ⟨_, mem c⟩
  have over (c : GSym 𝓦.gr) : cotensorProj 𝓑 𝓜 𝓛 q (Ψ.F c) = p (letter 𝓦.gr c) :=
    tmk_one_injective (𝓑 := 𝓑) 𝓛.toGrModule (by rw [← lmap_cotensor, hΨ, mem])
  have hi' := isStrictHomOver_cotensorTensorMap (𝓑 := 𝓑) (ht := ht) (ht' := ht') hℓ hℓ' hi hg hq hq'
    hgq
  obtain ⟨Ψ', hΨ', -⟩ := existsUnique_hom_of_isBaseChange hj hjs hi' Ψ <|
    anchor_eq_of_over (𝓜 := (DGModule.cotensor 𝓑 hq.map_mem (hq.map_d ht hℓ)).toGrModule)
      (𝓜' := (DGModule.cotensor 𝓑 hq'.map_mem (hq'.map_d ht' hℓ')).toGrModule) hj.map_mem
      hi'.map_mem hg.map_mem hp (LInfAlgebroid.isStrictHom_cotensorProj ht hℓ hq) hp'
      (LInfAlgebroid.isStrictHom_cotensorProj ht' hℓ' hq') hgp
      (cotensorProj_cotensorTensorMap hgq) over
  obtain ⟨Φ', hΦ'⟩ := LInfHom.exists_of_cotensor (𝓑 := 𝓑) (hr := hs') ht' hℓ' hq' Ψ'
  refine ⟨Φ', (family_extends_iff hj.map_mem).2 fun c ↦ ?_, fun Θ hΘ ↦
    family_ext_of_isBaseChange hj fun c ↦ ((family_extends_iff hj.map_mem).1 hΘ c).trans ?_⟩
  · rw [hΦ', hΨ', ← hΨ]
    rfl
  · rw [hΦ', hΨ', ← hΨ]
    rfl

include hℓ hℓ' in
/-- **Restriction of families of `L∞`-morphisms.** Let `j`, `i` and `g` be strict morphisms over an
injective `φ` that commute with strict morphisms to `ℓ` and `ℓ'`, and let `i` and `g` be injective.
In `ℓ'` let every element with zero anchor be zero. Let `Φ'` be a family of `L∞`-morphisms from `s'`
to `t'` with parameters in `𝓑` whose values on the words of `𝓦` lie in the image of `𝓑 ⊗ 𝓜`. Then
`Φ'` is the extension of a family of `L∞`-morphisms from `s` to `t`. -/
theorem exists_family_restrict (hφ : Function.Injective φ.toAlgHom)
    (inj_i : Function.Injective i) (inj_g : Function.Injective g)
    (hjs : IsStrictHomOver φ s.toPreLInfAlgebroid s'.toPreLInfAlgebroid j)
    (hi : IsStrictHomOver φ t.toPreLInfAlgebroid t'.toPreLInfAlgebroid i)
    (hg : IsStrictHomOver φ ℓ.toPreLInfAlgebroid ℓ'.toPreLInfAlgebroid g)
    (hq : IsStrictHom t.toPreLInfAlgebroid ℓ.toPreLInfAlgebroid q)
    (hp' : IsStrictHom s'.toPreLInfAlgebroid ℓ'.toPreLInfAlgebroid p')
    (hq' : IsStrictHom t'.toPreLInfAlgebroid ℓ'.toPreLInfAlgebroid q')
    (hgp : ∀ x, p' (j x) = g (p x)) (hgq : ∀ y, q' (i y) = g (q y))
    (hinj : ∀ x, (∀ a, ℓ'.Q a (ι 𝓛'.gr x) = 0) → x = 0)
    (Φ' : LInfHom (s'.tensor 𝓑 hs').toPreLInfAlgebroid (t'.tensor 𝓑 ht').toPreLInfAlgebroid)
    (range : ∀ c, Φ'.F (incS 𝓑 𝓦'.toGrModule (GSym.map j hjs.map_mem c)) ∈
      LinearMap.range (tensorMap 𝓑 𝓜.toGrModule 𝓜'.toGrModule i)) :
    ∃ Φ : LInfHom (s.tensor 𝓑 hs).toPreLInfAlgebroid (t.tensor 𝓑 ht).toPreLInfAlgebroid,
      ∀ z, Φ'.F (GSym.map (tensorMap 𝓑 𝓦.toGrModule 𝓦'.toGrModule j)
        (tensorMap_mem hjs.map_mem) z) = tensorMap 𝓑 𝓜.toGrModule 𝓜'.toGrModule i (Φ.F z) := by
  -- the family as a morphism to the elements with constant image
  have mem (c : GSym 𝓦'.gr) : lmap 𝓑 (𝓜 := 𝓛'.toGrModule) q' (Φ'.F (incS 𝓑 𝓦'.toGrModule c)) =
      tmk 𝓑 𝓛'.toGrModule 1 (p' (letter 𝓦'.gr c)) := by
    rw [LInfHom.lmap_eq_of_injective_anchor hℓ' hinj hp' hq' Φ']
    exact congrArg (lmap 𝓑 (𝓦 := 𝓦'.toGrModule) (𝓜 := 𝓛'.toGrModule) p') (ParamExt.incS_letter c)
  obtain ⟨Ψ', hΨ'⟩ := Φ'.exists_cotensor_of_mem ht' hℓ' hq' fun c ↦ mem_cotensorSub.2 ⟨_, mem c⟩
  obtain ⟨Ψ, hΨ⟩ := exists_hom_restrict (i := cotensorTensorMap 𝓑 hgq) hφ
    (fun x y h ↦ Subtype.ext (tensorMap_injective inj_i (congrArg Subtype.val h))) hjs
    (isStrictHomOver_cotensorTensorMap (𝓑 := 𝓑) (ht := ht) (ht' := ht') hℓ hℓ' hi hg hq hq' hgq) Ψ'
    fun c ↦ by
      obtain ⟨y, hy⟩ := range c
      have hy' : lmap 𝓑 (𝓜 := 𝓛.toGrModule) q y = tmk 𝓑 𝓛.toGrModule 1 (p (letter 𝓦.gr c)) := by
        refine tensorMap_injective (𝓜 := 𝓛.toGrModule) (𝓜' := 𝓛'.toGrModule) inj_g ?_
        rw [← lmap_tensorMap hgq, hy, mem, letter_map, hgp, tensorMap_tmk]
      exact ⟨⟨y, mem_cotensorSub.2 ⟨_, hy'⟩⟩, Subtype.ext (hy.trans (hΨ' _).symm)⟩
  obtain ⟨Φ, hΦ⟩ := LInfHom.exists_of_cotensor (𝓑 := 𝓑) (hr := hs) ht hℓ hq Ψ
  refine ⟨Φ, (family_extends_iff hjs.map_mem).2 fun c ↦ ?_⟩
  rw [← hΨ', hΨ, hΦ]
  rfl

end Cotensor

end Over

end Families

end Resolution
