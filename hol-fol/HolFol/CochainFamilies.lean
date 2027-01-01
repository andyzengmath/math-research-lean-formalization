module

public import HolFol.CochainCylinder
public import HolFol.Dictionary

/-!
# Families of homomorphisms of Chevalley–Eilenberg algebras

Let `𝓑` be a commutative dg algebra of parameters, for example the polynomial forms on a simplex,
and let `s` and `t` be `L∞`-algebroids over a commutative dg algebra `𝓐`. The cochains on the scalar
extension `𝓑 ⊗ s` are the families of cochains on `s` with the parameters `𝓑`
(`HolFol.cochainsTensorEquiv`). So a homomorphism of dg algebras from the cochains on `t` to the
cochains on `𝓑 ⊗ s` is a family of homomorphisms from the cochains on `t` to the cochains on `s`.
Here we describe the families which come from the `L∞`-morphisms with the parameters `𝓑`, that is,
from the `L∞`-morphisms over `𝓑 ⊗ 𝓐` from `𝓑 ⊗ s` to `𝓑 ⊗ t`. The criterion for pointed families in
terms of linear functionals and the statements on `L∞`-morphisms need that the base ring `k`
contains the rational numbers.

**The augmentation.** The value on the empty word is a homomorphism of dg algebras `HolFol.ceAug s`
from the Chevalley–Eilenberg algebra of `s` to `𝓐`. It commutes with the differentials, because the
brackets of the empty word are zero, and the value of the anchor `Q a` on the empty word is `d a`.

**Pointed families.** A family `H` of homomorphisms is pointed (`HolFol.IsPointedFamily`) if
`(1 ⊗ ε) H = ι ε`. Here `ε` is the augmentation, and `ι : 𝓐 → 𝓑 ⊗ 𝓐` is the inclusion of the
constant families. In the paper on global `L∞`-algebroid resolutions the parameters are the right
factor, and the condition is `(ε ⊗ id) H = ι ε`. Let `𝓐 = A` be an algebra in degree zero, and let
`H` be the identity on functions, so that it sends a function to its constant family. If `t` is
zero in all degrees `i ≥ 0`, then the condition means the following.

* `HolFol.isPointedFamily_iff_of_pos`: the images of the cochains of positive degree vanish on the
  empty word.
* `HolFol.isPointedFamily_iff_linearFunctionals`: the images of the linear functionals vanish on the
  empty word. Here `k` has to contain the rational numbers, and the module of `t` has to be
  projective and finitely generated in each degree.

Without parameters the condition is always true (`HolFol.CdgaHom.IsOver.ceAug_comp`): a cochain of
positive degree has values of positive degree on the empty word, and `A` has no such elements. The
algebra `𝓑 ⊗ A` can have elements of positive degree, so the condition has to be required.

**The family of pull-backs.** Let `K` be an `L∞`-morphism with the parameters `𝓑`. The pull-back
along `K` of the constant families of cochains on `t` is a homomorphism of dg algebras
`HolFol.ceFamily K` from the cochains on `t` to the cochains on `𝓑 ⊗ s`. It is defined in
`HolFol.CochainCylinder`.

* `HolFol.ceFamily_isOver` and `HolFol.isPointedFamily_ceFamily`: it is the identity on functions,
  and it is pointed.
* `HolFol.ceEval_comp_ceFamily`: its value at a point of `𝓑` is the pull-back along the value of `K`
  at this point.
* `HolFol.ceFamily_comp`: the family of pull-backs along a composition `L ∘ K` is
  `cePull K ∘ ceFamily L`. This is the composition of the two families, where the parameters are
  multiplied.

**Change of parameters.** A homomorphism `φ` from `𝓑` to `𝓑'` can be applied to the coefficients of
the families of cochains. This gives a homomorphism of dg algebras `HolFol.ceParamMap s hs φ` from
the cochains on `𝓑 ⊗ s` to the cochains on `𝓑' ⊗ s`. It is functorial in `φ`, it is the identity on
functions, and it commutes with the augmentations. The family of pull-backs is natural in the
parameters (`HolFol.ceFamily_map`).
-/

@[expose] public section

namespace HolFol

open DirectSum GSym TensorProduct CEAlg

/-! ### The augmentation -/

section Augmentation

variable {k A W : Type*} [CommRing k] [Ring A] [Algebra k A] {𝓐 : Cdga k A} [AddCommGroup W]
  [Module k W] [Module A W] {𝓦 : GrModule 𝓐 W} {n : ℤ}

/-- The value of the constant cochain `a` on the empty word is `a`. -/
theorem constCochain_apply_one (a : A) : constCochain 𝓦.gr a 1 = a := by
  rw [constCochain_apply, counit_one, one_smul]

/-- The value of a product of cochains on the empty word is the product of the values. -/
theorem cup_apply_one (m : ℤ) (φ ψ : GSym 𝓦.gr →ₗ[k] A) : cup m φ ψ 1 = φ 1 * ψ 1 := by
  change LinearMap.mul' k A (TensorProduct.map (φ ∘ₗ sg (GSym.gr 𝓦.gr) m) ψ (comul 1)) = _
  rw [comul_one, TensorProduct.map_tmul, LinearMap.mul'_apply, LinearMap.comp_apply, sg_one]

/-- The value of the differential of a cochain on the empty word is the differential of the
value. -/
theorem PreLInfAlgebroid.ceD_apply_one (s : PreLInfAlgebroid 𝓦) (n : ℤ)
    (φ : GSym 𝓦.gr →ₗ[k] A) : s.ceD n φ 1 = 𝓐.d (φ 1) := by
  rw [s.ceD_apply, ins_one, s.Q_one, coder_one, s.q_one, map_zero, map_zero, smul_zero, sub_zero]

/-- The value of a cochain of degree `n` on the empty word has degree `n`. -/
theorem cochain_apply_one_mem_gr (φ : cochains 𝓦 n) :
    (φ : GSym 𝓦.gr →ₗ[k] A) 1 ∈ 𝓐.gr n := by
  have h := φ.2.1 0 1 (one_mem_wt _)
  rwa [zero_add] at h

variable (𝓦) in
/-- The value of cochains on the word `c`, as a linear map on the Chevalley–Eilenberg algebra. -/
noncomputable def CEAlg.atWord (c : GSym 𝓦.gr) : CEAlg 𝓦 →ₗ[k] A :=
  CEAlg.lift fun n ↦ LinearMap.applyₗ c ∘ₗ (cochains 𝓦 n).subtype

/-- The value of a cochain `φ` on the word `c` is `φ c`. -/
theorem CEAlg.atWord_ofCochain (c : GSym 𝓦.gr) (φ : cochains 𝓦 n) :
    atWord 𝓦 c (ofCochain n φ) = (φ : GSym 𝓦.gr →ₗ[k] A) c := lift_ofCochain _ φ

/-- **The augmentation of the Chevalley–Eilenberg algebra.** The value of cochains on the empty
word, as a homomorphism of dg algebras from the Chevalley–Eilenberg algebra of an `L∞`-algebroid
over `𝓐` to `𝓐`. -/
noncomputable def ceAug (s : LInfAlgebroid 𝓦) : CdgaHom (ceCdga s) 𝓐 where
  toAlgHom := .ofLinearMap (atWord 𝓦 1)
    ((atWord_ofCochain 1 _).trans (constCochain_apply_one (𝓦 := 𝓦) (1 : A))) <|
    (LinearMap.map_mul_iff _).2 <| CEAlg.hom_ext fun n φ ↦ CEAlg.hom_ext fun m ψ ↦ by
      change atWord 𝓦 1 (ofCochain n φ * ofCochain m ψ) =
        atWord 𝓦 1 (ofCochain n φ) * atWord 𝓦 1 (ofCochain m ψ)
      rw [ofCochain_mul_ofCochain, atWord_ofCochain, atWord_ofCochain, atWord_ofCochain]
      exact cup_apply_one m _ _
  map_mem := by
    rintro i _ ⟨φ, rfl⟩
    exact (congrArg (· ∈ 𝓐.gr i) (atWord_ofCochain 1 φ)).mpr (cochain_apply_one_mem_gr φ)
  map_d x := by
    refine LinearMap.congr_fun (f := atWord 𝓦 1 ∘ₗ (ceCdga s).d) (g := 𝓐.d ∘ₗ atWord 𝓦 1)
      (CEAlg.hom_ext fun n φ ↦ ?_) x
    rw [LinearMap.comp_apply, LinearMap.comp_apply, ceCdga_d_ofCochain, atWord_ofCochain,
      atWord_ofCochain]
    exact s.ceD_apply_one n φ

/-- The augmentation sends a cochain `φ` to its value on the empty word. -/
theorem ceAug_ofCochain (s : LInfAlgebroid 𝓦) (φ : cochains 𝓦 n) :
    (ceAug s).toAlgHom (ofCochain n φ) = (φ : GSym 𝓦.gr →ₗ[k] A) 1 := atWord_ofCochain 1 φ

/-- The augmentation is the identity on functions. -/
theorem ceAug_toCE {A₀ : Type*} [CommRing A₀] [Algebra k A₀] (s : LInfAlgebroid 𝓦)
    (f : 𝓐.Functions A₀) (a : A₀) : (ceAug s).toAlgHom ((f.toCE s).toAlgHom a) = f.toAlgHom a :=
  (ceAug_ofCochain s _).trans (constCochain_apply_one (𝓦 := 𝓦) (f.toAlgHom a))

end Augmentation

section AugmentationComm

variable {k A W M : Type*} [CommRing k] [CommRing A] [Algebra k A] [AddCommGroup W] [Module k W]
  [Module A W] {𝓦 : GrModule (Cdga.ofComm k A) W} [AddCommGroup M] [Module k M] [Module A M]
  {𝓜 : GrModule (Cdga.ofComm k A) M} {n : ℤ}

/-- A cochain of nonzero degree over an algebra in degree zero vanishes on the empty word. -/
theorem cochain_apply_one_eq_zero (hn : n ≠ 0) (ψ : cochains 𝓜 n) :
    (ψ : GSym 𝓜.gr →ₗ[k] A) 1 = 0 :=
  (Cdga.mem_ofComm_gr.1 (cochain_apply_one_mem_gr (𝓐 := Cdga.ofComm k A) ψ)).resolve_left hn

/-- The cochain which is given by a linear functional vanishes on the empty word. -/
theorem linearCochain_apply_one [IsScalarTower k A M] (n : ℤ) (ξ : linearFunctionals 𝓜 n) :
    (linearCochain 𝓜 n ξ : GSym 𝓜.gr →ₗ[k] A) 1 = 0 := by
  rw [linearCochain_apply, letter_one, map_zero]

/-- If `𝓜` is zero in all degrees `i ≥ 0`, then a cochain `ψ` of degree zero on `𝓜` is the function
`ψ 1`. -/
theorem ceFunctions_apply_one (t : LInfAlgebroid 𝓜) (neg : ∀ i, 0 ≤ i → 𝓜.gr i = ⊥)
    (ψ : cochains 𝓜 0) :
    (ceFunctions t).toAlgHom ((ψ : GSym 𝓜.gr →ₗ[k] A) 1) = ofCochain 0 ψ :=
  congrArg (ofCochain 0) (Subtype.ext
    (eq_constCochain_of_nonpos (Cdga.isFormAlgebra_ofComm k A).isNonneg neg le_rfl ψ.2).symm)

/-- **Without parameters, pointedness is automatic.** Let `𝓜` be zero in all degrees `i ≥ 0`. Then
each homomorphism over an algebra `A` in degree zero which is the identity on functions commutes
with the augmentations. -/
theorem CdgaHom.IsOver.ceAug_comp {s : LInfAlgebroid 𝓦} {t : LInfAlgebroid 𝓜}
    (neg : ∀ i, 0 ≤ i → 𝓜.gr i = ⊥) {H : CdgaHom (ceCdga t) (ceCdga s)}
    (hH : H.IsOver (ceFunctions t) (ceFunctions s)) : (ceAug s).comp H = ceAug t := by
  refine ceCdga_hom_ext fun n ψ ↦ ?_
  change (ceAug s).toAlgHom (H.toAlgHom (ofCochain n ψ)) = (ceAug t).toAlgHom (ofCochain n ψ)
  rcases eq_or_ne n 0 with rfl | hn
  · rw [← ceFunctions_apply_one t neg ψ, hH]
    exact (ceAug_toCE s _ _).trans (ceAug_toCE t _ _).symm
  · rw [← H.ofCochain_onCochains, ceAug_ofCochain, ceAug_ofCochain, cochain_apply_one_eq_zero hn,
      cochain_apply_one_eq_zero hn]

end AugmentationComm

/-! ### Change of parameters -/

section ChangeParameters

variable {k A B B' B'' : Type*} [CommRing k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  [Ring B'] [Algebra k B'] [Ring B''] [Algebra k B''] {𝓐 : Cdga k A} {𝓑 : Cdga k B}
  {𝓑' : Cdga k B'} {𝓑'' : Cdga k B''} {W : Type*} [AddCommGroup W] [Module k W] [Module A W]
  [IsScalarTower k A W]

section

variable {𝓦 : GrModule 𝓐 W} {n : ℤ}

/-- Let `f` be a family of cochains on `𝓦` with the parameters `𝓑`, and let `φ` be a homomorphism
from `𝓑` to `𝓑'`. Then the map `c ↦ (φ ⊗ 1) (f c)` on the words `c` of `𝓦` is a cochain with
coefficients in `𝓑'`. -/
theorem tensor_comp_mem_paramCochains (φ : CdgaHom 𝓑 𝓑')
    {f : GSym (𝓦.tensor 𝓑).gr →ₗ[k] TAlg 𝓑 𝓐} (hf : f ∈ cochains (𝓦.tensor 𝓑) n) :
    algHomLin (φ.tensor 𝓐).toAlgHom ∘ₗ f ∘ₗ (incS 𝓑 𝓦).toLinearMap ∈ paramCochains 𝓑' 𝓦 n := by
  have h := comp_incS_mem_paramCochains hf
  have h' (a : A) (z : TAlg 𝓑 𝓐) : algHomLin (φ.tensor 𝓐).toAlgHom (tm 𝓑 𝓐 1 a * z) =
      tm 𝓑' 𝓐 1 a * algHomLin (φ.tensor 𝓐).toAlgHom z :=
    (map_mul (φ.tensor 𝓐).toAlgHom _ _).trans (congrArg (· * _)
      ((CdgaHom.tensor_tm φ 1 a).trans (by rw [map_one φ.toAlgHom])))
  refine ⟨fun i c hc ↦ (φ.tensor 𝓐).map_mem (h.1 i c hc), fun i a ha x c ↦ ?_⟩
  refine (congrArg (algHomLin (φ.tensor 𝓐).toAlgHom) (h.2 i a ha x c)).trans ?_
  rw [map_units_smul, h']
  rfl

variable (𝓦 n) in
/-- **Change of parameters for families of cochains.** A homomorphism `φ` from `𝓑` to `𝓑'` is
applied to the coefficients of a family of cochains of degree `n` on `𝓦` with the parameters `𝓑`.
The image of `f` has the value `(φ ⊗ 1) (f c)` on the words `c` of `𝓦`. -/
noncomputable def mapFamily (φ : CdgaHom 𝓑 𝓑') :
    cochains (𝓦.tensor 𝓑) n →ₗ[k] cochains (𝓦.tensor 𝓑') n :=
  (cochainExt 𝓑' 𝓦 n ∘ₗ LinearMap.compRight k (algHomLin (φ.tensor 𝓐).toAlgHom) ∘ₗ
    LinearMap.lcomp k (TAlg 𝓑 𝓐) (incS 𝓑 𝓦).toLinearMap).restrict fun _ hf ↦
      cochainExt_mem_cochains (tensor_comp_mem_paramCochains φ hf)

theorem mapFamily_incS (φ : CdgaHom 𝓑 𝓑') (f : cochains (𝓦.tensor 𝓑) n) (c : GSym 𝓦.gr) :
    (mapFamily 𝓦 n φ f : GSym (𝓦.tensor 𝓑').gr →ₗ[k] TAlg 𝓑' 𝓐) (incS 𝓑' 𝓦 c) =
      (φ.tensor 𝓐).toAlgHom
        ((f : GSym (𝓦.tensor 𝓑).gr →ₗ[k] TAlg 𝓑 𝓐) (incS 𝓑 𝓦 c)) := cochainExt_incS _ c

/-- The defining formula for the change of parameters extends to all words of `𝓑 ⊗ 𝓦`. The reason is
that both sides are linear over `𝓑`, which acts through `φ`. -/
theorem mapFamily_bmapS (φ : CdgaHom 𝓑 𝓑') (f : cochains (𝓦.tensor 𝓑) n)
    (z : GSym (𝓦.tensor 𝓑).gr) :
    (φ.tensor 𝓐).toAlgHom ((f : GSym (𝓦.tensor 𝓑).gr →ₗ[k] TAlg 𝓑 𝓐) z) =
      (mapFamily 𝓦 n φ f : GSym (𝓦.tensor 𝓑').gr →ₗ[k] TAlg 𝓑' 𝓐) (bmapS 𝓦 φ z) := by
  let g : GSym (𝓦.tensor 𝓑').gr →ₗ[k] TAlg 𝓑' 𝓐 := mapFamily 𝓦 n φ f
  have hg : g ∈ cochains (𝓦.tensor 𝓑') n := Subtype.property _
  have hgi (c) : g (incS 𝓑' 𝓦 c) = _ := mapFamily_incS φ f c
  obtain ⟨f, hf⟩ := f
  refine LinearMap.congr_fun (f := algHomLin (φ.tensor 𝓐).toAlgHom ∘ₗ f)
    (g := g ∘ₗ (bmapS 𝓦 φ).toLinearMap)
    (ParamExt.ParLin.ext (ρ := ParamExt.parAct 𝓐 (TAlg 𝓑' 𝓐) φ) (m := n) (fun i b hb x c ↦ ?_)
      (fun i b hb x c ↦ ?_) fun c ↦ ?_) z
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, ← ParamExt.tm_one_smul_one_tmk b x,
      hf.2 (ParamExt.tm_one_mem hb), map_units_smul, ParamExt.parAct_apply]
    refine congrArg _ ((map_mul (φ.tensor 𝓐).toAlgHom _ _).trans ?_)
    rw [CdgaHom.tensor_tm]
    rfl
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      AlgHom.toLinearMap_apply, map_mul (bmapS 𝓦 φ), map_mul (bmapS 𝓦 φ), bmapS, map_ι, map_ι,
      ParamExt.bmap_tmk_eq φ b x, hg.2 (ParamExt.tm_one_mem (φ.map_mem hb)),
      ParamExt.parAct_apply]
  · exact (hgi c).symm.trans (congrArg g (bmapS_incS φ c).symm)

/-- A cochain `g` is the image of the family `f` under the change of parameters `φ` if it has the
value `(φ ⊗ 1) (f c)` on every word `c` of `𝓦`. -/
theorem mapFamily_eq {φ : CdgaHom 𝓑 𝓑'} {f : cochains (𝓦.tensor 𝓑) n}
    {g : GSym (𝓦.tensor 𝓑').gr →ₗ[k] TAlg 𝓑' 𝓐} (hg : g ∈ cochains (𝓦.tensor 𝓑') n)
    (h : ∀ c, (φ.tensor 𝓐).toAlgHom ((f : GSym (𝓦.tensor 𝓑).gr →ₗ[k] TAlg 𝓑 𝓐) (incS 𝓑 𝓦 c)) =
      g (incS 𝓑' 𝓦 c)) :
    (mapFamily 𝓦 n φ f : GSym (𝓦.tensor 𝓑').gr →ₗ[k] TAlg 𝓑' 𝓐) = g :=
  isLin_tensor_ext (Subtype.property (mapFamily 𝓦 n φ f)).2 hg.2 fun c ↦
    (mapFamily_incS φ f c).trans (h c)

theorem mapFamily_id (f : cochains (𝓦.tensor 𝓑) n) : mapFamily 𝓦 n (.id 𝓑) f = f :=
  Subtype.ext (mapFamily_eq f.2 fun _ ↦ ParamExt.tensor_id_apply _)

theorem mapFamily_comp (ψ : CdgaHom 𝓑' 𝓑'') (φ : CdgaHom 𝓑 𝓑') (f : cochains (𝓦.tensor 𝓑) n) :
    mapFamily 𝓦 n (ψ.comp φ) f = mapFamily 𝓦 n ψ (mapFamily 𝓦 n φ f) :=
  Subtype.ext (mapFamily_eq (Subtype.property _) fun c ↦ by
    rw [mapFamily_incS, mapFamily_incS]
    exact LinearMap.congr_fun (f := ((ψ.comp φ).tensor 𝓐).toAlgHom.toLinearMap)
      (g := (ψ.tensor 𝓐).toAlgHom.toLinearMap ∘ₗ (φ.tensor 𝓐).toAlgHom.toLinearMap)
      (tm_ext fun i j b _ a _ ↦ by
        simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, CdgaHom.tensor_tm]
        rfl) _)

/-- The constant family of a constant cochain `a` is the constant cochain `1 ⊗ a`. -/
theorem constFamily_constCochain {a : A} (ha : a ∈ 𝓐.gr n) :
    (constFamily 𝓑 𝓦 n ⟨constCochain 𝓦.gr a, constCochain_mem_cochains ha⟩ :
      GSym (𝓦.tensor 𝓑).gr →ₗ[k] TAlg 𝓑 𝓐) = constCochain (𝓦.tensor 𝓑).gr (tm 𝓑 𝓐 1 a) :=
  eq_constFamily 𝓑 (constCochain_mem_cochains (ParamExt.one_tm_mem ha)) fun c ↦ by
    rw [constCochain_apply, constCochain_apply, map_smul, incS, counit_map]

/-- The change of parameters sends constant families to constant families. -/
theorem mapFamily_constFamily (φ : CdgaHom 𝓑 𝓑') (ψ : cochains 𝓦 n) :
    mapFamily 𝓦 n φ (constFamily 𝓑 𝓦 n ψ) = constFamily 𝓑' 𝓦 n ψ :=
  Subtype.ext (mapFamily_eq (Subtype.property _) fun c ↦ by
    rw [constFamily_incS, constFamily_incS, CdgaHom.tensor_tm, map_one φ.toAlgHom])

end

section Homs

variable {𝓦 : DGModule 𝓐 W} (s : LInfAlgebroid 𝓦.toGrModule) (hs : ∀ x, s.q (ι 𝓦.gr x) = 𝓦.d x)

/-- **Change of parameters**, as a homomorphism of dg algebras between the algebras of families of
cochains. A homomorphism `φ` from `𝓑` to `𝓑'` is applied to the coefficients: the image of a family
`f` has the value `(φ ⊗ 1) (f c)` on the words `c` of `𝓦`. -/
noncomputable def ceParamMap (φ : CdgaHom 𝓑 𝓑') :
    CdgaHom (ceCdga (s.tensor 𝓑 hs)) (ceCdga (s.tensor 𝓑' hs)) :=
  ceHom (s.tensor 𝓑 hs) (s.tensor 𝓑' hs) (fun n ↦ mapFamily 𝓦.toGrModule n φ)
    (mapFamily_eq (constCochain_mem_cochains SetLike.GradedOne.one_mem) fun c ↦ by
      rw [constCochain_apply, constCochain_apply, incS, incS, counit_map, counit_map, map_smul,
        map_one])
    (fun {n m} f g ↦ mapFamily_eq
      (cup_mem_cochains (Subtype.property (mapFamily _ n φ f))
        (Subtype.property (mapFamily _ m φ g))) fun c ↦ by
      have h := cup_map (κ := algHomLin (φ.tensor 𝓐).toAlgHom) (bmap_mem φ)
        (map_mul (φ.tensor 𝓐).toAlgHom) (mapFamily_bmapS φ f) (mapFamily_bmapS φ g) m
        (incS 𝓑 𝓦.toGrModule c)
      exact h.trans (congrArg _ (bmapS_incS φ c)))
    fun {n} f ↦ mapFamily_eq
      ((s.tensor 𝓑' hs).ceD_mem_cochains (Subtype.property (mapFamily _ n φ f))) fun c ↦ by
      have h := ceD_map (κ := algHomLin (φ.tensor 𝓐).toAlgHom) (bmap_mem φ)
        (s.tensor 𝓑 hs).toPreLInfAlgebroid (s.tensor 𝓑' hs).toPreLInfAlgebroid
        (fun c ↦ ((s.tensor_bmap φ hs).1 c).symm) (fun a c ↦ ((s.tensor_bmap φ hs).2 a c).symm)
        (mapFamily_bmapS φ f) n (incS 𝓑 𝓦.toGrModule c)
      exact h.trans (congrArg _ (bmapS_incS φ c))

theorem ceParamMap_ofCochain (φ : CdgaHom 𝓑 𝓑') {n : ℤ}
    (f : cochains (𝓦.toGrModule.tensor 𝓑) n) :
    (ceParamMap s hs φ).toAlgHom (ofCochain n f) =
      ofCochain n (mapFamily 𝓦.toGrModule n φ f) := ceHom_ofCochain _ _ _ f

theorem ceParamMap_id : ceParamMap s hs (.id 𝓑) = .id (ceCdga (s.tensor 𝓑 hs)) :=
  ceCdga_hom_ext fun n f ↦ (ceParamMap_ofCochain s hs _ f).trans
    (congrArg (ofCochain n) (mapFamily_id f))

theorem ceParamMap_comp (ψ : CdgaHom 𝓑' 𝓑'') (φ : CdgaHom 𝓑 𝓑') :
    ceParamMap s hs (ψ.comp φ) = (ceParamMap s hs ψ).comp (ceParamMap s hs φ) :=
  ceCdga_hom_ext fun n f ↦ by
    change _ = (ceParamMap s hs ψ).toAlgHom ((ceParamMap s hs φ).toAlgHom (ofCochain n f))
    rw [ceParamMap_ofCochain, ceParamMap_ofCochain, ceParamMap_ofCochain]
    exact congrArg (ofCochain n) (mapFamily_comp ψ φ f)

/-- The change of parameters sends constant families to constant families. -/
theorem ceParamMap_comp_ceConst (φ : CdgaHom 𝓑 𝓑') :
    (ceParamMap s hs φ).comp (ceConst 𝓑 s hs) = ceConst 𝓑' s hs :=
  ceCdga_hom_ext fun n ψ ↦ by
    change (ceParamMap s hs φ).toAlgHom ((ceConst 𝓑 s hs).toAlgHom (ofCochain n ψ)) = _
    rw [ceConst_ofCochain, ceParamMap_ofCochain, ceConst_ofCochain, mapFamily_constFamily]

/-- The change of parameters is the identity on functions. -/
theorem ceParamMap_isOver {A₀ : Type*} [CommRing A₀] [Algebra k A₀] (φ : CdgaHom 𝓑 𝓑')
    (f₀ : 𝓐.Functions A₀) : (ceParamMap s hs φ).IsOver ((f₀.tensor 𝓑).toCE (s.tensor 𝓑 hs))
      ((f₀.tensor 𝓑').toCE (s.tensor 𝓑' hs)) := fun a ↦ by
  rw [← ceConst_isOver s hs f₀ a, ← ceConst_isOver s hs f₀ a, ← ceParamMap_comp_ceConst s hs φ]
  rfl

/-- The augmentations commute with the change of parameters. -/
theorem ceAug_comp_ceParamMap (φ : CdgaHom 𝓑 𝓑') :
    (ceAug (s.tensor 𝓑' hs)).comp (ceParamMap s hs φ) =
      (φ.tensor 𝓐).comp (ceAug (s.tensor 𝓑 hs)) :=
  ceCdga_hom_ext fun n f ↦ by
    change (ceAug (s.tensor 𝓑' hs)).toAlgHom ((ceParamMap s hs φ).toAlgHom (ofCochain n f)) =
      (φ.tensor 𝓐).toAlgHom ((ceAug (s.tensor 𝓑 hs)).toAlgHom (ofCochain n f))
    rw [ceParamMap_ofCochain, ceAug_ofCochain, ceAug_ofCochain]
    have h := mapFamily_incS φ f 1
    rwa [map_one (incS 𝓑' 𝓦.toGrModule), map_one (incS 𝓑 𝓦.toGrModule)] at h

end Homs

end ChangeParameters

/-! ### Pointed families of homomorphisms -/

section Pointed

variable {k A B M V : Type*} [CommRing k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  {𝓐 : Cdga k A} {𝓑 : Cdga k B} [AddCommGroup M] [Module k M] [Module A M] [AddCommGroup V]
  [Module k V] [Module (TAlg 𝓑 𝓐) V] {𝓜 : GrModule 𝓐 M} {𝓥 : GrModule (𝓑.tensor 𝓐) V}
  {t : LInfAlgebroid 𝓜} {r : LInfAlgebroid 𝓥}

/-- **Pointed families of homomorphisms.** Let `t` be an `L∞`-algebroid over `𝓐`, and let `r` be an
`L∞`-algebroid over `𝓑 ⊗ 𝓐`. The main example is the scalar extension `r = 𝓑 ⊗ s` of an
`L∞`-algebroid `s` over `𝓐`. In this case the cochains on `r` are the families of cochains on `s`
with the parameters `𝓑`.

A homomorphism `H` from the cochains on `t` to the cochains on `r` is pointed if `(1 ⊗ ε) H = ι ε`.
Here `ε` is the augmentation, which is the value on the empty word: on the right-hand side for the
cochains on `t`, and on the left-hand side for the families of cochains, with values in `𝓑 ⊗ 𝓐`.
The map `ι` is the inclusion `a ↦ 1 ⊗ a` of the constant families. So the value of `H ψ` on the
empty word is the constant family of the value of `ψ` on the empty word. -/
def IsPointedFamily (H : CdgaHom (ceCdga t) (ceCdga r)) : Prop :=
  (ceAug r).comp H = (inclA 𝓑 𝓐).comp (ceAug t)

theorem isPointedFamily_iff {H : CdgaHom (ceCdga t) (ceCdga r)} :
    IsPointedFamily H ↔ ∀ x, (ceAug r).toAlgHom (H.toAlgHom x) =
      tm 𝓑 𝓐 1 ((ceAug t).toAlgHom x) :=
  ⟨fun h x ↦ congrArg (fun f : CdgaHom (ceCdga t) (𝓑.tensor 𝓐) ↦ f.toAlgHom x) h,
    fun h ↦ CdgaHom.ext h⟩

/-- A homomorphism is pointed if and only if the image of each cochain `ψ` has the value `1 ⊗ ψ 1`
on the empty word. -/
theorem isPointedFamily_iff_onCochains {H : CdgaHom (ceCdga t) (ceCdga r)} :
    IsPointedFamily H ↔ ∀ n (ψ : cochains 𝓜 n),
      (H.onCochains n ψ : GSym 𝓥.gr →ₗ[k] TAlg 𝓑 𝓐) 1 =
        tm 𝓑 𝓐 1 ((ψ : GSym 𝓜.gr →ₗ[k] A) 1) := by
  rw [isPointedFamily_iff]
  have e n (ψ : cochains 𝓜 n) : (ceAug r).toAlgHom (H.toAlgHom (ofCochain n ψ)) =
      (H.onCochains n ψ : GSym 𝓥.gr →ₗ[k] TAlg 𝓑 𝓐) 1 := by
    rw [← H.ofCochain_onCochains, ceAug_ofCochain]
  refine ⟨fun h n ψ ↦ (e n ψ).symm.trans ((h _).trans (congrArg _ (ceAug_ofCochain t ψ))),
    fun h ↦ LinearMap.congr_fun
      (f := ((ceAug r).toAlgHom.toLinearMap ∘ₗ H.toAlgHom.toLinearMap :
        CEAlg 𝓜 →ₗ[k] TAlg 𝓑 𝓐))
      (g := tm 𝓑 𝓐 1 ∘ₗ (ceAug t).toAlgHom.toLinearMap) (CEAlg.hom_ext fun n ψ ↦ ?_)⟩
  exact (e n ψ).trans ((h n ψ).trans (congrArg _ (ceAug_ofCochain t ψ).symm))

/-- The change of parameters preserves pointed families of homomorphisms. -/
theorem IsPointedFamily.map {B' W : Type*} [Ring B'] [Algebra k B'] {𝓑' : Cdga k B'}
    [AddCommGroup W] [Module k W] [Module A W] [IsScalarTower k A W] {𝓦 : DGModule 𝓐 W}
    {s : LInfAlgebroid 𝓦.toGrModule} {hs : ∀ x, s.q (ι 𝓦.gr x) = 𝓦.d x}
    {H : CdgaHom (ceCdga t) (ceCdga (s.tensor 𝓑 hs))} (hH : IsPointedFamily H)
    (φ : CdgaHom 𝓑 𝓑') : IsPointedFamily ((ceParamMap s hs φ).comp H) := by
  refine isPointedFamily_iff.2 fun x ↦ ?_
  have h := congrArg (fun f : CdgaHom (ceCdga (s.tensor 𝓑 hs)) (𝓑'.tensor 𝓐) ↦
    f.toAlgHom (H.toAlgHom x)) (ceAug_comp_ceParamMap s hs φ)
  refine h.trans ((congrArg (φ.tensor 𝓐).toAlgHom (isPointedFamily_iff.1 hH x)).trans ?_)
  rw [CdgaHom.tensor_tm, map_one φ.toAlgHom]

end Pointed

section PointedFunctionals

variable {k A B M V : Type*} [CommRing k] [CommRing A] [Algebra k A] [Ring B] [Algebra k B]
  {𝓑 : Cdga k B} [AddCommGroup M] [Module k M] [Module A M] [AddCommGroup V] [Module k V]
  [Module (TAlg 𝓑 (Cdga.ofComm k A)) V] {𝓜 : GrModule (Cdga.ofComm k A) M}
  {𝓥 : GrModule (𝓑.tensor (Cdga.ofComm k A)) V} {t : LInfAlgebroid 𝓜} {r : LInfAlgebroid 𝓥}

/-- **The constant families of functions.** The homomorphism from `A` to the Chevalley–Eilenberg
algebra of an `L∞`-algebroid `r` over `𝓑 ⊗ A` which sends a function `a` to the constant cochain
`1 ⊗ a`. A homomorphism from the cochains on an `L∞`-algebroid over `A` to the cochains on `r` is
the identity on functions if it sends each function `a` to this constant family of `a`. -/
noncomputable def ceFamilyFunctions (r : LInfAlgebroid 𝓥) : (ceCdga r).Functions A :=
  ((Cdga.Functions.ofComm k A).tensor 𝓑).toCE r

theorem ceFamilyFunctions_apply (a : A) : (ceFamilyFunctions r).toAlgHom a =
    ofCochain 0 ⟨constCochain 𝓥.gr (tm 𝓑 (Cdga.ofComm k A) 1 a),
      constCochain_mem_cochains (ParamExt.one_tm_mem (Cdga.mem_ofComm_gr_zero a))⟩ := rfl

/-- A homomorphism which is the identity on functions satisfies the condition for pointed families
on functions. -/
theorem CdgaHom.IsOver.ceAug_apply {H : CdgaHom (ceCdga t) (ceCdga r)}
    (hH : H.IsOver (ceFunctions t) (ceFamilyFunctions r)) (a : A) :
    (ceAug r).toAlgHom (H.toAlgHom ((ceFunctions t).toAlgHom a)) =
      tm 𝓑 (Cdga.ofComm k A) 1 ((ceAug t).toAlgHom ((ceFunctions t).toAlgHom a)) :=
  (congrArg (ceAug r).toAlgHom (hH a)).trans <|
    (ceAug_toCE r ((Cdga.Functions.ofComm k A).tensor 𝓑) a).trans
      (congrArg (tm 𝓑 (Cdga.ofComm k A) 1) (ceAug_toCE t (Cdga.Functions.ofComm k A) a).symm)

/-- **Pointedness in terms of the cochains of positive degree.** Let `𝓜` be zero in all degrees
`i ≥ 0`. Then a homomorphism `H` which is the identity on functions is pointed if and only if the
images of the cochains of positive degree vanish on the empty word. -/
theorem isPointedFamily_iff_of_pos (neg : ∀ i, 0 ≤ i → 𝓜.gr i = ⊥)
    {H : CdgaHom (ceCdga t) (ceCdga r)} (hH : H.IsOver (ceFunctions t) (ceFamilyFunctions r)) :
    IsPointedFamily H ↔ ∀ n, 0 < n → ∀ ψ : cochains 𝓜 n,
      (H.onCochains n ψ : GSym 𝓥.gr →ₗ[k] TAlg 𝓑 (Cdga.ofComm k A)) 1 = 0 := by
  rw [isPointedFamily_iff_onCochains]
  refine ⟨fun h n hn ψ ↦ by rw [h, cochain_apply_one_eq_zero hn.ne', map_zero], fun h n ψ ↦ ?_⟩
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · -- the cochains of negative degree are zero
    have hψ := eq_constCochain_of_nonpos (Cdga.isFormAlgebra_ofComm k A).isNonneg neg hn.le ψ.2
    rw [cochain_apply_one_eq_zero hn.ne] at hψ
    have h₀ : ψ = 0 := Subtype.ext (hψ.trans (LinearMap.ext fun c ↦ smul_zero _))
    rw [h₀, map_zero]
    exact (map_zero (tm 𝓑 (Cdga.ofComm k A) 1)).symm
  · -- the cochains of degree zero are functions
    have h₀ := hH.ceAug_apply ((ψ : GSym 𝓜.gr →ₗ[k] A) 1)
    rwa [ceFunctions_apply_one t neg ψ, ← H.ofCochain_onCochains, ceAug_ofCochain,
      ceAug_ofCochain] at h₀
  · rw [h n hn, cochain_apply_one_eq_zero hn.ne', map_zero]

/-- **It suffices to require pointedness on linear functionals.** Let `k` contain the rational
numbers, and let `𝓜` be a graded projective module which is zero in all degrees `i ≥ 0` and finitely
generated in each degree. Then a homomorphism `H` which is the identity on functions is pointed if
and only if the images of the cochains which are given by linear functionals vanish on the empty
word. The reason is that functions and linear functionals generate the Chevalley–Eilenberg
algebra. -/
theorem isPointedFamily_iff_linearFunctionals [Algebra ℚ k] [IsScalarTower k A M]
    [Module.Projective A M] (neg : ∀ i, 0 ≤ i → 𝓜.gr i = ⊥) (fin : ∀ i, (𝓜.baseGr i).FG)
    {H : CdgaHom (ceCdga t) (ceCdga r)} (hH : H.IsOver (ceFunctions t) (ceFamilyFunctions r)) :
    IsPointedFamily H ↔ ∀ n (ξ : linearFunctionals 𝓜 n),
      (H.onCochains n (linearCochain 𝓜 n ξ) :
        GSym 𝓥.gr →ₗ[k] TAlg 𝓑 (Cdga.ofComm k A)) 1 = 0 := by
  refine ⟨fun h n ξ ↦ by
    rw [isPointedFamily_iff_onCochains.1 h, linearCochain_apply_one, map_zero], fun h ↦ ?_⟩
  have key : ((ceAug r).comp H).toAlgHom =
      ((inclA 𝓑 (Cdga.ofComm k A)).comp (ceAug t)).toAlgHom :=
    CEAlg.algHom_ext neg fin hH.ceAug_apply fun n ξ ↦ by
      change (ceAug r).toAlgHom (H.toAlgHom (ofCochain n (linearCochain 𝓜 n ξ))) =
        tm 𝓑 (Cdga.ofComm k A) 1 ((ceAug t).toAlgHom (ofCochain n (linearCochain 𝓜 n ξ)))
      rw [← H.ofCochain_onCochains, ceAug_ofCochain, ceAug_ofCochain, h, linearCochain_apply_one,
        map_zero]
  exact CdgaHom.ext fun x ↦ DFunLike.congr_fun key x

end PointedFunctionals

/-! ### The family of pull-backs along an `L∞`-morphism with parameters -/

section Family

variable {k A B M V : Type*} [CommRing k] [Algebra ℚ k] [Ring A] [Algebra k A] [Ring B]
  [Algebra k B] {𝓐 : Cdga k A} {𝓑 : Cdga k B} [AddCommGroup M] [Module k M] [Module A M]
  [IsScalarTower k A M] [AddCommGroup V] [Module k V] [Module (TAlg 𝓑 𝓐) V] {𝓜 : DGModule 𝓐 M}
  {𝓥 : GrModule (𝓑.tensor 𝓐) V} {t : LInfAlgebroid 𝓜.toGrModule}
  {ht : ∀ x, t.q (ι 𝓜.gr x) = 𝓜.d x} {r : LInfAlgebroid 𝓥} {n : ℤ}

section

variable (K : LInfHom r.toPreLInfAlgebroid (t.tensor 𝓑 ht).toPreLInfAlgebroid)

theorem onCochains_ceFamily (φ : cochains 𝓜.toGrModule n) :
    ((ceFamily K).onCochains n φ : GSym 𝓥.gr →ₗ[k] TAlg 𝓑 𝓐) =
      (constFamily 𝓑 𝓜.toGrModule n φ :
        GSym (𝓜.toGrModule.tensor 𝓑).gr →ₗ[k] TAlg 𝓑 𝓐) ∘ₗ expo K.F :=
  congrArg Subtype.val (ofCochain_injective n
    (((ceFamily K).ofCochain_onCochains φ).trans (ceFamily_ofCochain K φ)))

/-- **The family of pull-backs is pointed.** The reason is that the map of coalgebras of `K`
preserves the empty word. -/
theorem isPointedFamily_ceFamily : IsPointedFamily (ceFamily K) :=
  isPointedFamily_iff_onCochains.2 fun n φ ↦ by
    rw [onCochains_ceFamily, LinearMap.comp_apply, expo_one K.F_one,
      ← map_one (incS 𝓑 𝓜.toGrModule), constFamily_incS]

end

/-- **The family of pull-backs along a composition.** Let `K` be an `L∞`-morphism from `r` to
`𝓑 ⊗ t`, and let `L` be an `L∞`-morphism from `𝓑 ⊗ t` to `𝓑 ⊗ p`. The pull-back `cePull K` is the
extension of `ceFamily K` from the cochains on `t` to the families of cochains on `t`, and it is the
identity on the parameters. So the family of pull-backs along the composition of `K` and `L` is the
composition of the two families together with the multiplication of the parameters. -/
theorem ceFamily_comp {P : Type*} [AddCommGroup P] [Module k P] [Module A P] [IsScalarTower k A P]
    {𝓟 : DGModule 𝓐 P} {p : LInfAlgebroid 𝓟.toGrModule} {hp : ∀ x, p.q (ι 𝓟.gr x) = 𝓟.d x}
    (L : LInfHom (t.tensor 𝓑 ht).toPreLInfAlgebroid (p.tensor 𝓑 hp).toPreLInfAlgebroid)
    (K : LInfHom r.toPreLInfAlgebroid (t.tensor 𝓑 ht).toPreLInfAlgebroid) :
    ceFamily (L.comp K) = (cePull K).comp (ceFamily L) := by
  rw [ceFamily, cePull_comp]
  rfl

variable {W : Type*} [AddCommGroup W] [Module k W] [Module A W] [IsScalarTower k A W]
  {𝓦 : DGModule 𝓐 W} {s : LInfAlgebroid 𝓦.toGrModule} {hs : ∀ x, s.q (ι 𝓦.gr x) = 𝓦.d x}

/-- **The family of pull-backs is natural in the parameters.** Let `φ` be a homomorphism from `𝓑`
to `𝓑'`. The family of pull-backs along the image of `K` under `φ` is the image under `φ` of the
family of pull-backs along `K`. -/
theorem ceFamily_map {B' : Type*} [Ring B'] [Algebra k B'] {𝓑' : Cdga k B'} (φ : CdgaHom 𝓑 𝓑')
    (K : LInfHom (s.tensor 𝓑 hs).toPreLInfAlgebroid (t.tensor 𝓑 ht).toPreLInfAlgebroid) :
    ceFamily (K.map φ) = (ceParamMap s hs φ).comp (ceFamily K) :=
  ceCdga_hom_ext fun n ψ ↦ by
    refine (ceFamily_ofCochain (K.map φ) ψ).trans (Eq.trans ?_ (congrArg
      (ceParamMap s hs φ).toAlgHom (ceFamily_ofCochain K ψ)).symm)
    rw [ceParamMap_ofCochain]
    refine congrArg (ofCochain n) (Subtype.ext (mapFamily_eq
      (comp_expo_mem_cochains (K.map φ).isHomog_F (K.map φ).F_one (K.map φ).isLin_F
        (Subtype.property _)) fun c ↦ ?_).symm)
    refine (mapFamily_bmapS φ (constFamily 𝓑 𝓜.toGrModule n ψ) _).trans ?_
    rw [mapFamily_constFamily, LinearMap.comp_apply, ← bmapS_incS φ c]
    exact congrArg _ (LInfHom.expo_bmapS K.isHomog_F K.F_one (K.map_spec φ) _).symm

end Family

end HolFol
