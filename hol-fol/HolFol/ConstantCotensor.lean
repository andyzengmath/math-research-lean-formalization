module

public import HolFol.Resolutions
public import HolFol.StrictMorphisms

/-!
# The cotensors of an algebroid with injective anchor are constant

Let `A` be a commutative algebra over a field `k` of characteristic zero, and let `Y` be an
`L∞`-algebroid over `A` without higher anchors. For a graded-commutative dg algebra `𝓑 ≠ 0` of
parameters `Y ⊠ 𝓑` is the `L∞`-algebroid over `A` of the elements of `𝓑 ⊗ Y` whose anchor is
constant along the parameters (`HolFol.LInfAlgebroidCat.cotensor`), that is, the pullback of

`𝓑 ⊗ Y → 𝓑 ⊗ Der A ← Der A`.

If `𝓑` is the algebra of polynomial forms on a finite simplicial set `K`, then `Y ⊠ 𝓑` is the
cotensor `Y^K`. For `K = Δ^n` this is the algebra `HolFol.formCdga k n`, and for a horn it is the
algebra `HolFol.hornCdga`. For other `K` these algebras are not constructed in this package.

**Constant extension** is the strict morphism `Y → Y ⊠ 𝓑` which sends `y` to the constant family
`1 ⊗ y` (`HolFol.LInfAlgebroidCat.cotensorConstHom`). It commutes with the change of parameters
(`HolFol.LInfAlgebroidCat.cotensorConstHom_comp_cotensorHom`).

**The theorem.** Let the anchor of `Y` be injective. For example, `Y` can be the algebroid of a
module `𝔣` of derivations of `A` which is closed under the commutator, and each `Y` with injective
anchor is isomorphic to such an algebroid, where `𝔣` is the image of the anchor
(`HolFol.LInfAlgebroidCat.isoOfInjectiveAnchor`). Then constant extension is an isomorphism

`Y ≅ Y ⊠ 𝓑`

for each `𝓑 ≠ 0` (`HolFol.LInfAlgebroidCat.cotensorConstIso`). Therefore `Y ⊠ 𝓑` is connective, and
constant extension is also an isomorphism from `Y` to the connective cover of `Y ⊠ 𝓑`
(`HolFol.LInfAlgebroidCat.cotensorConstCoverIso`). Both isomorphisms and their inverses are strict,
and they commute with the change of parameters. This applies to the algebroid of `𝔣`
(`HolFol.LInfAlgebroidCat.isIso_cotensorConstHom_ofDerivations`).

**The proof.** Let `z` be an element of `𝓑 ⊗ Y` with the anchor `1 ⊗ D`. Since `k` is a field and
`𝓑 ≠ 0`, there is a linear functional `λ : 𝓑 → k` with `λ 1 = 1`. The anchor of `a = (λ ⊗ 1) z` is
`D`. So `z` and `1 ⊗ a` have the same anchor. The anchor of `Y` stays injective after the tensor
product with `𝓑` over the field `k`, and so `z = 1 ⊗ a`.

**Parameters which are not connected.** The functional `λ` need not be multiplicative, so `𝓑` need
not have a point, and `𝓑` need not be connected. If `K` is not empty, then `1 ≠ 0` in the algebra of
the forms on `K`, and the theorem gives `Y^K ≅ Y` also if `K` is not connected. For example, let `K`
consist of two points. Then `𝓑 = k × k`, and `Y^K` is the fibre product of `Y` with itself over
`Der A`, which is the diagonal because the anchor is injective.

**The empty simplicial set.** The algebra of the forms on the empty simplicial set is `𝓑 = 0`, but
the definition of `Y ⊠ 𝓑` requires `𝓑 ≠ 0`. For `𝓑 = 0` the pullback above is `Der A` for every `Y`
(`HolFol.LInfAlgebroidCat.existsUnique_lTensor_anchor_eq_one_tmul`). The algebroid of all
derivations of `A` has the universal property of the cotensor `Y^∅`: the morphisms from an
`L∞`-algebroid `X` over `A` to it correspond to the `L∞`-morphisms `𝓑 ⊗ X → 𝓑 ⊗ Y` over `𝓑 ⊗ A`,
because there is exactly one morphism of each of the two kinds
(`HolFol.LInfAlgebroidCat.tensorHomEquivOfSubsingleton`). So `Y^∅ = Der A`, also if the anchor of
`Y` is injective.
-/

@[expose] public section

universe u

namespace HolFol

open CategoryTheory DirectSum GSym TensorProduct

/-! ### Bijective strict morphisms -/

section Inverse

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A] {𝓐 : Cdga k A}
variable {W M : Type*} [AddCommGroup W] [Module k W] [Module A W] [IsScalarTower k A W]
  [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
  {𝓦 : GrModule 𝓐 W} {𝓜 : GrModule 𝓐 M} {s : PreLInfAlgebroid 𝓦} {t : PreLInfAlgebroid 𝓜}

/-- The inverse of a bijective strict morphism is a strict morphism. -/
theorem IsStrictHom.symm {e : W ≃ₗ[A] M} (he : IsStrictHom s t e.toLinearMap) :
    IsStrictHom t s e.symm.toLinearMap := by
  have hm (i : ℤ) (y : M) (hy : y ∈ 𝓜.gr i) : e.symm.toLinearMap.restrictScalars k y ∈ 𝓦.gr i :=
    mem_gr_of_map_mem (f := e.toLinearMap.restrictScalars k) e.injective he.map_mem
      ((congrArg (· ∈ 𝓜.gr i) (e.apply_symm_apply y)).mpr hy)
  have hc (c : GSym 𝓜.gr) : GSym.map _ he.map_mem (GSym.map _ hm c) = c :=
    (GSym.map_map _ _ c).trans (GSym.map_id_apply _ e.apply_symm_apply c)
  refine ⟨hm, fun c ↦ e.injective ?_, fun a c ↦ ?_⟩
  · refine (e.apply_symm_apply _).trans (.trans ?_ (he.map_q _).symm)
    rw [hc]
  · rw [he.map_Q, hc]

end Inverse

/-! ### Constant elements of a tensor product -/

/-- **Constant elements of a tensor product over a field.** Let `f : M → N` be an injective linear
map over a field `k`, and let `B` be an algebra over `k` with `1 ≠ 0`. If the image of an element
`z` of `B ⊗ M` in `B ⊗ N` is constant, `(1 ⊗ f) z = 1 ⊗ n`, then `z` is constant: there is an `m`
with `z = 1 ⊗ m` and `f m = n`. So `M` is the pullback of `B ⊗ M → B ⊗ N ← N`.

The element `m` is the image of `z` under `l ⊗ 1` for an arbitrary linear functional `l` on `B` with
`l 1 = 1`. -/
theorem exists_one_tmul_eq_of_lTensor_eq {k B M N : Type*} [Field k] [Ring B] [Algebra k B]
    [Nontrivial B] [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N] {f : M →ₗ[k] N}
    (hf : Function.Injective f) {z : B ⊗[k] M} {n : N} (hz : f.lTensor B z = 1 ⊗ₜ n) :
    ∃ m, 1 ⊗ₜ m = z ∧ f m = n := by
  obtain ⟨l, hl⟩ := (Algebra.linearMap k B).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (algebraMap k B).injective)
  have hl₁ : l 1 = 1 := by simpa using LinearMap.congr_fun hl 1
  have key : f ∘ₗ (TensorProduct.lid k M).toLinearMap ∘ₗ l.rTensor M =
      (TensorProduct.lid k N).toLinearMap ∘ₗ l.rTensor N ∘ₗ f.lTensor B :=
    TensorProduct.ext' fun b x ↦ by simp
  have hm : f (TensorProduct.lid k M (l.rTensor M z)) = n := by
    refine (LinearMap.congr_fun key z).trans ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hz]
    simp [hl₁]
  refine ⟨_, Module.Flat.lTensor_preserves_injective_linearMap (M := B) f hf ?_, hm⟩
  rw [hz, LinearMap.lTensor_tmul, hm]

namespace LInfAlgebroidCat

section Iso

variable {k A : Type u} [Field k] [CharZero k] [Ring A] [Algebra k A] {𝓐 : Cdga k A}
  {X Y : LInfAlgebroidCat 𝓐}

/-- A bijective strict morphism is an isomorphism of `L∞`-algebroids. -/
noncomputable def isoOfStrict (e : X.carrier ≃ₗ[A] Y.carrier)
    (he : IsStrictHom X.str.toPreLInfAlgebroid Y.str.toPreLInfAlgebroid e.toLinearMap) :
    X ≅ Y where
  hom := he.toLInfHom
  inv := he.symm.toLInfHom
  hom_inv_id := (IsStrictHom.toLInfHom_comp he.symm he).symm.trans
    (LInfHom.ext (LinearMap.ext fun c ↦ e.symm_apply_apply (letter X.dg.gr c)))
  inv_hom_id := (IsStrictHom.toLInfHom_comp he he.symm).symm.trans
    (LInfHom.ext (LinearMap.ext fun c ↦ e.apply_symm_apply (letter Y.dg.gr c)))

variable {e : X.carrier ≃ₗ[A] Y.carrier}
  (he : IsStrictHom X.str.toPreLInfAlgebroid Y.str.toPreLInfAlgebroid e.toLinearMap)

theorem isoOfStrict_hom : (isoOfStrict e he).hom = he.toLInfHom := rfl

/-- The isomorphism which is given by a bijective strict morphism is strict. -/
theorem isStrict_isoOfStrict_hom : IsStrict (isoOfStrict e he).hom := ⟨_, he, rfl⟩

/-- The inverse of the isomorphism which is given by a bijective strict morphism is strict. -/
theorem isStrict_isoOfStrict_inv : IsStrict (isoOfStrict e he).inv := ⟨_, he.symm, rfl⟩

end Iso

/-! ### Constant families -/

section Const

variable {k A : Type u} [Field k] [CommRing A] [Algebra k A]
variable (Y : LInfAlgebroidCat (Cdga.ofComm k A)) (h : Y.str.StrictAnchor)
variable {B : Type u} [Ring B] [Algebra k B] [Nontrivial B] (𝓑 : Cdga k B)

/-- **Constant extension**: the linear map from `Y` to `Y ⊠ 𝓑` which sends `y` to the constant
family `1 ⊗ y`. -/
noncomputable def cotensorConst : Y.carrier →ₗ[A] (Y.cotensor h 𝓑).carrier where
  toFun y := ⟨tmk 𝓑 Y.dg.toGrModule 1 y, mem_cotensorSub.2 ⟨⟨Y.str.anchor y, Submodule.mem_top⟩,
    lmap_tmk _ 1 y⟩⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' a y := Subtype.ext (ParamExt.one_tm_smul_one_tmk a y).symm

/-- The constant family which belongs to `y` is the element `1 ⊗ y` of `𝓑 ⊗ Y`. -/
theorem cotensorIncl_cotensorConst (y : Y.carrier) :
    Y.cotensorIncl h 𝓑 (Y.cotensorConst h 𝓑 y) = tmk 𝓑 Y.dg.toGrModule 1 y := rfl

/-- **Constant extension is a strict morphism.** It is linear over `A`, it has degree zero, and it
commutes with all brackets and with the anchors. -/
theorem isStrictHom_cotensorConst : IsStrictHom Y.str.toPreLInfAlgebroid
    (Y.cotensor h 𝓑).str.toPreLInfAlgebroid (Y.cotensorConst h 𝓑) := by
  have hm (i : ℤ) (y : Y.carrier) (hy : y ∈ Y.dg.gr i) :
      (Y.cotensorConst h 𝓑).restrictScalars k y ∈ (Y.cotensor h 𝓑).dg.gr i := by
    change Y.cotensorIncl h 𝓑 (Y.cotensorConst h 𝓑 y) ∈ (Y.dg.tensor 𝓑).gr i
    rw [cotensorIncl_cotensorConst]
    exact tmk_one_mem hy
  have key (c : GSym Y.dg.gr) : GSym.map (Y.cotensorIncl h 𝓑) (Y.cotensorIncl_mem h 𝓑)
      (GSym.map _ hm c) = incS 𝓑 Y.dg.toGrModule c := by
    refine (GSym.map_map _ _ c).trans ?_
    have e : Y.cotensorIncl h 𝓑 ∘ₗ (Y.cotensorConst h 𝓑).restrictScalars k =
        tmk 𝓑 Y.dg.toGrModule 1 := LinearMap.ext (Y.cotensorIncl_cotensorConst h 𝓑)
    unfold incS
    congr 2
  obtain ⟨-, hq, hQ, -⟩ := Y.str.tensor_spec 𝓑 Y.str_ι
  refine ⟨hm, fun c ↦ Y.cotensorIncl_injective h 𝓑 ?_, fun a c ↦
    tm_one_injective (𝓐 := Cdga.ofComm k A) (𝓑 := 𝓑) ?_⟩
  · rw [cotensorIncl_q, key, hq, cotensorIncl_cotensorConst]
  · refine (hQ a c).symm.trans ((congrArg _ (key c).symm).trans ?_)
    exact (LInfAlgebroid.tm_cotensor_Q Y.str_ι (LInfAlgebroid.ofDerivations_q_ι ⊤ fun _ _ _ _ ↦
      Submodule.mem_top) (h.isStrictHom_anchor _ _) a (GSym.map _ hm c)).symm

/-- The anchor of a constant family `1 ⊗ y` is the anchor of `y`. -/
theorem anchor_cotensorConst (y : Y.carrier) :
    (Y.cotensor h 𝓑).str.anchor (Y.cotensorConst h 𝓑 y) = Y.str.anchor y :=
  Derivation.ext fun f ↦
    (((Y.isStrictHom_cotensorConst h 𝓑).map_Q f _).trans (congrArg _ (map_ι _ _ y))).symm

end Const

section ConstHom

variable {k A : Type u} [Field k] [CharZero k] [CommRing A] [Algebra k A]
variable (Y : LInfAlgebroidCat (Cdga.ofComm k A)) (h : Y.str.StrictAnchor)
variable {B B' : Type u} [Ring B] [Algebra k B] [Nontrivial B] [Ring B'] [Algebra k B']
  [Nontrivial B'] (𝓑 : Cdga k B) {𝓑' : Cdga k B'}

/-- **Constant extension** as a morphism of `L∞`-algebroids over `A` from `Y` to `Y ⊠ 𝓑`. This is an
explicit form of the morphism in `HolFol.LInfAlgebroidCat.exists_isStrict_const`. -/
noncomputable def cotensorConstHom : Y ⟶ Y.cotensor h 𝓑 :=
  (Y.isStrictHom_cotensorConst h 𝓑).toLInfHom

/-- Constant extension is strict. -/
theorem isStrict_cotensorConstHom : IsStrict (Y.cotensorConstHom h 𝓑) := ⟨_, _, rfl⟩

/-- The value of constant extension on a word `c` is `1 ⊗ y`, where `y` is the part of `c` with one
letter. -/
theorem cotensorIncl_cotensorConstHom (c : GSym Y.dg.gr) :
    Y.cotensorIncl h 𝓑 ((Y.cotensorConstHom h 𝓑).F c) =
      tmk 𝓑 Y.dg.toGrModule 1 (letter Y.dg.gr c) := rfl

variable {𝓑} in
/-- **Constant extension commutes with the change of parameters.** The change of parameters along a
homomorphism `φ : 𝓑 → 𝓑'` sends constant families to constant families. -/
theorem cotensorConstHom_comp_cotensorHom (φ : CdgaHom 𝓑 𝓑') :
    Y.cotensorConstHom h 𝓑 ≫ Y.cotensorHom h φ = Y.cotensorConstHom h 𝓑' :=
  cotensor_hom_ext fun c ↦ by
    rw [cotensorIncl_comp_cotensorHom, cotensorIncl_cotensorConstHom,
      cotensorIncl_cotensorConstHom, bmap_tmk, map_one φ.toAlgHom]

variable {𝓑} in
/-- The value of the constant families at a point of the parameters is the identity. -/
theorem cotensorConstHom_comp_cotensorEvalHom (ε : 𝓑.Point) :
    Y.cotensorConstHom h 𝓑 ≫ Y.cotensorEvalHom h ε = 𝟙 Y :=
  LInfHom.ext (LinearMap.ext fun c ↦
    (LInfHom.toLInfHom_comp_F (Y.isStrictHom_cotensorEval h ε) _ c).trans <| by
      rw [cotensorEval_apply, cotensorIncl_cotensorConstHom, evalAt_tmk_one]
      rfl)

end ConstHom

/-! ### Algebroids with injective anchor -/

section InjectiveAnchor

variable {k A : Type u} [Field k] [CommRing A] [Algebra k A]
variable {Y : LInfAlgebroidCat (Cdga.ofComm k A)} (hY : Function.Injective Y.str.anchor)

include hY

/-- An `L∞`-algebroid over `A` with injective anchor is concentrated in degree `-1`, which is the
homological degree zero before the shift, because the anchor vanishes on the other degrees. -/
theorem gr_eq_bot_of_injective_anchor {i : ℤ} (hi : i ≠ -1) : Y.dg.gr i = ⊥ :=
  (Submodule.eq_bot_iff _).2 fun _ hy ↦
    hY ((Y.str.anchor_eq_zero_of_ne hi hy).trans (map_zero _).symm)

/-- An `L∞`-algebroid over `A` with injective anchor is connective. -/
theorem isConnective_of_injective_anchor : Y.IsConnective := fun _ hi ↦
  gr_eq_bot_of_injective_anchor hY (by lia)

/-- An `L∞`-algebroid over `A` with injective anchor has no higher anchors. -/
theorem strictAnchor_of_injective_anchor : Y.str.StrictAnchor :=
  (isConnective_of_injective_anchor hY).strictAnchor

variable {B : Type u} [Ring B] [Algebra k B] [Nontrivial B] (h : Y.str.StrictAnchor)
  (𝓑 : Cdga k B)

/-- **Constant extension is bijective if the anchor is injective.** So a family with constant anchor
is constant. -/
theorem bijective_cotensorConst : Function.Bijective (Y.cotensorConst h 𝓑) := by
  refine ⟨fun y y' e ↦ hY ?_, fun z ↦ ?_⟩
  · rw [← Y.anchor_cotensorConst h 𝓑 y, e, anchor_cotensorConst]
  · obtain ⟨y, hy, -⟩ := exists_one_tmul_eq_of_lTensor_eq
      (f := Y.str.anchor.restrictScalars k) hY (Y.lTensor_anchor_cotensorIncl h 𝓑 z)
    exact ⟨y, Y.cotensorIncl_injective h 𝓑 hy⟩

/-- If the anchor of `Y` is injective, then the anchor of `Y ⊠ 𝓑` is injective. -/
theorem injective_anchor_cotensor : Function.Injective (Y.cotensor h 𝓑).str.anchor :=
  fun z z' e ↦ by
    obtain ⟨y, rfl⟩ := (bijective_cotensorConst hY h 𝓑).2 z
    obtain ⟨y', rfl⟩ := (bijective_cotensorConst hY h 𝓑).2 z'
    rw [anchor_cotensorConst, anchor_cotensorConst] at e
    rw [hY e]

/-- If the anchor of `Y` is injective, then `Y ⊠ 𝓑` is connective. By
`HolFol.LInfAlgebroidCat.gr_eq_bot_of_injective_anchor` it is even concentrated in degree `-1`. -/
theorem isConnective_cotensor_of_injective_anchor : (Y.cotensor h 𝓑).IsConnective :=
  isConnective_of_injective_anchor (injective_anchor_cotensor hY h 𝓑)

end InjectiveAnchor

section ConstIso

variable {k A : Type u} [Field k] [CharZero k] [CommRing A] [Algebra k A]
variable {X Y : LInfAlgebroidCat (Cdga.ofComm k A)}

/-- The inclusion of the connective cover of a connective `L∞`-algebroid is an isomorphism. -/
noncomputable def IsConnective.connectiveCoverIso (hX : X.IsConnective) :
    X.connectiveCover ≅ X where
  hom := X.connectiveCoverι
  inv := hX.lift (𝟙 X)
  hom_inv_id := X.isConnective_connectiveCover.hom_ext (by simp)
  inv_hom_id := hX.lift_ι _

theorem IsConnective.connectiveCoverIso_hom (hX : X.IsConnective) :
    hX.connectiveCoverIso.hom = X.connectiveCoverι := rfl

/-- The inverse of the inclusion of the connective cover of a connective `L∞`-algebroid is
strict. -/
theorem IsConnective.isStrict_connectiveCoverIso_inv (hX : X.IsConnective) :
    IsStrict hX.connectiveCoverIso.inv := hX.isStrict_lift (isStrict_id X)

variable {B B' : Type u} [Ring B] [Algebra k B] [Nontrivial B] [Ring B'] [Algebra k B']
  [Nontrivial B'] (hY : Function.Injective Y.str.anchor) (h : Y.str.StrictAnchor) (𝓑 : Cdga k B)
  {𝓑' : Cdga k B'}

/-- **The cotensors of an algebroid with injective anchor are constant.** Let `Y` be an
`L∞`-algebroid over `A` in which an element with zero anchor is zero, and let `𝓑` be a
graded-commutative dg algebra over `k` with `1 ≠ 0`. Then constant extension `y ↦ 1 ⊗ y` is an
isomorphism from `Y` to the `L∞`-algebroid `Y ⊠ 𝓑` of the families with constant anchor. The algebra
`𝓑` need not be connected, and it need not have a point. So for the algebra of forms on a simplicial
set `K` it is enough that `K` is not empty; `K` need not be connected. The algebra of forms on the
empty simplicial set is zero, and the definition of `Y ⊠ 𝓑` assumes `1 ≠ 0` in `𝓑`. In this case the
cotensor is the algebroid of all derivations of `A`
(`HolFol.LInfAlgebroidCat.tensorHomEquivOfSubsingleton`).

The hypothesis `h` is used in the definition of `Y ⊠ 𝓑`. It follows from `hY`
(`HolFol.LInfAlgebroidCat.strictAnchor_of_injective_anchor`). -/
noncomputable def cotensorConstIso : Y ≅ Y.cotensor h 𝓑 :=
  isoOfStrict (.ofBijective (Y.cotensorConst h 𝓑) (bijective_cotensorConst hY h 𝓑))
    (Y.isStrictHom_cotensorConst h 𝓑)

/-- The isomorphism `cotensorConstIso` is constant extension. In particular it is strict, and it
commutes with the change of parameters
(`HolFol.LInfAlgebroidCat.cotensorConstHom_comp_cotensorHom`). -/
theorem cotensorConstIso_hom : (cotensorConstIso hY h 𝓑).hom = Y.cotensorConstHom h 𝓑 := rfl

/-- The inverse of constant extension is strict. -/
theorem isStrict_cotensorConstIso_inv : IsStrict (cotensorConstIso hY h 𝓑).inv :=
  isStrict_isoOfStrict_inv _

variable {𝓑} in
/-- The inverse of constant extension is the value of the families at a point of the parameters. So
this value does not depend on the point. -/
theorem cotensorConstIso_inv_eq (ε : 𝓑.Point) :
    (cotensorConstIso hY h 𝓑).inv = Y.cotensorEvalHom h ε :=
  Iso.inv_ext (Y.cotensorConstHom_comp_cotensorEvalHom h ε)

/-- **The connective covers of the cotensors of an algebroid with injective anchor are constant.**
Under the hypotheses of `HolFol.LInfAlgebroidCat.cotensorConstIso` constant extension is also an
isomorphism from `Y` to the connective cover of `Y ⊠ 𝓑`. -/
noncomputable def cotensorConstCoverIso : Y ≅ (Y.cotensor h 𝓑).connectiveCover :=
  cotensorConstIso hY h 𝓑 ≪≫
    (isConnective_cotensor_of_injective_anchor hY h 𝓑).connectiveCoverIso.symm

/-- The isomorphism `cotensorConstCoverIso` is constant extension, considered as a morphism to the
connective cover. -/
theorem cotensorConstCoverIso_hom_ι :
    (cotensorConstCoverIso hY h 𝓑).hom ≫ (Y.cotensor h 𝓑).connectiveCoverι =
      Y.cotensorConstHom h 𝓑 := by
  rw [cotensorConstCoverIso, Iso.trans_hom, Category.assoc, Iso.symm_hom,
    ← IsConnective.connectiveCoverIso_hom (isConnective_cotensor_of_injective_anchor hY h 𝓑),
    Iso.inv_hom_id, Category.comp_id, cotensorConstIso_hom]

/-- The isomorphism `cotensorConstCoverIso` is strict. -/
theorem isStrict_cotensorConstCoverIso_hom : IsStrict (cotensorConstCoverIso hY h 𝓑).hom :=
  (Y.isStrict_cotensorConstHom h 𝓑).comp
    (isConnective_cotensor_of_injective_anchor hY h 𝓑).isStrict_connectiveCoverIso_inv

/-- The inverse of the isomorphism `cotensorConstCoverIso` is strict. -/
theorem isStrict_cotensorConstCoverIso_inv : IsStrict (cotensorConstCoverIso hY h 𝓑).inv :=
  (isStrict_connectiveCoverι _).comp (isStrict_cotensorConstIso_inv hY h 𝓑)

variable {𝓑} in
/-- The isomorphism `cotensorConstCoverIso` commutes with the change of parameters. -/
theorem cotensorConstCoverIso_hom_comp (φ : CdgaHom 𝓑 𝓑') :
    (cotensorConstCoverIso hY h 𝓑).hom ≫ connectiveCoverMap (Y.cotensorHom h φ) =
      (cotensorConstCoverIso hY h 𝓑').hom :=
  (isConnective_of_injective_anchor hY).hom_ext <| by
    rw [Category.assoc, connectiveCoverMap_ι, ← Category.assoc, cotensorConstCoverIso_hom_ι,
      cotensorConstCoverIso_hom_ι, cotensorConstHom_comp_cotensorHom]

/-- **Algebroids with injective anchor are modules of derivations.** Let `Y` be an `L∞`-algebroid
over `A` in which an element with zero anchor is zero. Then `Y` has no higher anchors, the image of
the anchor is a module of derivations which is closed under the commutator, and the anchor is an
isomorphism from `Y` to the algebroid of this module. -/
noncomputable def isoOfInjectiveAnchor : Y ≅ ofDerivations (LinearMap.range Y.str.anchor)
    (strictAnchor_of_injective_anchor hY).lie_mem_range_anchor :=
  isoOfStrict (.ofInjective Y.str.anchor hY)
    ((strictAnchor_of_injective_anchor hY).isStrictHom_anchor
      (strictAnchor_of_injective_anchor hY).lie_mem_range_anchor fun y ↦ ⟨y, rfl⟩)

/-- The isomorphism `isoOfInjectiveAnchor` is given by the anchor. -/
theorem isoOfInjectiveAnchor_hom : (isoOfInjectiveAnchor hY).hom =
    ((strictAnchor_of_injective_anchor hY).isStrictHom_anchor
      (strictAnchor_of_injective_anchor hY).lie_mem_range_anchor fun y ↦ ⟨y, rfl⟩).toLInfHom := rfl

/-- The inverse of the isomorphism `isoOfInjectiveAnchor` is strict. -/
theorem isStrict_isoOfInjectiveAnchor_inv : IsStrict (isoOfInjectiveAnchor hY).inv :=
  isStrict_isoOfStrict_inv _

end ConstIso

/-! ### Modules of derivations -/

section Derivations

variable {k A : Type u} [Field k] [CharZero k] [CommRing A] [Algebra k A]
variable {𝔣 : Submodule A (Derivation k A A)} (h𝔣 : ∀ X ∈ 𝔣, ∀ Y ∈ 𝔣, ⁅X, Y⁆ ∈ 𝔣)

omit [CharZero k] in
/-- The anchor of the algebroid of a module of derivations is the inclusion of this module. -/
theorem anchor_ofDerivations (X : 𝔣) : (ofDerivations 𝔣 h𝔣).str.anchor X = X.1 :=
  Derivation.ext fun f ↦ LInfAlgebroid.ofDerivations_Q_ι 𝔣 h𝔣 f X

omit [CharZero k] in
/-- The anchor of the algebroid of a module of derivations is injective. -/
theorem injective_anchor_ofDerivations : Function.Injective (ofDerivations 𝔣 h𝔣).str.anchor :=
  fun X Y e ↦ Subtype.ext <|
    (anchor_ofDerivations h𝔣 X).symm.trans (e.trans (anchor_ofDerivations h𝔣 Y))

/-- **The cotensors of a module of derivations are constant.** Let `𝔣` be a module of derivations of
`A` which is closed under the commutator, and let `𝓑` be a graded-commutative dg algebra with
`1 ≠ 0`. Then constant extension `X ↦ 1 ⊗ X` is an isomorphism from the algebroid of `𝔣` to the
pullback of `𝓑 ⊗ 𝔣 → 𝓑 ⊗ Der A ← Der A`. This pullback is connective, and constant extension is also
an isomorphism from the algebroid of `𝔣` to its connective cover. -/
theorem isIso_cotensorConstHom_ofDerivations {B : Type u} [Ring B] [Algebra k B] [Nontrivial B]
    (𝓑 : Cdga k B) :
    IsIso ((ofDerivations 𝔣 h𝔣).cotensorConstHom
      (LInfAlgebroid.strictAnchor_ofDerivations 𝔣 h𝔣) 𝓑) ∧
    ((ofDerivations 𝔣 h𝔣).cotensor
      (LInfAlgebroid.strictAnchor_ofDerivations 𝔣 h𝔣) 𝓑).IsConnective ∧
    ∃ F : ofDerivations 𝔣 h𝔣 ≅ ((ofDerivations 𝔣 h𝔣).cotensor
        (LInfAlgebroid.strictAnchor_ofDerivations 𝔣 h𝔣) 𝓑).connectiveCover,
      F.hom ≫ connectiveCoverι _ = (ofDerivations 𝔣 h𝔣).cotensorConstHom
        (LInfAlgebroid.strictAnchor_ofDerivations 𝔣 h𝔣) 𝓑 :=
  have h := injective_anchor_ofDerivations h𝔣
  ⟨(cotensorConstIso h _ 𝓑).isIso_hom, isConnective_cotensor_of_injective_anchor h _ 𝓑,
    cotensorConstCoverIso h _ 𝓑, cotensorConstCoverIso_hom_ι h _ 𝓑⟩

end Derivations

/-! ### The empty simplicial set -/

section Empty

variable {k A : Type u} [Field k] [CommRing A] [Algebra k A]
variable (X Y : LInfAlgebroidCat (Cdga.ofComm k A)) {B : Type u} [Ring B] [Algebra k B]
  [Subsingleton B] (𝓑 : Cdga k B)

/-- **The pullback for the parameters `𝓑 = 0`.** The algebra of the polynomial forms on the empty
simplicial set is zero. Let `𝓑 = 0`. Then for each derivation `D` of `A` there is exactly one
element `z` of `𝓑 ⊗ Y` whose anchor in `𝓑 ⊗ Der A` is `1 ⊗ D`. So the projection from the pullback
of `𝓑 ⊗ Y → 𝓑 ⊗ Der A ← Der A` to `Der A` is bijective. The `L∞`-algebroid `Y` is arbitrary. -/
theorem existsUnique_lTensor_anchor_eq_one_tmul (D : Derivation k A A) :
    ∃! z : TMod 𝓑 Y.dg.toGrModule,
      (Y.str.anchor.restrictScalars k).lTensor B (z : B ⊗[k] Y.carrier) = 1 ⊗ₜ D :=
  have : Subsingleton (TMod 𝓑 Y.dg.toGrModule) :=
    inferInstanceAs (Subsingleton (B ⊗[k] Y.carrier))
  ⟨0, Subsingleton.elim _ _, fun _ _ ↦ Subsingleton.elim _ _⟩

variable [CharZero k]

/-- For the parameters `𝓑 = 0` there is exactly one `L∞`-morphism `𝓑 ⊗ X → 𝓑 ⊗ Y` over `𝓑 ⊗ A`. -/
theorem nonempty_unique_tensorHom : Nonempty (Unique (LInfHom
    (X.str.tensor 𝓑 X.str_ι).toPreLInfAlgebroid (Y.str.tensor 𝓑 Y.str_ι).toPreLInfAlgebroid)) := by
  have h : Subsingleton (TMod 𝓑 Y.dg.toGrModule) :=
    inferInstanceAs (Subsingleton (B ⊗[k] Y.carrier))
  have h' : Subsingleton (TAlg 𝓑 (Cdga.ofComm k A)) :=
    (GradedTensorProduct.of k 𝓑.gr (Cdga.ofComm k A).gr).symm.injective.subsingleton
  exact ⟨⟨⟨{ F := 0
             F_one := rfl
             isHomog_F := fun _ _ _ ↦ Submodule.zero_mem _
             isLin_F := fun _ _ _ _ _ ↦ Subsingleton.elim _ _
             map_q := fun _ ↦ Subsingleton.elim _ _
             map_Q := fun _ _ ↦ Subsingleton.elim _ _ }⟩,
    fun _ ↦ LInfHom.ext (LinearMap.ext fun _ ↦ Subsingleton.elim _ _)⟩⟩

/-- **The cotensor of the empty simplicial set is the algebroid of all derivations.** Let `𝓑 = 0`.
This is the algebra of the polynomial forms on the empty simplicial set. For all `L∞`-algebroids `X`
and `Y` over `A` the `L∞`-morphisms `𝓑 ⊗ X → 𝓑 ⊗ Y` over `𝓑 ⊗ A` correspond to the morphisms from
`X` to the algebroid of all derivations of `A`, because there is exactly one morphism of each of the
two kinds. For the parameters `𝓑 ≠ 0` the `L∞`-algebroid `Y ⊠ 𝓑` has this universal property
(`HolFol.LInfAlgebroidCat.exists_cotensorEquiv`). So the cotensor `Y^∅` is `Der A` for every `Y`. -/
noncomputable def tensorHomEquivOfSubsingleton :
    LInfHom (X.str.tensor 𝓑 X.str_ι).toPreLInfAlgebroid
        (Y.str.tensor 𝓑 Y.str_ι).toPreLInfAlgebroid ≃
      (X ⟶ ofDerivations ⊤ fun _ _ _ _ ↦ Submodule.mem_top) where
  toFun _ := X.toDerivations
  invFun _ := (nonempty_unique_tensorHom X Y 𝓑).some.default
  left_inv F := ((nonempty_unique_tensorHom X Y 𝓑).some.uniq F).symm
  right_inv _ := isTerminalOfDerivations.hom_ext _ _

end Empty

end LInfAlgebroidCat

end HolFol
