module

public import HolFol.ConnectiveCover
public import HolFol.Resolutions

/-!
# The mapping spaces as families of morphisms over the forms on a simplex

Let `X` and `Y` be `L∞`-algebroids over a commutative algebra `A` over a field `k` of characteristic
zero. The `n`-simplices of the mapping space from `X` to `Y` in the simplicial category
`HolFol.LInfAlgebroidCat` are the `L∞`-morphisms `Ω (Δ ^ n) ⊗ X → Ω (Δ ^ n) ⊗ Y` over
`Ω (Δ ^ n) ⊗ A`. Here we compare them with morphisms over `A` itself. Let `Y` have no higher
anchors. For a nonzero algebra `𝓑` of parameters let `Y ⊠ 𝓑` be the `L∞`-algebroid of the elements
of `𝓑 ⊗ Y` whose anchor is constant along the parameters, that is, the pullback
`(𝓑 ⊗ Y) ×_{𝓑 ⊗ Der A} Der A` (`HolFol.LInfAlgebroidCat.cotensor`), and let `τ` be the connective
cover. If `X` lies in negative degrees, then the mapping space from `X` to `Y` is isomorphic to the
simplicial set

`[n] ↦ {L∞-morphisms X → τ (Y ⊠ Ω (Δ ^ n)) over A}`

(`HolFol.LInfAlgebroidCat.exists_iso_mapPoly`).

This simplicial set is the mapping space `Map_poly (X, Y)` of the paper on global `L∞`-algebroid
resolutions. There the forms are the right factor of the tensor product: the element `s (y ⊗ ω)` of
that paper is `(-1) ^ (|ω| |s y|) ω ⊗ s y` here. The theorem compares the mapping spaces one at a
time. The composition of that paper is the substitution of the Taylor coefficients together with the
multiplication of the forms, which is the composition in `HolFol.LInfAlgebroidCat`.
-/

@[expose] public section

universe u

namespace HolFol

open CategoryTheory DirectSum GSym TensorProduct Simplicial Opposite

/-- The words of a graded module over a nontrivial ring form a nontrivial ring. -/
instance GSym.instNontrivial {k W : Type*} [CommRing k] [Nontrivial k] [AddCommGroup W] [Module k W]
    (𝒲 : ℤ → Submodule k W) : Nontrivial (GSym 𝒲) :=
  ⟨0, 1, fun h ↦ zero_ne_one (α := k) (by simpa using congrArg (counit 𝒲) h)⟩

instance (k : Type*) [CommRing k] [Nontrivial k] (n : ℕ) : Nontrivial (Form k n) :=
  inferInstanceAs (Nontrivial (GSym (formGr k n)))

namespace LInfAlgebroidCat

variable {k A : Type u} [Field k] [CommRing A] [Algebra k A]

/-! ### The extension with constant anchor -/

section Cotensor

variable {B : Type u} [Ring B] [Algebra k B] [Nontrivial B]
variable (Y : LInfAlgebroidCat (Cdga.ofComm k A)) (h : Y.str.StrictAnchor) (𝓑 : Cdga k B)

/-- **The extension with constant anchor** `Y ⊠ 𝓑 = (𝓑 ⊗ Y) ×_{𝓑 ⊗ Der A} Der A` of an
`L∞`-algebroid `Y` without higher anchors. It consists of the elements of `𝓑 ⊗ Y` whose anchor is
constant along the parameters (`HolFol.LInfAlgebroidCat.mem_range_cotensorIncl`). The algebra `𝓑` of
parameters is not zero. For `𝓑 = 0` the pullback is `Der A`, which is not a submodule of
`𝓑 ⊗ Y`. -/
noncomputable def cotensor : LInfAlgebroidCat (Cdga.ofComm k A) where
  carrier := cotensorSub 𝓑 Y.dg (DGModule.ofDerivations ⊤)
    (Y.str.anchor.codRestrict ⊤ fun _ ↦ Submodule.mem_top)
  dg := _
  str := LInfAlgebroid.cotensor 𝓑 Y.str_ι
    (LInfAlgebroid.ofDerivations_q_ι ⊤ fun _ _ _ _ ↦ Submodule.mem_top) (h.isStrictHom_anchor _ _)
  str_ι := LInfAlgebroid.cotensor_q_ι Y.str_ι _ (h.isStrictHom_anchor _ _)

/-- The inclusion of `Y ⊠ 𝓑` in `𝓑 ⊗ Y`. -/
noncomputable def cotensorIncl : (Y.cotensor h 𝓑).carrier →ₗ[k] TMod 𝓑 Y.dg.toGrModule :=
  Submodule.subtype _

theorem cotensorIncl_injective : Function.Injective (Y.cotensorIncl h 𝓑) :=
  Subtype.val_injective

theorem cotensorIncl_mem (i : ℤ) (z : (Y.cotensor h 𝓑).carrier)
    (hz : z ∈ (Y.cotensor h 𝓑).dg.gr i) : Y.cotensorIncl h 𝓑 z ∈ (Y.dg.tensor 𝓑).gr i := hz

/-- A function `f` acts on `Y ⊠ 𝓑` as `1 ⊗ f`. -/
theorem cotensorIncl_smul (f : A) (z : (Y.cotensor h 𝓑).carrier) :
    Y.cotensorIncl h 𝓑 (f • z) = tm 𝓑 (Cdga.ofComm k A) 1 f • Y.cotensorIncl h 𝓑 z := rfl

/-- The brackets of `Y ⊠ 𝓑` are the restrictions of the brackets of the scalar extension. -/
theorem cotensorIncl_q (c : GSym (Y.cotensor h 𝓑).dg.gr) :
    Y.cotensorIncl h 𝓑 ((Y.cotensor h 𝓑).str.q c) = (Y.str.tensor 𝓑 Y.str_ι).q
      (GSym.map (Y.cotensorIncl h 𝓑) (Y.cotensorIncl_mem h 𝓑) c) :=
  LInfAlgebroid.coe_cotensor_q Y.str_ι
    (LInfAlgebroid.ofDerivations_q_ι ⊤ fun _ _ _ _ ↦ Submodule.mem_top) (h.isStrictHom_anchor _ _) c

variable {Y 𝓑} in
omit [Nontrivial B] in
/-- The anchor of an element of `𝓑 ⊗ Y`, computed in the algebroid of all derivations. -/
private theorem lTensor_subtype_lmap (z : TMod 𝓑 Y.dg.toGrModule) :
    ((⊤ : Submodule A (Derivation k A A)).subtype.restrictScalars k).lTensor B
      (lmap 𝓑 (𝓜 := (DGModule.ofDerivations ⊤).toGrModule)
        (Y.str.anchor.codRestrict ⊤ fun _ ↦ Submodule.mem_top) z) =
      (Y.str.anchor.restrictScalars k).lTensor B (z : B ⊗[k] Y.carrier) :=
  (LinearMap.lTensor_comp_apply B _ _ _).symm

/-- The anchor of an element of `Y ⊠ 𝓑` is the derivation `D` for which the anchor of this element
in `𝓑 ⊗ Der A` is `1 ⊗ D`. -/
theorem lTensor_anchor_cotensorIncl (z : (Y.cotensor h 𝓑).carrier) :
    (Y.str.anchor.restrictScalars k).lTensor B (Y.cotensorIncl h 𝓑 z : B ⊗[k] Y.carrier) =
      1 ⊗ₜ (Y.cotensor h 𝓑).str.anchor z := by
  have hp := h.isStrictHom_anchor (L := ⊤) (fun _ _ _ _ ↦ Submodule.mem_top)
    fun _ ↦ Submodule.mem_top
  have e : (cotensorProj 𝓑 Y.dg (DGModule.ofDerivations ⊤) _ z).1 =
      (Y.cotensor h 𝓑).str.anchor z := Derivation.ext fun f ↦
    ((LInfAlgebroid.cotensor_Q_ι (𝓑 := 𝓑) Y.str_ι (LInfAlgebroid.ofDerivations_q_ι ⊤ fun _ _ _ _ ↦
      Submodule.mem_top) hp f z).trans (LInfAlgebroid.ofDerivations_Q_ι _ _ f _)).symm
  rw [← e]
  refine (lTensor_subtype_lmap _).symm.trans ?_
  exact congrArg _ (lmap_cotensor (𝓜 := DGModule.ofDerivations ⊤) z)

/-- An element of `𝓑 ⊗ Y` belongs to `Y ⊠ 𝓑` if and only if its anchor in `𝓑 ⊗ Der A` is constant
along the parameters, that is, of the form `1 ⊗ D`. -/
theorem mem_range_cotensorIncl {z : TMod 𝓑 Y.dg.toGrModule} :
    z ∈ LinearMap.range (Y.cotensorIncl h 𝓑) ↔ ∃ D : Derivation k A A,
      (Y.str.anchor.restrictScalars k).lTensor B (z : B ⊗[k] Y.carrier) = 1 ⊗ₜ D := by
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨_, Y.lTensor_anchor_cotensorIncl h 𝓑 z⟩
  · rintro ⟨D, hD⟩
    refine ⟨⟨z, mem_cotensorSub.2 ⟨⟨D, Submodule.mem_top⟩, ?_⟩⟩, rfl⟩
    refine Module.Flat.lTensor_preserves_injective_linearMap (M := B)
      ((⊤ : Submodule A (Derivation k A A)).subtype.restrictScalars k) Subtype.val_injective ?_
    exact (lTensor_subtype_lmap z).trans hD

/-- There are no higher anchors on `Y ⊠ 𝓑`. So its structure is determined by the brackets and the
anchor. -/
theorem strictAnchor_cotensor : (Y.cotensor h 𝓑).str.StrictAnchor := fun a x y c ↦ by
  have hs := LInfAlgebroid.isStrictHom_cotensorProj (𝓑 := 𝓑) Y.str_ι
    (LInfAlgebroid.ofDerivations_q_ι ⊤ fun _ _ _ _ ↦ Submodule.mem_top)
    (h.isStrictHom_anchor (L := ⊤) (fun _ _ _ _ ↦ Submodule.mem_top) fun _ ↦ Submodule.mem_top)
  refine ((hs.map_Q a _).trans (congrArg _ ((GSym.map_ι_mul _ _ _ _).trans
    (congrArg _ (GSym.map_ι_mul _ _ _ _))))).trans ?_
  exact LInfAlgebroid.strictAnchor_ofDerivations _ _ a _ _ _

end Cotensor

/-! ### The connective cover -/

section ConnectiveCover

/-- The `L∞`-algebroid `X` is connective: it lies in negative degrees of the shifted grading. -/
def IsConnective (X : LInfAlgebroidCat (Cdga.ofComm k A)) : Prop := ∀ i, 0 ≤ i → X.dg.gr i = ⊥

variable (X Y Z : LInfAlgebroidCat (Cdga.ofComm k A))

/-- The good connective cover of an `L∞`-algebroid. It contains the elements of degree at most `-2`
and the cycles of degree `-1`. -/
noncomputable def connectiveCover : LInfAlgebroidCat (Cdga.ofComm k A) where
  carrier := X.dg.connSub
  dg := X.dg.connectiveCover
  str := X.str.connectiveCover X.str_ι
  str_ι := X.str.connectiveCover_q_ι X.str_ι

theorem isConnective_connectiveCover : X.connectiveCover.IsConnective :=
  fun _ hi ↦ X.dg.connectiveCover_gr_eq_bot hi

variable [CharZero k]

/-- The inclusion of the connective cover, a strict morphism. -/
noncomputable def connectiveCoverι : X.connectiveCover ⟶ X :=
  (X.str.isStrictHom_connSub_subtype X.str_ι).toLInfHom

variable {X Y Z}

/-- The universal property of the connective cover. -/
theorem IsConnective.existsUnique_lift (hX : X.IsConnective) (F : X ⟶ Y) :
    ∃! G : X ⟶ Y.connectiveCover, G ≫ Y.connectiveCoverι = F :=
  LInfHom.existsUnique_connectiveCover Y.str Y.str_ι X.str_ι hX F

/-- The factorization of a morphism from a connective object through the connective cover. -/
noncomputable def IsConnective.lift (hX : X.IsConnective) (F : X ⟶ Y) : X ⟶ Y.connectiveCover :=
  (hX.existsUnique_lift F).choose

@[reassoc (attr := simp)]
theorem IsConnective.lift_ι (hX : X.IsConnective) (F : X ⟶ Y) :
    hX.lift F ≫ Y.connectiveCoverι = F :=
  (hX.existsUnique_lift F).choose_spec.1

theorem IsConnective.hom_ext (hX : X.IsConnective) {F G : X ⟶ Y.connectiveCover}
    (h : F ≫ Y.connectiveCoverι = G ≫ Y.connectiveCoverι) : F = G :=
  (hX.existsUnique_lift _).unique h rfl

/-- The morphism of the connective covers which is induced by a morphism. -/
noncomputable def connectiveCoverMap (F : X ⟶ Y) : X.connectiveCover ⟶ Y.connectiveCover :=
  X.isConnective_connectiveCover.lift (X.connectiveCoverι ≫ F)

@[reassoc (attr := simp)]
theorem connectiveCoverMap_ι (F : X ⟶ Y) :
    connectiveCoverMap F ≫ Y.connectiveCoverι = X.connectiveCoverι ≫ F :=
  X.isConnective_connectiveCover.lift_ι _

@[simp]
theorem connectiveCoverMap_id : connectiveCoverMap (𝟙 X) = 𝟙 _ :=
  X.isConnective_connectiveCover.hom_ext (by simp)

@[reassoc]
theorem connectiveCoverMap_comp (F : X ⟶ Y) (G : Y ⟶ Z) :
    connectiveCoverMap (F ≫ G) = connectiveCoverMap F ≫ connectiveCoverMap G :=
  X.isConnective_connectiveCover.hom_ext (by simp)

end ConnectiveCover

/-! ### The mapping spaces -/

section MapPoly

variable [CharZero k] (X Y : LInfAlgebroidCat (Cdga.ofComm k A)) (h : Y.str.StrictAnchor)

section Parameters

variable {B B' B'' : Type u} [Ring B] [Algebra k B] [Nontrivial B] [Ring B'] [Algebra k B']
  [Nontrivial B'] [Ring B''] [Algebra k B''] [Nontrivial B'']
  {𝓑 : Cdga k B} {𝓑' : Cdga k B'} {𝓑'' : Cdga k B''}

/-- The strict morphism `Y ⊠ 𝓑 → Y ⊠ 𝓑'` which is induced by a homomorphism `φ : 𝓑 → 𝓑'` of the
algebras of parameters. -/
noncomputable def cotensorHom (φ : CdgaHom 𝓑 𝓑') : Y.cotensor h 𝓑 ⟶ Y.cotensor h 𝓑' :=
  (LInfAlgebroid.isStrictHom_cotensorMap Y.str_ι
    (LInfAlgebroid.ofDerivations_q_ι ⊤ fun _ _ _ _ ↦ Submodule.mem_top)
    (h.isStrictHom_anchor _ _) φ).toLInfHom

variable {X} in
theorem cotensorIncl_comp_cotensorHom (φ : CdgaHom 𝓑 𝓑') (F : X ⟶ Y.cotensor h 𝓑)
    (c : GSym X.dg.gr) : Y.cotensorIncl h 𝓑' ((F ≫ Y.cotensorHom h φ).F c) =
      bmap Y.dg.toGrModule φ (Y.cotensorIncl h 𝓑 (F.F c)) :=
  congrArg (Y.cotensorIncl h 𝓑') (LInfHom.toLInfHom_comp_F _ F c)

variable {X Y h} in
/-- A morphism to `Y ⊠ 𝓑` is determined by its values in `𝓑 ⊗ Y`. -/
theorem cotensor_hom_ext {F G : X ⟶ Y.cotensor h 𝓑}
    (e : ∀ c, Y.cotensorIncl h 𝓑 (F.F c) = Y.cotensorIncl h 𝓑 (G.F c)) : F = G :=
  LInfHom.ext (LinearMap.ext fun c ↦ Y.cotensorIncl_injective h 𝓑 (e c))

theorem cotensorHom_id : Y.cotensorHom h (.id 𝓑) = 𝟙 _ :=
  cotensor_hom_ext fun c ↦ by
    rw [← Category.id_comp (Y.cotensorHom h _), cotensorIncl_comp_cotensorHom, bmap_id]

theorem cotensorHom_comp (ψ : CdgaHom 𝓑' 𝓑'') (φ : CdgaHom 𝓑 𝓑') :
    Y.cotensorHom h (ψ.comp φ) = Y.cotensorHom h φ ≫ Y.cotensorHom h ψ :=
  cotensor_hom_ext fun c ↦ by
    rw [cotensorIncl_comp_cotensorHom, ← Category.id_comp (Y.cotensorHom h (ψ.comp φ)),
      ← Category.id_comp (Y.cotensorHom h φ), cotensorIncl_comp_cotensorHom,
      cotensorIncl_comp_cotensorHom, bmap_comp]

end Parameters

/-- The simplicial set of the `L∞`-morphisms over `A` from `X` to the connective covers of
`Y ⊠ Ω (Δ ^ n)`. -/
noncomputable def mapPoly : SSet.{u} where
  obj a := X ⟶ (Y.cotensor h (formCdga k a.unop.len)).connectiveCover
  map f := ↾fun F ↦ F ≫ connectiveCoverMap (Y.cotensorHom h (formPullback k f.unop))
  map_id a := ConcreteCategory.hom_ext _ _ fun F ↦ by
    refine (congrArg (F ≫ connectiveCoverMap ·) ((congrArg (Y.cotensorHom h)
      (formPullback_id k a.unop)).trans (Y.cotensorHom_id h))).trans ?_
    rw [connectiveCoverMap_id]
    exact Category.comp_id F
  map_comp f g := ConcreteCategory.hom_ext _ _ fun F ↦ by
    refine (congrArg (F ≫ connectiveCoverMap ·) ((congrArg (Y.cotensorHom h)
      (formPullback_comp k g.unop f.unop)).trans (Y.cotensorHom_comp h _ _))).trans ?_
    rw [connectiveCoverMap_comp]
    exact (Category.assoc _ _ _).symm

variable {X Y h}

/-- The morphisms from `X` to `Y ⊠ 𝓑` are the `L∞`-morphisms `𝓑 ⊗ X → 𝓑 ⊗ Y` over `𝓑 ⊗ A`. The
bijection is the restriction to the words of `X`. Here `X` can have higher anchors. -/
theorem exists_cotensorEquiv {B : Type u} [Ring B] [Algebra k B] [Nontrivial B] (𝓑 : Cdga k B) :
    ∃ e : LInfHom (X.str.tensor 𝓑 X.str_ι).toPreLInfAlgebroid
        (Y.str.tensor 𝓑 Y.str_ι).toPreLInfAlgebroid ≃ (X ⟶ Y.cotensor h 𝓑),
      ∀ F c, Y.cotensorIncl h 𝓑 ((e F).F c) = F.F (incS 𝓑 X.dg.toGrModule c) :=
  LInfHom.exists_cotensorEquiv (hr := X.str_ι) Y.str_ι
    (LInfAlgebroid.ofDerivations_q_ι ⊤ fun _ _ _ _ ↦ Submodule.mem_top)
    (h.isStrictHom_anchor _ _) (LInfAlgebroid.eq_zero_of_ofDerivations_Q _ _) X.toDerivations

variable (Y h) in
/-- **The mapping spaces are the spaces of families over the forms.** Let `X` be connective, and let
`Y` have no higher anchors. The mapping space from `X` to `Y` is isomorphic to the simplicial set of
the `L∞`-morphisms over `A` from `X` to the connective covers of `Y ⊠ Ω (Δ ^ n)`. The isomorphism
restricts an `L∞`-morphism `Ω (Δ ^ n) ⊗ X → Ω (Δ ^ n) ⊗ Y` to the words of `X`. -/
theorem exists_iso_mapPoly (hX : X.IsConnective) :
    ∃ e : mapSSet X.str_ι Y.str_ι ≅ mapPoly X Y h, ∀ (a : SimplexCategoryᵒᵖ)
      (F : LInfHom (X.str.tensor (formCdga k a.unop.len) X.str_ι).toPreLInfAlgebroid
        (Y.str.tensor (formCdga k a.unop.len) Y.str_ι).toPreLInfAlgebroid) (c : GSym X.dg.gr),
      Y.cotensorIncl h _ (LInfHom.F (((e.hom.app a F : X ⟶ _) ≫ connectiveCoverι _)) c) =
        F.F (incS _ _ c) := by
  choose e he using fun n ↦ exists_cotensorEquiv (X := X) (Y := Y) (h := h) (formCdga k n)
  let l (Z : LInfAlgebroidCat (Cdga.ofComm k A)) : (X ⟶ Z) ≃ (X ⟶ Z.connectiveCover) :=
    ⟨hX.lift, (· ≫ Z.connectiveCoverι), hX.lift_ι, fun G ↦ hX.hom_ext (hX.lift_ι _)⟩
  refine ⟨NatIso.ofComponents (fun a ↦ Equiv.toIso ((e a.unop.len).trans (l _))) fun {a b} f ↦
    ConcreteCategory.hom_ext _ _ fun F ↦ hX.hom_ext ?_, fun a F c ↦ ?_⟩
  · change LInfHom (X.str.tensor (formCdga k a.unop.len) X.str_ι).toPreLInfAlgebroid
      (Y.str.tensor (formCdga k a.unop.len) Y.str_ι).toPreLInfAlgebroid at F
    change hX.lift (e _ (F.map (formPullback k f.unop))) ≫ connectiveCoverι _ =
      (hX.lift (e _ F) ≫ connectiveCoverMap (Y.cotensorHom h (formPullback k f.unop))) ≫
        connectiveCoverι _
    rw [hX.lift_ι, Category.assoc, connectiveCoverMap_ι, hX.lift_ι_assoc]
    refine cotensor_hom_ext fun c ↦ ?_
    rw [he, cotensorIncl_comp_cotensorHom, he, ← LInfHom.map_spec, bmapS_incS]
  · refine Eq.trans ?_ (he _ F c)
    exact congrArg (fun G ↦ Y.cotensorIncl h _ (LInfHom.F G c)) (hX.lift_ι _)

end MapPoly

end LInfAlgebroidCat

end HolFol
