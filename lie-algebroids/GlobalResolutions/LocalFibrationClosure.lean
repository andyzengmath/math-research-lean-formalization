module

public import GlobalResolutions.KanComplexes
public import GlobalResolutions.LocalFibrations
public import GlobalResolutions.SheafCotensors
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
import Mathlib.CategoryTheory.Functor.ReflectsIso.Limits

/-!
# Pull-backs, products and cotensors of local fibrations

The category of simplicial sheaves on the site of Euclidean open sets has all limits. A commutative
square of simplicial sheaves is a pull-back square if and only if the squares of the simplicial sets
of sections over all open sets `U` are pull-back squares, and if and only if the squares of the
stalks at all germ points are pull-back squares.

It follows that local fibrations are closed under compositions, pull-backs and finite products, and
that all isomorphisms are local fibrations. A simplicial sheaf `X` is locally Kan if and only if the
morphism from `X` to the terminal object is a local fibration. So the terminal object and finite
products of locally Kan simplicial sheaves are locally Kan, and a fibre product `X ×_Z Y` is locally
Kan if `X → Z` is a local fibration and `Y` is locally Kan.

Let `i : K → L` be a monomorphism of finite simplicial sets and let `f : X → Y` be a local
fibration. Then the morphism

`X^L → X^K ×_{Y^K} Y^L`

is a local fibration, because its map of stalks is the corresponding map for the Kan fibration
`X_d → Y_d`. In particular `X^K` is locally Kan if `X` is locally Kan, and then the restriction
`X^L → X^K` is a local fibration. The fibre product is given in the form of Mathlib's structure
`Functor.PullbackObjObj`, which consists of a fibre product and of the induced map `π`.

## Main definitions

* `SimplicialSheaf.localFibrations`: the class of the local fibrations.
* `SimplicialSheaf.stalkPullbackObjObj`: the stalk of the fibre product `X^K ×_{Y^K} Y^L`.

## Main results

* `SimplicialSheaf.isPullback_iff_sections`, `SimplicialSheaf.isPullback_iff_stalk`: pull-back
  squares on sections and on stalks.
* `SimplicialSheaf.IsLocalFibration.comp`, `SimplicialSheaf.IsLocalFibration.of_isPullback`,
  `SimplicialSheaf.IsLocalFibration.prod_map`, `SimplicialSheaf.isLocalFibration_piMap`,
  `SimplicialSheaf.isLocalFibration_of_isIso`: closure properties of local fibrations.
* `SimplicialSheaf.isLocallyKan_iff_isLocalFibration`: the description by the terminal object.
* `SimplicialSheaf.isLocallyKan_of_isTerminal`, `SimplicialSheaf.IsLocallyKan.of_isPullback`,
  `SimplicialSheaf.IsLocallyKan.of_isLimit`: closure properties of locally Kan simplicial sheaves.
* `SimplicialSheaf.isLocalFibration_pullbackObjObj_π`: the morphism `X^L → X^K ×_{Y^K} Y^L` is a
  local fibration.
* `SimplicialSheaf.IsLocallyKan.cotensor`, `SimplicialSheaf.IsLocalFibration.cotensor`,
  `SimplicialSheaf.IsLocallyKan.isLocalFibration_cotensor_map`: the cases `X^K`, `X^K → Y^K` and
  `X^L → X^K`.
-/

@[expose] public section

open CategoryTheory Limits Opposite HomotopicalAlgebra
open scoped Simplicial SSet.modelCategoryQuillen GlobalResolutions.WeakHomotopy

noncomputable section

namespace GlobalResolutions.SimplicialSheaf

open Kernel.Bar Kernel.Bar.TestOpen

universe u

/-! ### Pull-back squares -/

/-- Two morphisms of simplicial sheaves are equal if all their maps of stalks are equal. -/
theorem hom_ext_stalk {X Y : SimplicialSheaf.{u}} {f g : X ⟶ Y}
    (h : ∀ d : ℕ, (stalk d).map f = (stalk d).map g) : f = g :=
  jointlyReflectIsomorphisms_stalk.{u}.jointlyFaithful.map_injective h

section Pullbacks

variable {P X Y Z : SimplicialSheaf.{u}} {p : P ⟶ X} {q : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}

/-- Pull-backs of simplicial sheaves are computed on sections: a square of simplicial sheaves is a
pull-back square if and only if for each open set `U` the square of the simplicial sets of sections
over `U` is a pull-back square. -/
theorem isPullback_iff_sections :
    IsPullback p q f g ↔ ∀ U : TestOpen,
      IsPullback ((sections.map p).app (op U)) ((sections.map q).app (op U))
        ((sections.map f).app (op U)) ((sections.map g).app (op U)) :=
  ⟨fun h U => h.map (sections ⋙ (evaluation _ _).obj (op U)), fun h =>
    IsPullback.of_map_of_faithful sections (IsPullback.of_forall_isPullback_app fun U => h U.unop)⟩

/-- Pull-backs of simplicial sheaves commute with stalks: a square of simplicial sheaves is a
pull-back square if and only if for each `d ≥ 0` the square of the stalks at the germ point `p_d` is
a pull-back square of simplicial sets. -/
theorem isPullback_iff_stalk :
    IsPullback p q f g ↔ ∀ d : ℕ,
      IsPullback ((stalk d).map p) ((stalk d).map q) ((stalk d).map f) ((stalk d).map g) := by
  refine ⟨fun h d => h.map (stalk d), fun h => ?_⟩
  have w : p ≫ f = q ≫ g := hom_ext_stalk fun d => by
    rw [(stalk d).map_comp, (stalk d).map_comp, (h d).w]
  exact ⟨⟨w⟩, ⟨jointlyReflectIsomorphisms_stalk.{u}.jointlyReflectsLimit fun d =>
    (PullbackCone.isLimitMapConeEquiv _ _).symm (h d).isLimit⟩⟩

end Pullbacks

/-! ### Closure properties of local fibrations -/

instance isStableUnderProductsOfShape_fibrations (J : Type*) :
    (fibrations SSet.{u}).IsStableUnderProductsOfShape J :=
  inferInstanceAs (SSet.modelCategoryQuillen.J.rlp.IsStableUnderProductsOfShape J)

/-- If a map `p` of simplicial sets is isomorphic to a Kan fibration, then it is a Kan fibration. -/
theorem fibration_of_isIso_comm {A B A' B' : SSet.{u}} {p : A ⟶ B} {p' : A' ⟶ B'} (a : A ⟶ A')
    (b : B ⟶ B') [IsIso a] [IsIso b] (w : p ≫ b = a ≫ p') (h : Fibration p') : Fibration p := by
  have e : p = a ≫ p' ≫ inv b := by
    rw [← reassoc_of% w, IsIso.hom_inv_id, Category.comp_id]
  rw [e]
  infer_instance

/-- The class of the local fibrations of simplicial sheaves. -/
def localFibrations : MorphismProperty SimplicialSheaf.{u} := fun _ _ f => IsLocalFibration f

/-- The class of the local fibrations is the intersection of the inverse images of the class of the
Kan fibrations under all stalk functors. -/
theorem localFibrations_eq_iInf :
    localFibrations.{u} = ⨅ d : ℕ, (fibrations SSet.{u}).inverseImage (stalk d) := by
  ext X Y f
  simp only [MorphismProperty.iInf_iff]
  exact forall_congr' fun d => fibration_iff _

/-- Identities are local fibrations, and compositions of local fibrations are local fibrations. -/
instance isMultiplicative_localFibrations : localFibrations.{u}.IsMultiplicative where
  id_mem X d := by
    rw [(stalk d).map_id]
    infer_instance
  comp_mem f g hf hg d := by
    have := hf d
    have := hg d
    rw [(stalk d).map_comp]
    infer_instance

/-- Pull-backs of local fibrations are local fibrations. -/
instance isStableUnderBaseChange_localFibrations :
    localFibrations.{u}.IsStableUnderBaseChange where
  of_isPullback h hg d := ⟨MorphismProperty.of_isPullback (h.map (stalk d)) (hg d).mem⟩

/-- Finite products of local fibrations are local fibrations. -/
instance isStableUnderProductsOfShape_localFibrations (J : Type*) [Finite J] :
    localFibrations.{u}.IsStableUnderProductsOfShape J where
  condition _ _ _ _ h₁ h₂ f hf φ hφ d :=
    ⟨MorphismProperty.limitsOfShape_le _ (MorphismProperty.limitsOfShape.mk' _ _ _ _
      (isLimitOfPreserves (stalk d) h₁) (isLimitOfPreserves (stalk d) h₂)
      (Functor.whiskerRight f (stalk d)) (fun j => (hf j d).mem) ((stalk d).map φ)
      fun j => ((stalk d).map_comp _ _).symm.trans ((congrArg (stalk d).map (hφ j)).trans
        ((stalk d).map_comp _ _)))⟩

section Closure

variable {P X Y Z T : SimplicialSheaf.{u}} {p : P ⟶ X} {q : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}

/-- Isomorphisms of simplicial sheaves are local fibrations. -/
theorem isLocalFibration_of_isIso (f : X ⟶ Z) [IsIso f] : IsLocalFibration f :=
  fun _ => inferInstance

/-- Compositions of local fibrations are local fibrations. -/
theorem IsLocalFibration.comp (hf : IsLocalFibration f) {h : Z ⟶ T} (hh : IsLocalFibration h) :
    IsLocalFibration (f ≫ h) :=
  localFibrations.comp_mem f h hf hh

/-- Pull-backs of local fibrations are local fibrations: in a pull-back square with the sides
`q : P → Y` and `f : X → Z`, if `f` is a local fibration, then `q` is a local fibration. -/
theorem IsLocalFibration.of_isPullback (h : IsPullback p q f g) (hf : IsLocalFibration f) :
    IsLocalFibration q :=
  MorphismProperty.of_isPullback (P := localFibrations) h hf

/-- If `f : X → Z` is a local fibration, then `X ×_Z Y → Y` is a local fibration. -/
theorem IsLocalFibration.pullback_snd (hf : IsLocalFibration f) (g : Y ⟶ Z) :
    IsLocalFibration (pullback.snd f g) :=
  hf.of_isPullback (IsPullback.of_hasPullback f g)

/-- If `g : Y → Z` is a local fibration, then `X ×_Z Y → X` is a local fibration. -/
theorem IsLocalFibration.pullback_fst (f : X ⟶ Z) (hg : IsLocalFibration g) :
    IsLocalFibration (pullback.fst f g) :=
  hg.of_isPullback (IsPullback.of_hasPullback f g).flip

/-- The product of two local fibrations is a local fibration. -/
theorem IsLocalFibration.prod_map {X' Z' : SimplicialSheaf.{u}} {f' : X' ⟶ Z'}
    (hf : IsLocalFibration f) (hf' : IsLocalFibration f') : IsLocalFibration (prod.map f f') := by
  have h : localFibrations (limMap (mapPair (F := pair X X') (G := pair Z Z') f f')) :=
    MorphismProperty.limMap _ fun j => by
      rcases j with ⟨_ | _⟩
      · exact hf
      · exact hf'
  exact h

/-- The product of a finite family of local fibrations is a local fibration. -/
theorem isLocalFibration_piMap {J : Type*} [Finite J] {X Y : J → SimplicialSheaf.{u}}
    (f : ∀ j, X j ⟶ Y j) (hf : ∀ j, IsLocalFibration (f j)) :
    IsLocalFibration (Limits.Pi.map f) := by
  have h : localFibrations (limMap (Discrete.natTrans (F := Discrete.functor X)
      (G := Discrete.functor Y) fun j => f j.as)) := MorphismProperty.limMap _ fun j => hf j.as
  exact h

/-! ### Closure properties of locally Kan simplicial sheaves -/

/-- A simplicial sheaf `X` is locally Kan if and only if the morphism from `X` to a terminal object
is a local fibration. -/
theorem isLocallyKan_iff_isLocalFibration (hT : IsTerminal T) (t : X ⟶ T) :
    IsLocallyKan X ↔ IsLocalFibration t :=
  forall_congr' fun d => isFibrant_iff_of_isTerminal ((stalk d).map t)
    (hT.isTerminalObj (stalk d) T)

/-- Terminal simplicial sheaves are locally Kan. -/
theorem isLocallyKan_of_isTerminal (hT : IsTerminal T) : IsLocallyKan T :=
  (isLocallyKan_iff_isLocalFibration hT (𝟙 T)).mpr (isLocalFibration_of_isIso _)

/-- If `X → Z` is a local fibration and `Z` is locally Kan, then `X` is locally Kan. -/
theorem IsLocalFibration.isLocallyKan (hf : IsLocalFibration f) (hZ : IsLocallyKan Z) :
    IsLocallyKan X := fun d =>
  have := hf d
  have := hZ d
  isFibrant_of_fibration ((stalk d).map f)

/-- If `X` is locally Kan, then each simplicial sheaf which is isomorphic to `X` is locally Kan. -/
theorem IsLocallyKan.of_iso (e : X ≅ Y) (hX : IsLocallyKan X) : IsLocallyKan Y :=
  (isLocalFibration_of_isIso e.inv).isLocallyKan hX

/-- A fibre product `X ×_Z Y` is locally Kan if `X → Z` is a local fibration and `Y` is locally
Kan. -/
theorem IsLocallyKan.of_isPullback (h : IsPullback p q f g) (hf : IsLocalFibration f)
    (hY : IsLocallyKan Y) : IsLocallyKan P :=
  (hf.of_isPullback h).isLocallyKan hY

/-- Finite products of locally Kan simplicial sheaves are locally Kan. The product is given by a
limit cone of a family, which is a functor on a discrete category. -/
theorem IsLocallyKan.of_isLimit {J : Type*} [Finite J] {F : Discrete J ⥤ SimplicialSheaf.{u}}
    {c : Cone F} (hc : IsLimit c) (hF : ∀ j, IsLocallyKan (F.obj j)) : IsLocallyKan c.pt := by
  intro d
  rw [kanComplex_iff_exists_extension]
  intro n k a
  choose b hb using fun j => kanComplex_iff_exists_extension.mp (hF j d) n k
    (a ≫ (stalk d).map (c.π.app j))
  have hc' := isLimitOfPreserves (stalk d) hc
  let b' : Cone (F ⋙ stalk d) := ⟨Δ[n + 1], Discrete.natTrans (F := (Functor.const _).obj _) b⟩
  exact ⟨hc'.lift b', hc'.hom_ext fun j => (Category.assoc _ _ _).trans
    ((congrArg (Λ[n + 1, k].ι ≫ ·) (hc'.fac b' j)).trans (hb j))⟩

/-- The product of two locally Kan simplicial sheaves is locally Kan. -/
theorem IsLocallyKan.prod (hX : IsLocallyKan X) (hY : IsLocallyKan Y) : IsLocallyKan (X ⨯ Y) :=
  IsLocallyKan.of_isLimit (limit.isLimit (pair X Y)) fun j => by
    rcases j with ⟨_ | _⟩
    · exact hX
    · exact hY

/-- The product of a finite family of locally Kan simplicial sheaves is locally Kan. -/
theorem isLocallyKan_piObj {J : Type*} [Finite J] (X : J → SimplicialSheaf.{u})
    (hX : ∀ j, IsLocallyKan (X j)) : IsLocallyKan (∏ᶜ X) :=
  IsLocallyKan.of_isLimit (limit.isLimit (Discrete.functor X)) fun j => hX j.as

end Closure

/-! ### Cotensors -/

section Cotensors

variable {K L : SSet.{u}} {i : K ⟶ L} {X Y : SimplicialSheaf.{u}} {f : X ⟶ Y}

/-- Let `K` and `L` be finite simplicial sets. The stalk of a fibre product `X^K ×_{Y^K} Y^L` of
simplicial sheaves is a fibre product `(X_d)^K ×_{(Y_d)^K} (Y_d)^L` of simplicial sets. -/
def stalkPullbackObjObj [K.Finite] [L.Finite] (sq : cotensor.{u}.PullbackObjObj i f) (d : ℕ) :
    MonoidalClosed.internalHom.PullbackObjObj i ((stalk d).map f) where
  pt := (stalk d).obj sq.pt
  fst := (stalk d).map sq.fst ≫ ((cotensorStalk d).app (op K)).app X
  snd := (stalk d).map sq.snd ≫ ((cotensorStalk d).app (op L)).app Y
  isPullback := (sq.isPullback.map (stalk d)).of_iso (Iso.refl _)
    (asIso (((cotensorStalk d).app (op K)).app X)) (asIso (((cotensorStalk d).app (op L)).app Y))
    (asIso (((cotensorStalk d).app (op K)).app Y)) (Category.id_comp _).symm
    (Category.id_comp _).symm (((cotensorStalk d).app (op K)).naturality f)
    (stalk_map_cotensor_map d i Y)

/-- On the stalks the morphism `X^L → X^K ×_{Y^K} Y^L` is the corresponding map
`(X_d)^L → (X_d)^K ×_{(Y_d)^K} (Y_d)^L` of simplicial sets. -/
theorem stalk_map_pullbackObjObj_π [K.Finite] [L.Finite] (sq : cotensor.{u}.PullbackObjObj i f)
    (d : ℕ) : (stalk d).map sq.π =
      ((cotensorStalk d).app (op L)).app X ≫ (stalkPullbackObjObj sq d).π := by
  refine (stalkPullbackObjObj sq d).hom_ext ?_ ?_
  · rw [Category.assoc, (stalkPullbackObjObj sq d).π_fst]
    refine Eq.trans ?_ (stalk_map_cotensor_map d i X)
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
    exact ((stalk d).map_comp _ _).symm.trans (congrArg _ sq.π_fst)
  · rw [Category.assoc, (stalkPullbackObjObj sq d).π_snd]
    refine Eq.trans ?_ (((cotensorStalk d).app (op L)).naturality f)
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
    exact ((stalk d).map_comp _ _).symm.trans (congrArg _ sq.π_snd)

/-- Let `i : K → L` be a monomorphism of simplicial sets, where `L` is finite, and let `f : X → Y`
be a local fibration of simplicial sheaves. Then the morphism `X^L → X^K ×_{Y^K} Y^L` is a local
fibration. Here `K` is also finite, because it is isomorphic to a subcomplex of `L`. -/
theorem isLocalFibration_pullbackObjObj_π [Mono i] [L.Finite]
    (sq : cotensor.{u}.PullbackObjObj i f) (hf : IsLocalFibration f) : IsLocalFibration sq.π := by
  intro d
  have := hf d
  have : K.Finite := SSet.finite_of_mono i
  exact fibration_of_isIso_comm (((cotensorStalk d).app (op L)).app X) (𝟙 _)
    ((Category.comp_id _).trans (stalk_map_pullbackObjObj_π sq d))
    (SSet.fibration_pullbackObjObjπ (stalkPullbackObjObj sq d))

/-- If `X → Y` is a local fibration and `K` is a finite simplicial set, then `X^K → Y^K` is a local
fibration. -/
theorem IsLocalFibration.cotensor (hf : IsLocalFibration f) (K : SSet.{u}) [K.Finite] :
    IsLocalFibration ((cotensor.obj (op K)).map f) := by
  intro d
  have := hf d
  exact fibration_of_isIso_comm (((cotensorStalk d).app (op K)).app X)
    (((cotensorStalk d).app (op K)).app Y) (((cotensorStalk d).app (op K)).naturality f)
    (inferInstanceAs (Fibration ((ihom K).map ((stalk d).map f))))

/-- If `X` is locally Kan and `K` is a finite simplicial set, then `X^K` is locally Kan. -/
theorem IsLocallyKan.cotensor (hX : IsLocallyKan X) (K : SSet.{u}) [K.Finite] :
    IsLocallyKan ((cotensor.obj (op K)).obj X) := by
  intro d
  have := hX d
  have h : SSet.KanComplex ((ihom K).obj ((stalk d).obj X)) := inferInstance
  exact isFibrant_of_fibration (hY := h) (((cotensorStalk d).app (op K)).app X)

/-- If `X` is locally Kan and `i : K → L` is a monomorphism to a finite simplicial set, then the
restriction `X^L → X^K` is a local fibration. -/
theorem IsLocallyKan.isLocalFibration_cotensor_map (hX : IsLocallyKan X) (i : K ⟶ L) [Mono i]
    [L.Finite] : IsLocalFibration ((SimplicialSheaf.cotensor.map i.op).app X) := by
  intro d
  have := hX d
  have : K.Finite := SSet.finite_of_mono i
  exact fibration_of_isIso_comm (((cotensorStalk d).app (op L)).app X)
    (((cotensorStalk d).app (op K)).app X) (stalk_map_cotensor_map d i X)
    (inferInstanceAs (Fibration ((MonoidalClosed.pre i).app ((stalk d).obj X))))

end Cotensors

end GlobalResolutions.SimplicialSheaf
