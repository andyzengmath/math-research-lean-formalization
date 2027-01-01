module

public import GlobalResolutions.HomologicalStrictMorphisms
public import HolFol.StrictLocalization

/-!
# The category of `L∞`-algebroids in homological degrees

Let `A` be a commutative algebra over `ℝ`, for example the algebra `C^∞(M)`. An `L∞`-algebroid over
`A` in the sense of Section 2 of the paper consists of modules `G i` over `A` for `i ≥ 0`, of
brackets `l_n` on the sum of these modules and of an anchor on `G 0`. An `∞`-morphism is a family of
Taylor maps `F_r` which satisfies the laws of `AlgebroidHomLaw`. In this file we define the category
of these objects and morphisms, and we compare it with the category of `L∞`-algebroids of the
package `HolFol`.

The composition of two families of Taylor maps is defined by the composition of their morphisms of
coalgebras. In arity one and two it is given by

`(F' F)_1(x) = F'_1(F_1 x)` and `(F' F)_2(x, y) = F'_1(F_2(x, y)) + F'_2(F_1 x, F_1 y)`.

An object of the category of `HolFol` is a dg module with brackets and anchors. It is called
connective if it is zero in the degrees `n ≥ 0`. The functor `HomologicalAlgebroid.toLInf` sends the
modules `G i` with the brackets and the anchor to the suspension of the complex of the modules
`G i`. We prove that this functor is fully faithful and that every connective object is isomorphic
to an object in its image. So the category of these objects with the `∞`-morphisms, which are
defined in Section 3.1 of the paper, is equivalent to the category of the connective
`L∞`-algebroids of `HolFol` (`HomologicalAlgebroid.connectiveEquivalence`).

The paper also uses the category with the same objects and with the strict morphisms of Section 2.
These are the `A`-linear chain maps over the derivations of `A` which preserve all brackets. They
are the same as the `∞`-morphisms whose Taylor maps with two or more inputs are zero. The functor of
the equivalence also gives an equivalence of this category with the category of the connective
`L∞`-algebroids of `HolFol` with strict morphisms (`StrictHomologicalAlgebroid.strictEquivalence`).

The modules `G i` do not need to be finitely generated or projective. The general definition in the
paper also allows modules in negative degrees. Here all objects are concentrated in the degrees
`i ≥ 0`.

## Main definitions

* `HomologicalAlgebroid A`: the `L∞`-algebroids over `A` in the sense of Section 2. They are the
  objects of a category, whose morphisms are the families of Taylor maps with the laws.
* `HomologicalAlgebroid.toLInf`: the functor to the category of `HolFol`.
* `HomologicalAlgebroid.ofConnective`: the modules, the brackets and the anchor of a connective
  object of the category of `HolFol`.
* `StrictHomologicalAlgebroid A`: the category with the same objects and with strict morphisms.

## Main results

* `algebroidHomLaw_id`, `AlgebroidHomLaw.comp`: the identity and the composition of families of
  Taylor maps satisfy the laws.
* `HomologicalAlgebroid.comp_apply_singleton`, `HomologicalAlgebroid.comp_apply_pair`: the
  composition in arity one and two.
* `HomologicalAlgebroid.toLInfFullyFaithful`: the functor is fully faithful.
* `HomologicalAlgebroid.isoOfEq`: two objects with the same operations and the same anchor are
  isomorphic.
* `HomologicalAlgebroid.connectiveEquivalence`: the equivalence with the connective objects.
* `StrictHomologicalAlgebroid.homEquiv`: the morphisms of the category with strict morphisms are the
  strict morphisms in the sense of Section 2. The composition is the composition of the linear maps
  (`StrictHomologicalAlgebroid.homEquiv_comp`).
* `StrictHomologicalAlgebroid.strictEquivalence`: the equivalence for strict morphisms.
-/

@[expose] public section

open CategoryTheory DirectSum HolFol
open GlobalResolutions.Kernel.Balanced
open scoped TensorProduct

noncomputable section

namespace GlobalResolutions.Kernel.CE

/-! ### The identity and the composition of families of Taylor maps -/

section Families

variable {A : Type*} [CommRing A] [Algebra ℝ A] {G G' G'' : ℕ → Type*}
  [∀ i, AddCommGroup (G i)] [∀ i, Module A (G i)] [∀ i, Module ℝ (G i)]
  [∀ i, IsScalarTower ℝ A (G i)] [∀ i, AddCommGroup (G' i)] [∀ i, Module A (G' i)]
  [∀ i, Module ℝ (G' i)] [∀ i, IsScalarTower ℝ A (G' i)] [∀ i, AddCommGroup (G'' i)]
  [∀ i, Module A (G'' i)] [∀ i, Module ℝ (G'' i)] [∀ i, IsScalarTower ℝ A (G'' i)]
  {l : List (⨁ i, G i) → ⨁ i, G i} {ρ : G 0 →ₗ[A] Derivation ℝ A A}
  {l' : List (⨁ i, G' i) → ⨁ i, G' i} {ρ' : G' 0 →ₗ[A] Derivation ℝ A A}
  {l'' : List (⨁ i, G'' i) → ⨁ i, G'' i} {ρ'' : G'' 0 →ₗ[A] Derivation ℝ A A}
  {h : AlgebroidLaw l ρ} {h' : AlgebroidLaw l' ρ'} {h'' : AlgebroidLaw l'' ρ''}
  {F : List (⨁ i, G i) → ⨁ i, G' i} {F' : List (⨁ i, G' i) → ⨁ i, G'' i}

/-- The Taylor maps of the identity of the words are an `∞`-morphism. -/
theorem algebroidHomLaw_id (h : AlgebroidLaw l ρ) :
    AlgebroidHomLaw h h (taylorMapsOf (LinearMap.id : Split ℝ G →ₗ[ℝ] Split ℝ G)) := by
  have h₁ := algebroidHomLaw_taylorMaps_sumAlgebroid (h := h) (h' := h) (LInfHom.id _)
  rwa [taylorMaps, homologicalMap_id] at h₁

/-- **The composition of two families of Taylor maps with the laws satisfies the laws.** The
composition is given by the composition of the morphisms of coalgebras. -/
theorem AlgebroidHomLaw.comp (hF' : AlgebroidHomLaw h' h'' F') (hF : AlgebroidHomLaw h h' F) :
    AlgebroidHomLaw h h'' (taylorMapsOf (hF'.coalgebraMap ∘ₗ hF.coalgebraMap)) := by
  have h₁ := algebroidHomLaw_taylorMaps_sumAlgebroid (hF'.sumHom.comp hF.sumHom)
  rwa [taylorMaps, homologicalMap_comp (sumPart A G) (sumModule_gr_eq_bot A G) (sumPart A G')
    (sumModule_gr_eq_bot A G'), hF.homologicalMap_sumHom, hF'.homologicalMap_sumHom] at h₁

/-- The morphism of coalgebras of the identity is the identity. -/
theorem algebroidHomLaw_id_coalgebraMap (h : AlgebroidLaw l ρ) :
    (algebroidHomLaw_id h).coalgebraMap = LinearMap.id :=
  ((algebroidHomLaw_id h).eq_coalgebraMap .id rfl).symm

/-- The morphism of coalgebras of a composition is the composition of the morphisms of
coalgebras. -/
theorem AlgebroidHomLaw.comp_coalgebraMap (hF' : AlgebroidHomLaw h' h'' F')
    (hF : AlgebroidHomLaw h h' F) :
    (hF'.comp hF).coalgebraMap = hF'.coalgebraMap ∘ₗ hF.coalgebraMap :=
  ((hF'.comp hF).eq_coalgebraMap (hF'.coalgebraMapLaw.comp hF.coalgebraMapLaw) rfl).symm

/-- The unary Taylor map of the identity of the words is the identity. -/
private theorem taylorMapsOf_id_singleton (h : AlgebroidLaw l ρ) (x : ⨁ i, G i) :
    taylorMapsOf (LinearMap.id : Split ℝ G →ₗ[ℝ] Split ℝ G) [x] = x := by
  have h₁ := taylorMaps_id_singleton (sumPart A G) (sumModule_gr_eq_bot A G)
    h.sumAlgebroid.toPreLInfAlgebroid x
  rwa [taylorMaps, homologicalMap_id] at h₁

/-- The other Taylor maps of the identity of the words are zero. -/
private theorem taylorMapsOf_id_of_length_ne_one (h : AlgebroidLaw l ρ) {w : List (⨁ i, G i)}
    (hw : w.length ≠ 1) : taylorMapsOf (LinearMap.id : Split ℝ G →ₗ[ℝ] Split ℝ G) w = 0 := by
  have h₁ := taylorMaps_id_of_length_ne_one (sumPart A G) (sumModule_gr_eq_bot A G)
    h.sumAlgebroid.toPreLInfAlgebroid hw
  rwa [taylorMaps, homologicalMap_id] at h₁

/-- The composition of a family of Taylor maps with the identity of the source. -/
theorem AlgebroidHomLaw.comp_id (hF : AlgebroidHomLaw h h' F) :
    taylorMapsOf (hF.coalgebraMap ∘ₗ (algebroidHomLaw_id h).coalgebraMap) = F := by
  rw [algebroidHomLaw_id_coalgebraMap h, LinearMap.comp_id, hF.taylorMapsOf_coalgebraMap]

/-- The composition of a family of Taylor maps with the identity of the target. -/
theorem AlgebroidHomLaw.id_comp (hF : AlgebroidHomLaw h h' F) :
    taylorMapsOf ((algebroidHomLaw_id h').coalgebraMap ∘ₗ hF.coalgebraMap) = F := by
  rw [algebroidHomLaw_id_coalgebraMap h', LinearMap.id_comp, hF.taylorMapsOf_coalgebraMap]

/-- The composition in arity one: `(F' F)_1(x) = F'_1(F_1 x)`. -/
theorem AlgebroidHomLaw.comp_singleton (hF' : AlgebroidHomLaw h' h'' F')
    (hF : AlgebroidHomLaw h h' F) (x : ⨁ i, G i) :
    taylorMapsOf (hF'.coalgebraMap ∘ₗ hF.coalgebraMap) [x] = F' [F [x]] := by
  have h₁ := taylorMaps_comp_singleton (sumPart A G) (sumModule_gr_eq_bot A G) (sumPart A G')
    (sumModule_gr_eq_bot A G') (sumPart A G'') (sumModule_gr_eq_bot A G'') hF'.sumHom hF.sumHom x
  rwa [hF.taylorMaps_sumHom, hF'.taylorMaps_sumHom, taylorMaps,
    homologicalMap_comp (sumPart A G) (sumModule_gr_eq_bot A G) (sumPart A G')
      (sumModule_gr_eq_bot A G'), hF.homologicalMap_sumHom, hF'.homologicalMap_sumHom] at h₁

/-- The composition in arity two: `(F' F)_2(x, y) = F'_1(F_2(x, y)) + F'_2(F_1 x, F_1 y)`. -/
theorem AlgebroidHomLaw.comp_pair (hF' : AlgebroidHomLaw h' h'' F')
    (hF : AlgebroidHomLaw h h' F) (x y : ⨁ i, G i) :
    taylorMapsOf (hF'.coalgebraMap ∘ₗ hF.coalgebraMap) [x, y] =
      F' [F [x, y]] + F' [F [x], F [y]] := by
  have h₁ := taylorMaps_comp_pair (sumPart A G) (sumModule_gr_eq_bot A G) (sumPart A G')
    (sumModule_gr_eq_bot A G') (sumPart A G'') (sumModule_gr_eq_bot A G'') hF'.sumHom hF.sumHom x y
  rwa [hF.taylorMaps_sumHom, hF'.taylorMaps_sumHom, taylorMaps,
    homologicalMap_comp (sumPart A G) (sumModule_gr_eq_bot A G) (sumPart A G')
      (sumModule_gr_eq_bot A G'), hF.homologicalMap_sumHom, hF'.homologicalMap_sumHom] at h₁

end Families

/-! ### The category with `∞`-morphisms -/

/-- **An `L∞`-algebroid over `A` in the sense of Section 2.** It consists of modules in the degrees
`i ≥ 0`, of brackets and of an anchor which satisfy the laws of `AlgebroidLaw`. The differential is
`∂ = -l_1`, and so it is not a part of the data. In the geometric case `A` is the algebra `C^∞(M)`,
and its derivations are the vector fields.

The algebra and the modules lie in the universe `Type`, because the category of `HolFol` has one
universe for the base field `ℝ`, the algebra and the modules. -/
structure HomologicalAlgebroid (A : Type) [CommRing A] [Algebra ℝ A] where
  /-- The module of the elements of degree `i`. -/
  part : ℕ → Type
  /-- The addition of the elements of degree `i`. -/
  [addCommGroup : ∀ i, AddCommGroup (part i)]
  /-- The multiplication with the elements of `A`. -/
  [module : ∀ i, Module A (part i)]
  /-- The multiplication with real numbers. -/
  [realModule : ∀ i, Module ℝ (part i)]
  /-- The multiplication with real numbers is the one which is given by the algebra `A`. -/
  [isScalarTower : ∀ i, IsScalarTower ℝ A (part i)]
  /-- The brackets. The value on a list of `n` elements is the value of `l_n`. -/
  bracket : List (⨁ i, part i) → ⨁ i, part i
  /-- The anchor. -/
  anchor : part 0 →ₗ[A] Derivation ℝ A A
  /-- The brackets and the anchor satisfy the laws. -/
  law : AlgebroidLaw bracket anchor

namespace HomologicalAlgebroid

attribute [instance] addCommGroup module realModule isScalarTower

variable {A : Type} [CommRing A] [Algebra ℝ A]

/-- **The category of the `L∞`-algebroids over `A` in the sense of Section 2 with the
`∞`-morphisms.** A morphism is a family of Taylor maps which satisfies the laws of
`AlgebroidHomLaw`. The composition is given by the composition of the morphisms of coalgebras. -/
instance : Category (HomologicalAlgebroid A) where
  Hom X Y := {F : List (⨁ i, X.part i) → ⨁ i, Y.part i // AlgebroidHomLaw X.law Y.law F}
  id X := ⟨_, algebroidHomLaw_id X.law⟩
  comp F F' := ⟨_, F'.2.comp F.2⟩
  id_comp F := Subtype.ext F.2.comp_id
  comp_id F := Subtype.ext F.2.id_comp
  assoc F F' F'' := Subtype.ext <| congrArg taylorMapsOf <|
    ((congrArg (F''.2.coalgebraMap ∘ₗ ·) (F'.2.comp_coalgebraMap F.2)).trans
      (LinearMap.comp_assoc _ _ _).symm).trans
        (congrArg (· ∘ₗ F.2.coalgebraMap) (F''.2.comp_coalgebraMap F'.2)).symm

/-- The unary Taylor map of the identity of an object is the identity. -/
theorem id_apply_singleton (X : HomologicalAlgebroid A) (x : ⨁ i, X.part i) :
    (𝟙 X : X ⟶ X).1 [x] = x := taylorMapsOf_id_singleton X.law x

/-- The other Taylor maps of the identity of an object are zero. -/
theorem id_apply_of_length_ne_one (X : HomologicalAlgebroid A) {w : List (⨁ i, X.part i)}
    (hw : w.length ≠ 1) : (𝟙 X : X ⟶ X).1 w = 0 := taylorMapsOf_id_of_length_ne_one X.law hw

/-- The unary Taylor map of a composition: `(F' F)_1(x) = F'_1(F_1 x)`. -/
theorem comp_apply_singleton {X Y Z : HomologicalAlgebroid A} (F : X ⟶ Y) (F' : Y ⟶ Z)
    (x : ⨁ i, X.part i) : (F ≫ F').1 [x] = F'.1 [F.1 [x]] := F'.2.comp_singleton F.2 x

/-- The binary Taylor map of a composition:
`(F' F)_2(x, y) = F'_1(F_2(x, y)) + F'_2(F_1 x, F_1 y)`. -/
theorem comp_apply_pair {X Y Z : HomologicalAlgebroid A} (F : X ⟶ Y) (F' : Y ⟶ Z)
    (x y : ⨁ i, X.part i) :
    (F ≫ F').1 [x, y] = F'.1 [F.1 [x, y]] + F'.1 [F.1 [x], F.1 [y]] :=
  F'.2.comp_pair F.2 x y

/-- The coalgebra map of the `∞`-morphism of `HolFol` for a morphism is the morphism of coalgebras
of the family of Taylor maps. -/
theorem homologicalMap_homEquiv_symm {X Y : HomologicalAlgebroid A} (F : X ⟶ Y) :
    homologicalMap X.law.part X.law.toLInfAlgebroidCat_gr_eq_bot Y.law.part
      Y.law.toLInfAlgebroidCat_gr_eq_bot ((X.law.homEquiv Y.law).symm F) = F.2.coalgebraMap :=
  F.2.homologicalMap_toLInfHom _ _ _ _ X.law.homologicalBrackets_toLInfAlgebroidCat
    X.law.partAnchor_toLInfAlgebroidCat Y.law.homologicalBrackets_toLInfAlgebroidCat
    Y.law.partAnchor_toLInfAlgebroidCat

/-- **The functor to the category of `L∞`-algebroids of `HolFol`.** An object is sent to the
suspension of the complex of its modules with the corresponding structure
(`AlgebroidLaw.toLInfAlgebroidCat`), and a family of Taylor maps is sent to the `∞`-morphism with
these Taylor maps. -/
def toLInf : HomologicalAlgebroid A ⥤ LInfAlgebroidCat (Cdga.ofComm ℝ A) where
  obj X := X.law.toLInfAlgebroidCat
  map {X Y} F := (X.law.homEquiv Y.law).symm F
  map_id X := (Equiv.symm_apply_eq _).2 <| Subtype.ext
    (congrArg taylorMapsOf (homologicalMap_id _ _ _)).symm
  map_comp {X Y Z} F F' := (Equiv.symm_apply_eq _).2 <| Subtype.ext <| by
    refine congrArg taylorMapsOf ?_
    refine Eq.trans ?_ (homologicalMap_comp X.law.part X.law.toLInfAlgebroidCat_gr_eq_bot
      Y.law.part Y.law.toLInfAlgebroidCat_gr_eq_bot Z.law.part
      Z.law.toLInfAlgebroidCat_gr_eq_bot _ _).symm
    rw [homologicalMap_homEquiv_symm, homologicalMap_homEquiv_symm]

/-- **The functor to the category of `HolFol` is fully faithful.** An `∞`-morphism of `HolFol`
between two objects in the image comes from its family of Taylor maps. -/
def toLInfFullyFaithful : (toLInf (A := A)).FullyFaithful where
  preimage {X Y} f := X.law.homEquiv Y.law f
  map_preimage {X Y} f := (X.law.homEquiv Y.law).symm_apply_apply f
  preimage_map {X Y} f := (X.law.homEquiv Y.law).apply_symm_apply f

instance : (toLInf (A := A)).Full := toLInfFullyFaithful.full

instance : (toLInf (A := A)).Faithful := toLInfFullyFaithful.faithful

/-- **Operations with an anchor determine an object of the category of `HolFol` up to isomorphism.**
Let `X` and `Y` be two objects which are zero in the degrees `n ≥ 0`, and whose parts of degree
`-(i + 1)` are identified with the same modules `G i`. If they have the same operations and the same
anchor in homological degrees, then the identity of the words of the modules `G i` gives an
isomorphism between them. -/
def isoOfEq {X Y : LInfAlgebroidCat (Cdga.ofComm ℝ A)} {G : ℕ → Type}
    [∀ i, AddCommGroup (G i)] [∀ i, Module A (G i)] [∀ i, Module ℝ (G i)]
    [∀ i, IsScalarTower ℝ A (G i)] {l : List (⨁ i, G i) → ⨁ i, G i}
    {ρ : G 0 →ₗ[A] Derivation ℝ A A} (h : AlgebroidLaw l ρ)
    (e : ∀ i : ℕ, G i ≃ₗ[A] X.dg.toGrModule.baseGr (-(i + 1)))
    (neg : ∀ n, 0 ≤ n → X.dg.gr n = ⊥)
    (e' : ∀ i : ℕ, G i ≃ₗ[A] Y.dg.toGrModule.baseGr (-(i + 1)))
    (neg' : ∀ n, 0 ≤ n → Y.dg.gr n = ⊥)
    (hs : homologicalBrackets e neg X.str = l) (hρ : partAnchor e X.str = ρ)
    (hs' : homologicalBrackets e' neg' Y.str = l) (hρ' : partAnchor e' Y.str = ρ) : X ≅ Y where
  hom := (algebroidHomLaw_id h).toLInfHom e neg e' neg' hs hρ hs' hρ'
  inv := (algebroidHomLaw_id h).toLInfHom e' neg' e neg hs' hρ' hs hρ
  hom_inv_id := taylorMaps_injective e neg e neg <| congrArg taylorMapsOf <| by
    refine (homologicalMap_comp e neg e' neg' e neg _ _).trans ?_
    rw [AlgebroidHomLaw.homologicalMap_toLInfHom, AlgebroidHomLaw.homologicalMap_toLInfHom,
      algebroidHomLaw_id_coalgebraMap h, LinearMap.comp_id]
    exact (homologicalMap_id e neg _).symm
  inv_hom_id := taylorMaps_injective e' neg' e' neg' <| congrArg taylorMapsOf <| by
    refine (homologicalMap_comp e' neg' e neg e' neg' _ _).trans ?_
    rw [AlgebroidHomLaw.homologicalMap_toLInfHom, AlgebroidHomLaw.homologicalMap_toLInfHom,
      algebroidHomLaw_id_coalgebraMap h, LinearMap.comp_id]
    exact (homologicalMap_id e' neg' _).symm

/-- The isomorphism between two objects with the same operations and the same anchor is strict. -/
theorem isStrict_isoOfEq_hom {X Y : LInfAlgebroidCat (Cdga.ofComm ℝ A)} {G : ℕ → Type}
    [∀ i, AddCommGroup (G i)] [∀ i, Module A (G i)] [∀ i, Module ℝ (G i)]
    [∀ i, IsScalarTower ℝ A (G i)] {l : List (⨁ i, G i) → ⨁ i, G i}
    {ρ : G 0 →ₗ[A] Derivation ℝ A A} (h : AlgebroidLaw l ρ)
    (e : ∀ i : ℕ, G i ≃ₗ[A] X.dg.toGrModule.baseGr (-(i + 1)))
    (neg : ∀ n, 0 ≤ n → X.dg.gr n = ⊥)
    (e' : ∀ i : ℕ, G i ≃ₗ[A] Y.dg.toGrModule.baseGr (-(i + 1)))
    (neg' : ∀ n, 0 ≤ n → Y.dg.gr n = ⊥)
    (hs : homologicalBrackets e neg X.str = l) (hρ : partAnchor e X.str = ρ)
    (hs' : homologicalBrackets e' neg' Y.str = l) (hρ' : partAnchor e' Y.str = ρ) :
    LInfAlgebroidCat.IsStrict (isoOfEq h e neg e' neg' hs hρ hs' hρ').hom :=
  LInfAlgebroidCat.isStrict_iff.2 <| (taylorMaps_strict_iff e neg e' neg' _).1 fun w hw =>
    (congrFun ((algebroidHomLaw_id h).taylorMaps_toLInfHom e neg e' neg' hs hρ hs' hρ') w).trans
      (taylorMapsOf_id_of_length_ne_one h (by omega))

/-- **The `L∞`-algebroid in homological degrees of a connective object.** Its module of degree `i`
is the part of degree `-(i + 1)` of the dg module, and its brackets and its anchor are the ones of
`homologicalBrackets` and `partAnchor`. -/
def ofConnective (X : LInfAlgebroidCat (Cdga.ofComm ℝ A)) (hX : X.IsConnective) :
    HomologicalAlgebroid A where
  part i := X.dg.toGrModule.baseGr (-(i + 1))
  bracket := homologicalBrackets (fun _ => .refl A _) hX X.str
  anchor := partAnchor (fun _ => .refl A _) X.str
  law := algebroidLaw_homologicalBrackets _ hX X.str

/-- Every connective object is isomorphic to the image of its `L∞`-algebroid in homological
degrees. -/
def toLInfObjOfConnectiveIso (X : LInfAlgebroidCat (Cdga.ofComm ℝ A)) (hX : X.IsConnective) :
    toLInf.obj (ofConnective X hX) ≅ X :=
  isoOfEq (ofConnective X hX).law (ofConnective X hX).law.part
    (ofConnective X hX).law.toLInfAlgebroidCat_gr_eq_bot (fun _ => .refl A _) hX
    (ofConnective X hX).law.homologicalBrackets_toLInfAlgebroidCat
    (ofConnective X hX).law.partAnchor_toLInfAlgebroidCat rfl rfl

/-- The isomorphism of a connective object with the image of its `L∞`-algebroid in homological
degrees and its inverse are strict. -/
theorem isStrict_toLInfObjOfConnectiveIso (X : LInfAlgebroidCat (Cdga.ofComm ℝ A))
    (hX : X.IsConnective) :
    LInfAlgebroidCat.IsStrict (toLInfObjOfConnectiveIso X hX).hom ∧
      LInfAlgebroidCat.IsStrict (toLInfObjOfConnectiveIso X hX).inv :=
  ⟨isStrict_isoOfEq_hom (ofConnective X hX).law (ofConnective X hX).law.part
      (ofConnective X hX).law.toLInfAlgebroidCat_gr_eq_bot (fun _ => .refl A _) hX
      (ofConnective X hX).law.homologicalBrackets_toLInfAlgebroidCat
      (ofConnective X hX).law.partAnchor_toLInfAlgebroidCat rfl rfl,
    isStrict_isoOfEq_hom (ofConnective X hX).law (fun _ => .refl A _) hX
      (ofConnective X hX).law.part (ofConnective X hX).law.toLInfAlgebroidCat_gr_eq_bot rfl rfl
      (ofConnective X hX).law.homologicalBrackets_toLInfAlgebroidCat
      (ofConnective X hX).law.partAnchor_toLInfAlgebroidCat⟩

/-- The functor `toLInf` as a functor to the category of the connective objects. -/
def toConnective : HomologicalAlgebroid A ⥤ ConnectiveAlgebroid ℝ A :=
  (isConnective ℝ A).lift toLInf fun X => X.law.toLInfAlgebroidCat_gr_eq_bot

instance : (toConnective (A := A)).EssSurj where
  mem_essImage X := ⟨ofConnective X.obj X.property,
    ⟨(isConnective ℝ A).isoMk (toLInfObjOfConnectiveIso X.obj X.property)⟩⟩

instance : (toConnective (A := A)).IsEquivalence where
  faithful := Functor.Faithful.of_comp_iso (G := (isConnective ℝ A).ι) (H := toLInf) (Iso.refl _)
  full := Functor.Full.of_comp_faithful_iso (G := (isConnective ℝ A).ι) (H := toLInf) (Iso.refl _)

/-- **The `L∞`-algebroids in the sense of Section 2 are the connective `L∞`-algebroids of
`HolFol`.** The category of modules in the degrees `i ≥ 0` with brackets, an anchor and families of
Taylor maps is equivalent to the category of the connective `L∞`-algebroids over `A` with the
`∞`-morphisms of `HolFol`. -/
def connectiveEquivalence : HomologicalAlgebroid A ≌ ConnectiveAlgebroid ℝ A :=
  toConnective.asEquivalence

/-! ### The category with strict morphisms -/

variable (A) in
/-- The class of the **strict morphisms** in the category `HomologicalAlgebroid A`. These are the
`∞`-morphisms whose Taylor maps with two or more inputs are zero. By `strictHomLawEquiv` they are
the same as the strict morphisms in the sense of Section 2. -/
def strictMorphisms : MorphismProperty (HomologicalAlgebroid A) :=
  fun X _ F => ∀ w : List (⨁ i, X.part i), 2 ≤ w.length → F.1 w = 0

/-- A morphism is strict if and only if its image under the functor to the category of `HolFol` is
strict in the sense of `HolFol`. -/
theorem isStrict_toLInf_map_iff {X Y : HomologicalAlgebroid A} (F : X ⟶ Y) :
    LInfAlgebroidCat.IsStrict (toLInf.map F) ↔ strictMorphisms A F := by
  refine (X.law.isStrict_iff Y.law _).trans ?_
  rw [show X.law.homEquiv Y.law (toLInf.map F) = F from Equiv.apply_symm_apply _ _]
  rfl

instance : (strictMorphisms A).IsMultiplicative where
  id_mem X := fun _ hw => X.id_apply_of_length_ne_one (by omega)
  comp_mem F F' hF hF' := (isStrict_toLInf_map_iff _).1 <|
    (congrArg LInfAlgebroidCat.IsStrict (toLInf.map_comp F F')).mpr
      (((isStrict_toLInf_map_iff F).2 hF).comp ((isStrict_toLInf_map_iff F').2 hF'))

end HomologicalAlgebroid

/-- **The category of the `L∞`-algebroids over `A` in the sense of Section 2 with strict
morphisms.** -/
abbrev StrictHomologicalAlgebroid (A : Type) [CommRing A] [Algebra ℝ A] :=
  WideSubcategory (HomologicalAlgebroid.strictMorphisms A)

namespace StrictHomologicalAlgebroid

variable {A : Type} [CommRing A] [Algebra ℝ A]

/-- **The morphisms of this category are the strict morphisms in the sense of Section 2.** They are
families of `A`-linear maps which preserve all brackets and which are compatible with the
anchors. -/
def homEquiv (X Y : StrictHomologicalAlgebroid A) :
    (X ⟶ Y) ≃ {f : ∀ i, X.obj.part i →ₗ[A] Y.obj.part i //
      StrictHomLaw X.obj.bracket X.obj.anchor Y.obj.bracket Y.obj.anchor f} where
  toFun F := (strictHomLawEquiv X.obj.law Y.obj.law).symm ⟨F.hom.1, F.hom.2, F.property⟩
  invFun f := ⟨⟨(strictHomLawEquiv X.obj.law Y.obj.law f).1,
    (strictHomLawEquiv X.obj.law Y.obj.law f).2.1⟩, (strictHomLawEquiv X.obj.law Y.obj.law f).2.2⟩
  left_inv F := by
    have h := congrArg Subtype.val ((strictHomLawEquiv X.obj.law Y.obj.law).apply_symm_apply
      ⟨F.hom.1, F.hom.2, F.property⟩)
    exact WideSubcategory.hom_ext _ (Subtype.ext h)
  right_inv f := (strictHomLawEquiv X.obj.law Y.obj.law).symm_apply_apply f

/-- The strict morphism of the identity consists of the identity maps. -/
theorem homEquiv_id (X : StrictHomologicalAlgebroid A) (i : ℕ) (x : X.obj.part i) :
    (homEquiv X X (𝟙 X)).1 i x = x :=
  (congrArg (fun y : ⨁ i, X.obj.part i => y i) (X.obj.id_apply_singleton _)).trans
    (DirectSum.of_eq_same _ _)

/-- **The composition of strict morphisms is the composition of the linear maps.** -/
theorem homEquiv_comp {X Y Z : StrictHomologicalAlgebroid A} (F : X ⟶ Y) (F' : Y ⟶ Z) (i : ℕ)
    (x : X.obj.part i) :
    (homEquiv X Z (F ≫ F')).1 i x = (homEquiv Y Z F').1 i ((homEquiv X Y F).1 i x) := by
  have h₁ : (F ≫ F').hom.1 [DirectSum.of X.obj.part i x] =
      F'.hom.1 [F.hom.1 [DirectSum.of X.obj.part i x]] :=
    HomologicalAlgebroid.comp_apply_singleton F.hom F'.hom _
  have h₂ : DirectSum.of Y.obj.part i (F.hom.1 [DirectSum.of X.obj.part i x] i) =
      F.hom.1 [DirectSum.of X.obj.part i x] :=
    (DirectSum.lmap_of F.hom.2.unaryPart i x).symm.trans (F.hom.2.lmap_unaryPart _)
  change (F ≫ F').hom.1 [DirectSum.of X.obj.part i x] i =
    F'.hom.1 [DirectSum.of Y.obj.part i (F.hom.1 [DirectSum.of X.obj.part i x] i)] i
  rw [h₁, h₂]

/-- The functor `HomologicalAlgebroid.toConnective` on the strict morphisms. -/
def toStrict : StrictHomologicalAlgebroid A ⥤ StrictAlgebroid ℝ A where
  obj X := ⟨HomologicalAlgebroid.toConnective.obj X.obj⟩
  map F := ⟨HomologicalAlgebroid.toConnective.map F.hom,
    (HomologicalAlgebroid.isStrict_toLInf_map_iff F.hom).2 F.property⟩
  map_id X := WideSubcategory.hom_ext _ (HomologicalAlgebroid.toConnective.map_id X.obj)
  map_comp F F' :=
    WideSubcategory.hom_ext _ (HomologicalAlgebroid.toConnective.map_comp F.hom F'.hom)

instance : (toStrict (A := A)).IsEquivalence where
  faithful := ⟨fun {_ _ _ _} h => WideSubcategory.hom_ext _ <|
    HomologicalAlgebroid.toConnective.map_injective (congrArg InducedWideCategory.Hom.hom h)⟩
  full := ⟨fun {_ _} F => by
    obtain ⟨F', hF'⟩ := HomologicalAlgebroid.toConnective.map_surjective F.hom
    exact ⟨⟨F', (HomologicalAlgebroid.isStrict_toLInf_map_iff F').1 <| by
      have h := F.property
      rw [← hF'] at h
      exact h⟩, WideSubcategory.hom_ext _ hF'⟩⟩
  essSurj := ⟨fun X => ⟨⟨HomologicalAlgebroid.ofConnective X.obj.obj X.obj.property⟩,
    ⟨WideSubcategory.isoMk ((isConnective ℝ A).isoMk
      (HomologicalAlgebroid.toLInfObjOfConnectiveIso X.obj.obj X.obj.property))
        (HomologicalAlgebroid.isStrict_toLInfObjOfConnectiveIso _ _).1
        (HomologicalAlgebroid.isStrict_toLInfObjOfConnectiveIso _ _).2⟩⟩⟩

/-- **The equivalence for strict morphisms.** The category of the `L∞`-algebroids in the sense of
Section 2 with strict morphisms is equivalent to the category of the connective `L∞`-algebroids of
`HolFol` with strict morphisms. -/
def strictEquivalence : StrictHomologicalAlgebroid A ≌ StrictAlgebroid ℝ A :=
  toStrict.asEquivalence

end StrictHomologicalAlgebroid

end GlobalResolutions.Kernel.CE
