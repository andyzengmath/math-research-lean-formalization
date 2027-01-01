module

public import GlobalResolutions.DGCategory
public import GlobalResolutions.ModuleSheafification

/-!
# Presheaves of dg categories and their Hom-sheafification

Let `X` be a topological space and `C` a set. A presheaf of dg categories on `X` with the objects
`C` consists of a dg category with the objects `C` for each open subset `O` of `X`, and of
restrictions of the morphisms to smaller open subsets, which are functorial and compatible with the
differential, with the composition and with the identities. For two objects `A` and `B` we obtain a
complex of presheaves of modules `O ↦ Hom_O(A, B)` on `X`. Sheafify it in each degree and take the
global sections. These complexes are the complexes of morphisms of a dg category with the objects
`C`, the Hom-sheafification. Composition and differential are defined for local representatives, and
the axioms of a dg category hold because they hold for local representatives.

A morphism of presheaves of dg categories is a family of dg functors over the open subsets with the
same map on objects which commute with the restrictions. It induces a dg functor of the
Hom-sheafifications. A homotopy between two such morphisms consists of closed isomorphisms over `X`
and of maps of degree `-1` on the complexes of morphisms over all open subsets, which commute with
the restrictions. It induces a homotopy of the dg functors. So a morphism with an inverse up to
homotopies induces a quasi-equivalence of the Hom-sheafifications. Before the sheafification it
induces chain homotopy equivalences of the complexes of presheaves `O ↦ Hom_O(A, B)`.

## Main definitions

* `DGPresheaf`: presheaves of dg categories with a fixed set of objects. `DGPresheaf.At` is the dg
  category over an open subset, and `DGPresheaf.hom` is the complex of presheaves `O ↦ Hom_O(A, B)`.
* `DGPresheaf.Sheafified`: the Hom-sheafification.
* `DGPresheaf.toSheafified`: the dg functor from the dg category over `X` to the Hom-sheafification.
* `DGPresheaf.glue`: the morphism of the Hom-sheafification which is given by morphisms over the
  subsets of an open cover which agree locally on the intersections.
* `DGPresheaf.Hom`, `DGPresheaf.Hom.sheafified`: morphisms and the induced dg functors.
* `DGPresheaf.Homotopy`, `DGPresheaf.Homotopy.sheafified`: homotopies and the induced homotopies.
* `DGPresheaf.conjugation`: the isomorphism `ξ ↦ v⁻¹ ∘ ξ ∘ u` of complexes of presheaves for closed
  isomorphisms `u` and `v` over `X`.

## Main results

* `DGPresheaf.homComplexIso`: the complexes of morphisms of the Hom-sheafification are the complexes
  of the global sections of the sheafification `presheafToSheaf` of Mathlib.
* `DGPresheaf.exists_glue`, `DGPresheaf.glue_eq_glue_iff`: every morphism of the Hom-sheafification
  is given by local data, and two families of local data define the same morphism if and only if
  they agree locally. Differential and composition are described by `DGPresheaf.d_glue` and
  `DGPresheaf.comp_glue`.
* `DGPresheaf.Hom.sheafified_id`, `DGPresheaf.Hom.sheafified_comp`: functoriality.
* `DGPresheaf.Hom.isQuasiEquivalence_sheafified`, `DGPresheaf.Hom.homotopyEquivalences_sheafified`:
  a morphism with an inverse up to homotopies induces a quasi-equivalence, and chain homotopy
  equivalences on the complexes of morphisms.
* `DGPresheaf.Hom.homotopyEquivalences_homMap`: it induces chain homotopy equivalences of the
  complexes of presheaves.
-/

@[expose] public section

open CategoryTheory HomologicalComplex Opposite TopologicalSpace

noncomputable section

namespace GlobalResolutions

open DGCategory ModulePresheaf

universe w u v u₁ u₂ u₃

/-! ### Presheaves of dg categories -/

/-- A presheaf of dg categories on the topological space `X` with the fixed set of objects `C`. It
consists of a dg category with the objects `C` for each open subset `O` of `X`, and of restriction
maps on the complexes of morphisms which are functorial in `O` and compatible with the composition
and with the identities. -/
structure DGPresheaf (k : Type w) [CommRing k] (X : Type u) [TopologicalSpace X] (C : Type u₁) where
  /-- The dg category over the open subset `O`. -/
  cat (O : Opens X) : DGCategory.{v} k C
  /-- The restriction of the morphisms over `O` to a smaller open subset `O'`. It is a chain
  map. -/
  res {O O' : Opens X} (h : O' ≤ O) (A B : C) : (cat O).homComplex A B ⟶ (cat O').homComplex A B
  /-- The restriction from `O` to `O` is the identity. -/
  res_self {O : Opens X} (h : O ≤ O) (A B : C) : res h A B = 𝟙 _
  /-- The restrictions are transitive. -/
  res_res {O O' O'' : Opens X} (h : O' ≤ O) (h' : O'' ≤ O') (A B : C) :
    res h A B ≫ res h' A B = res (h'.trans h) A B
  /-- The restrictions preserve the identity morphisms. -/
  res_one {O O' : Opens X} (h : O' ≤ O) (A : C) :
    (res h A A).f 0 ((cat O).one A) = (cat O').one A
  /-- The restrictions are compatible with the composition. -/
  res_comp {O O' : Opens X} (h : O' ≤ O) {A B E : C} {m n l : ℤ} (hl : m + n = l)
    (β : ((cat O).homComplex B E).X m) (α : ((cat O).homComplex A B).X n) :
    (res h A E).f l ((cat O).comp hl β α) =
      (cat O').comp hl ((res h B E).f m β) ((res h A B).f n α)

namespace DGPresheaf

variable {k : Type w} [CommRing k] {X : Type u} [TopologicalSpace X] {C : Type u₁} {D : Type u₂}
  {E : Type u₃}

section Basic

variable (P : DGPresheaf.{w, u, v} k X C)

/-- The objects of a presheaf of dg categories, as the objects of the dg category over the open
subset `O`. -/
@[nolint unusedArguments]
def At (_ : DGPresheaf.{w, u, v} k X C) (_ : Opens X) : Type u₁ := C

/-- The dg category over the open subset `O`. -/
instance (O : Opens X) : DGCategory.{v} k (P.At O) := P.cat O

/-- The restriction to a smaller open subset as a dg functor. It is the identity on objects. -/
def resFunctor {O O' : Opens X} (h : O' ≤ O) : DGFunctor k (P.At O) (P.At O') where
  obj A := A
  map := P.res h
  map_one := P.res_one h
  map_comp hl := P.res_comp h hl

/-- The complex of presheaves of modules `O ↦ Hom_O(A, B)`. -/
def hom (A B : C) : CochainComplex (ModulePresheaf.{w, u, v} X k) ℤ where
  X m :=
    { obj := fun O => ((P.cat O.unop).homComplex A B).X m
      map := fun i => (P.res i.unop.le A B).f m
      map_id := fun O => congrArg (fun f => f.f m) (P.res_self (le_refl O.unop) A B)
      map_comp := fun i j => congrArg (fun f => f.f m) (P.res_res i.unop.le j.unop.le A B).symm }
  d m n :=
    { app := fun O => ((P.cat O.unop).homComplex A B).d m n
      naturality := fun _ _ i => (P.res i.unop.le A B).comm m n }
  shape m n hmn := by
    ext O : 2
    exact ((P.cat O.unop).homComplex A B).shape m n hmn
  d_comp_d' l m n _ _ := by
    ext O : 2
    exact ((P.cat O.unop).homComplex A B).d_comp_d l m n

/-- The composition as a bilinear map of presheaves. -/
def compBilinear {A B E : C} {m n l : ℤ} (h : m + n = l) :
    Bilinear ((P.hom B E).X m) ((P.hom A B).X n) ((P.hom A E).X l) where
  app O := (P.cat O).comp h
  res_app h' β α := P.res_comp h' h β α

end Basic

/-! ### The sheafified dg category -/

section Sheafified

variable (P : DGPresheaf.{w, u, v} k X C)

/-- The set of objects of the sheafified dg category of a presheaf of dg categories. It is the
set of objects of the presheaf. -/
@[nolint unusedArguments]
def Sheafified (_ : DGPresheaf.{w, u, v} k X C) : Type u₁ := C

/-- **The Hom-sheafification of a presheaf of dg categories.** The complexes of morphisms are the
complexes of the global sections of the sheafifications of the presheaves `O ↦ Hom_O(A, B)^m`, and
the composition is induced by the compositions over the open subsets. -/
instance : DGCategory.{max u v} k P.Sheafified where
  homComplex A B := ((sheafifiedSectionsFunctor.{w, u, v} X k).mapHomologicalComplex
    (ComplexShape.up ℤ)).obj (P.hom A B)
  comp h := (P.compBilinear h).sheafified
  one A := ((P.hom A A).X 0).toSheafifiedSections ((P.cat ⊤).one A)
  assoc γ β α := Bilinear.sheafified_assoc (fun O γ β α => (P.cat O).assoc γ β α) γ β α
  one_comp {_ B n} α := Bilinear.sheafified_left_unit (b := P.compBilinear (zero_add n))
    (fun O α => (congrArg (fun e => (P.cat O).comp (zero_add n) e α)
      (P.res_one le_top B)).trans ((P.cat O).one_comp α)) α
  comp_one {A _ n} α := Bilinear.sheafified_right_unit (b := P.compBilinear (add_zero n))
    (fun O α => (congrArg (fun e => (P.cat O).comp (add_zero n) α e)
      (P.res_one le_top A)).trans ((P.cat O).comp_one α)) α
  leibniz β α := Bilinear.sheafified_leibniz (fun O β α => (P.cat O).leibniz β α) β α

/-- The complex of morphisms of the Hom-sheafification, with the definitions written out. -/
theorem homComplex_sheafified (A B : C) : homComplex (C := P.Sheafified) k A B =
    ((sheafifiedSectionsFunctor.{w, u, v} X k).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj (P.hom A B) := rfl

/-- The image of a morphism over `X` in the sheafified dg category. -/
def ofTop (A B : C) (m : ℤ) : ((P.cat ⊤).homComplex A B).X m →ₗ[k]
    (homComplex (C := P.Sheafified) k A B).X m :=
  ((P.hom A B).X m).toSheafifiedSections

theorem ofTop_d (A B : C) (m n : ℤ) (α : ((P.cat ⊤).homComplex A B).X m) :
    (homComplex (C := P.Sheafified) k A B).d m n (P.ofTop A B m α) =
      P.ofTop A B n (((P.cat ⊤).homComplex A B).d m n α) := rfl

theorem ofTop_one (A : C) :
    P.ofTop A A 0 ((P.cat ⊤).one A) = one (C := P.Sheafified) k A := rfl

theorem ofTop_comp {A B E : C} {m n l : ℤ} (h : m + n = l)
    (β : ((P.cat ⊤).homComplex B E).X m) (α : ((P.cat ⊤).homComplex A B).X n) :
    P.ofTop A E l ((P.cat ⊤).comp h β α) =
      comp (C := P.Sheafified) h (P.ofTop B E m β) (P.ofTop A B n α) :=
  (Bilinear.sheafified_toSheafifiedSections (P.compBilinear h) β α).symm

/-- A closed isomorphism over `X` gives a closed isomorphism of the sheafified dg category. -/
def closedIso {A B : C} (e : ClosedIso k (C := P.At ⊤) A B) :
    ClosedIso k (C := P.Sheafified) A B where
  hom := P.ofTop A B 0 e.hom
  inv := P.ofTop B A 0 e.inv
  d_hom := (P.ofTop_d A B 0 1 e.hom).trans ((congrArg _ e.d_hom).trans (map_zero _))
  d_inv := (P.ofTop_d B A 0 1 e.inv).trans ((congrArg _ e.d_inv).trans (map_zero _))
  inv_comp_hom := (P.ofTop_comp (add_zero 0) e.inv e.hom).symm.trans
    (congrArg (P.ofTop A A 0) e.inv_comp_hom)
  hom_comp_inv := (P.ofTop_comp (add_zero 0) e.hom e.inv).symm.trans
    (congrArg (P.ofTop B B 0) e.hom_comp_inv)

end Sheafified

/-- The dg functor from the dg category over the open subset `X` to the sheafified dg category. It
is the identity on objects, and it maps a morphism to the family of its germs. Here the modules of
morphisms live in a universe which contains the universe of `X`. -/
def toSheafified (P : DGPresheaf.{w, u, max u v} k X C) :
    DGFunctor.{max u v} k (P.At ⊤) P.Sheafified where
  obj A := A
  map A B :=
    { f := fun m => ModuleCat.ofHom (P.ofTop A B m)
      comm' := fun _ _ _ => rfl }
  map_one _ := rfl
  map_comp h β α := P.ofTop_comp h β α

/-- **The complexes of morphisms of the Hom-sheafification.** They are obtained from the complexes
of presheaves `O ↦ Hom_O(A, B)` by Mathlib's sheafification `presheafToSheaf` in each degree,
followed by the global sections. Here the modules of morphisms live in a universe which contains the
universe of `X`. -/
def homComplexIso (P : DGPresheaf.{w, u, max u v} k X C) (A B : C) :
    homComplex (C := P.Sheafified) k A B ≅
      ((presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{max u v} k) ⋙
        sheafToPresheaf _ _ ⋙ (evaluation _ _).obj (op ⊤)).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj (P.hom A B) :=
  (sheafifiedComplexIso.{w, u, v} X k (ComplexShape.up ℤ)).app (P.hom A B)

/-! ### Local data for the morphisms of the Hom-sheafification -/

section LocalData

variable (P : DGPresheaf.{w, u, v} k X C) {A B E : C} {m n l : ℤ}

/-- Two morphisms `α` over `O` and `β` over `O'` of the same degree agree locally if every point of
`O ∩ O'` has an open neighbourhood `W ⊆ O ∩ O'` such that the restrictions of `α` and `β` to `W` are
equal. -/
def AgreeLocally {O O' : Opens X} (α : ((P.cat O).homComplex A B).X m)
    (β : ((P.cat O').homComplex A B).X m) : Prop :=
  ∀ x ∈ O ⊓ O', ∃ (W : Opens X) (_ : x ∈ W) (h : W ≤ O) (h' : W ≤ O'),
    (P.res h A B).f m α = (P.res h' A B).f m β

variable {P}

/-- The differential preserves local agreement. -/
theorem AgreeLocally.d {O O' : Opens X} {α : ((P.cat O).homComplex A B).X m}
    {β : ((P.cat O').homComplex A B).X m} (h : P.AgreeLocally α β) (n : ℤ) :
    P.AgreeLocally (((P.cat O).homComplex A B).d m n α) (((P.cat O').homComplex A B).d m n β) :=
  ModulePresheaf.AgreeLocally.map (F := (P.hom A B).X m) h ((P.hom A B).d m n)

/-- The composition preserves local agreement. -/
theorem AgreeLocally.comp {O O' : Opens X} {β : ((P.cat O).homComplex B E).X m}
    {β' : ((P.cat O').homComplex B E).X m} {α : ((P.cat O).homComplex A B).X n}
    {α' : ((P.cat O').homComplex A B).X n} (h : P.AgreeLocally β β') (h' : P.AgreeLocally α α')
    (hl : m + n = l) : P.AgreeLocally ((P.cat O).comp hl β α) ((P.cat O').comp hl β' α') :=
  ModulePresheaf.AgreeLocally.bilinear (F := (P.hom B E).X m) (G := (P.hom A B).X n) h h'
    (P.compBilinear hl)

variable (P) {ι : Type*} (O : ι → Opens X) (hO : IsOpenCover O)

/-- Let `(O_i)` be an open cover of `X`. Morphisms `α_i : A → B` of degree `m` over `O_i` which
agree locally on the intersections `O_i ∩ O_j` define a morphism of degree `m` of the
Hom-sheafification. -/
def glue (α : ∀ i, ((P.cat (O i)).homComplex A B).X m) (hα : ∀ i j, P.AgreeLocally (α i) (α j)) :
    (homComplex (C := P.Sheafified) k A B).X m :=
  ((P.hom A B).X m).glue O hO α hα

/-- Every morphism of the Hom-sheafification is given by an open cover `(O_i)` of `X` and by
morphisms over the subsets `O_i` which agree locally on the intersections. -/
theorem exists_glue (α : (homComplex (C := P.Sheafified) k A B).X m) :
    ∃ (O : X → Opens X) (hO : IsOpenCover O) (α' : ∀ i, ((P.cat (O i)).homComplex A B).X m)
      (hα' : ∀ i j, P.AgreeLocally (α' i) (α' j)), P.glue O hO α' hα' = α :=
  ModulePresheaf.exists_glue (F := (P.hom A B).X m) α

variable {P} {O} {ι' : Type*} {O' : ι' → Opens X}

/-- Two families of local data define the same morphism of the Hom-sheafification if and only if
they agree locally. -/
theorem glue_eq_glue_iff (hO : IsOpenCover O) (hO' : IsOpenCover O')
    {α : ∀ i, ((P.cat (O i)).homComplex A B).X m} {α' : ∀ i, ((P.cat (O' i)).homComplex A B).X m}
    (hα : ∀ i j, P.AgreeLocally (α i) (α j)) (hα' : ∀ i j, P.AgreeLocally (α' i) (α' j)) :
    P.glue O hO α hα = P.glue O' hO' α' hα' ↔ ∀ i j, P.AgreeLocally (α i) (α' j) :=
  ModulePresheaf.glue_eq_glue_iff (F := (P.hom A B).X m) hO hO' hα hα'

/-- The differential of the Hom-sheafification in terms of local data. -/
theorem d_glue {α : ∀ i, ((P.cat (O i)).homComplex A B).X m}
    (hα : ∀ i j, P.AgreeLocally (α i) (α j)) (n : ℤ) :
    (homComplex (C := P.Sheafified) k A B).d m n (P.glue O hO α hα) =
      P.glue O hO (fun i => ((P.cat (O i)).homComplex A B).d m n (α i)) fun i j => (hα i j).d n :=
  ModulePresheaf.sheafifiedMap_glue (F := (P.hom A B).X m) hO hα ((P.hom A B).d m n)

/-- The composition of the Hom-sheafification in terms of local data for the same open cover. -/
theorem comp_glue {β : ∀ i, ((P.cat (O i)).homComplex B E).X m}
    {α : ∀ i, ((P.cat (O i)).homComplex A B).X n} (hβ : ∀ i j, P.AgreeLocally (β i) (β j))
    (hα : ∀ i j, P.AgreeLocally (α i) (α j)) (hl : m + n = l) :
    DGCategory.comp (C := P.Sheafified) hl (P.glue O hO β hβ) (P.glue O hO α hα) =
      P.glue O hO (fun i => (P.cat (O i)).comp hl (β i) (α i))
        fun i j => (hβ i j).comp (hα i j) hl :=
  ModulePresheaf.Bilinear.sheafified_glue (F := (P.hom B E).X m) (G := (P.hom A B).X n) hO hβ
    (P.compBilinear hl) hα

/-- The restrictions of a morphism over `X` agree locally. -/
theorem agreeLocally_res (α : ((P.cat ⊤).homComplex A B).X m) (O O' : Opens X) :
    P.AgreeLocally ((P.res (le_top : O ≤ ⊤) A B).f m α) ((P.res (le_top : O' ≤ ⊤) A B).f m α) :=
  fun _ hx => ⟨O ⊓ O', hx, inf_le_left, inf_le_right,
    (((P.hom A B).X m).res_res le_top inf_le_left α).trans
      (((P.hom A B).X m).res_res le_top inf_le_right α).symm⟩

/-- The image of a morphism over `X` in the Hom-sheafification is given by its restrictions to the
open subsets of a cover. -/
theorem ofTop_eq_glue (α : ((P.cat ⊤).homComplex A B).X m) : P.ofTop A B m α =
    P.glue O hO (fun i => (P.res (le_top : O i ≤ ⊤) A B).f m α) fun i j =>
      agreeLocally_res α (O i) (O j) :=
  ModulePresheaf.toSheafifiedSections_eq_glue (F := (P.hom A B).X m) hO α

end LocalData

/-! ### Morphisms -/

/-- A morphism of presheaves of dg categories: a map of objects and, for every open subset `O`,
chain maps on the complexes of morphisms over `O` which are compatible with the identities, with the
composition and with the restrictions. So it is a family of dg functors between the dg categories
over the open subsets with the same map of objects, which commute with the restrictions. -/
structure Hom (P : DGPresheaf.{w, u, v} k X C) (Q : DGPresheaf.{w, u, v} k X D) where
  /-- The map of objects. -/
  obj : C → D
  /-- The chain map on the complex of the morphisms from `A` to `B` over `O`. -/
  map (O : Opens X) (A B : C) : (P.cat O).homComplex A B ⟶ (Q.cat O).homComplex (obj A) (obj B)
  /-- The identities are preserved. -/
  map_one (O : Opens X) (A : C) : (map O A A).f 0 ((P.cat O).one A) = (Q.cat O).one (obj A)
  /-- The composition is preserved. -/
  map_comp (O : Opens X) {A B E : C} {m n l : ℤ} (h : m + n = l)
    (β : ((P.cat O).homComplex B E).X m) (α : ((P.cat O).homComplex A B).X n) :
    (map O A E).f l ((P.cat O).comp h β α) =
      (Q.cat O).comp h ((map O B E).f m β) ((map O A B).f n α)
  /-- The maps commute with the restrictions. -/
  map_res {O O' : Opens X} (h : O' ≤ O) (A B : C) :
    P.res h A B ≫ map O' A B = map O A B ≫ Q.res h (obj A) (obj B)

namespace Hom

variable {P : DGPresheaf.{w, u, v} k X C} {Q : DGPresheaf.{w, u, v} k X D}
  {R : DGPresheaf.{w, u, v} k X E}

/-- The dg functor between the dg categories over the open subset `O`. -/
def functor (F : Hom P Q) (O : Opens X) : DGFunctor k (P.At O) (Q.At O) where
  obj := F.obj
  map := F.map O
  map_one := F.map_one O
  map_comp := F.map_comp O

/-- Two morphisms are equal if they agree on objects and on the homogeneous morphisms over all open
subsets. -/
theorem ext_of_heq {F G : Hom P Q} (h : ∀ A, F.obj A = G.obj A)
    (h' : ∀ O A B n (α : ((P.cat O).homComplex A B).X n),
      HEq ((F.map O A B).f n α) ((G.map O A B).f n α)) : F = G := by
  obtain ⟨obj, map, _, _, _⟩ := F
  obtain ⟨obj', map', _, _, _⟩ := G
  obtain rfl : obj = obj' := funext h
  obtain rfl : map = map' := by
    funext O A B
    ext n α
    exact eq_of_heq (h' O A B n α)
  rfl

variable (P) in
/-- The identity morphism. -/
@[simps] protected def id : Hom P P where
  obj A := A
  map _ _ _ := 𝟙 _
  map_one _ _ := rfl
  map_comp _ {_ _ _ _ _ _} _ _ _ := rfl
  map_res _ _ _ := rfl

/-- The composition `G ∘ F` of morphisms `F : P → Q` and `G : Q → R`. -/
@[simps] protected def comp (F : Hom P Q) (G : Hom Q R) : Hom P R where
  obj A := G.obj (F.obj A)
  map O A B := F.map O A B ≫ G.map O (F.obj A) (F.obj B)
  map_one O A := (congrArg _ (F.map_one O A)).trans (G.map_one O _)
  map_comp O {_ _ _ _ _ _} h β α := (congrArg _ (F.map_comp O h β α)).trans (G.map_comp O h _ _)
  map_res h A B := by
    rw [← Category.assoc, F.map_res, Category.assoc, G.map_res, Category.assoc]

/-- The morphism of complexes of presheaves which is given by a morphism of presheaves of dg
categories. -/
def homMap (F : Hom P Q) (A B : C) : P.hom A B ⟶ Q.hom (F.obj A) (F.obj B) where
  f m :=
    { app := fun O => (F.map O.unop A B).f m
      naturality := fun _ _ i => congrArg (fun f => f.f m) (F.map_res i.unop.le A B) }
  comm' m n _ := by
    ext O : 2
    exact (F.map O.unop A B).comm m n

/-- The dg functor of the sheafified dg categories which is given by a morphism of presheaves of dg
categories. -/
def sheafified (F : Hom P Q) : DGFunctor k P.Sheafified Q.Sheafified where
  obj A := F.obj A
  map A B := ((sheafifiedSectionsFunctor.{w, u, v} X k).mapHomologicalComplex
    (ComplexShape.up ℤ)).map (F.homMap A B)
  map_one A := congrArg (((Q.hom (F.obj A) (F.obj A)).X 0).toSheafifiedSections) (F.map_one ⊤ A)
  map_comp h β α := Bilinear.sheafifiedMap_sheafified (fun O β α => F.map_comp O h β α) β α

/-- A morphism of presheaves of dg categories preserves local agreement. -/
theorem agreeLocally_map (F : Hom P Q) {O O' : Opens X} {A B : C} {m : ℤ}
    {α : ((P.cat O).homComplex A B).X m} {β : ((P.cat O').homComplex A B).X m}
    (h : P.AgreeLocally α β) : Q.AgreeLocally ((F.map O A B).f m α) ((F.map O' A B).f m β) :=
  ModulePresheaf.AgreeLocally.map (F := (P.hom A B).X m) h ((F.homMap A B).f m)

/-- The induced dg functor in terms of local data. -/
theorem sheafified_map_glue (F : Hom P Q) {ι : Type*} {O : ι → Opens X} (hO : IsOpenCover O)
    {A B : C} {m : ℤ} {α : ∀ i, ((P.cat (O i)).homComplex A B).X m}
    (hα : ∀ i j, P.AgreeLocally (α i) (α j)) :
    (F.sheafified.map A B).f m (P.glue O hO α hα) =
      Q.glue O hO (fun i => (F.map (O i) A B).f m (α i)) fun i j => F.agreeLocally_map (hα i j) :=
  ModulePresheaf.sheafifiedMap_glue (F := (P.hom A B).X m) hO hα ((F.homMap A B).f m)

variable (P) in
/-- The identity induces the identity of the sheafified dg category. -/
theorem sheafified_id : (Hom.id P).sheafified = DGFunctor.id k P.Sheafified :=
  DGFunctor.ext_of_heq (fun _ => rfl) fun _ _ _ α =>
    heq_of_eq (LinearMap.congr_fun sheafifiedMap_id α)

/-- The composition of morphisms induces the composition of the dg functors. -/
theorem sheafified_comp (F : Hom P Q) (G : Hom Q R) :
    (F.comp G).sheafified = F.sheafified.comp G.sheafified :=
  DGFunctor.ext_of_heq (fun _ => rfl) fun A B n α =>
    heq_of_eq (LinearMap.congr_fun (sheafifiedMap_comp ((F.homMap A B).f n)
      ((G.homMap (F.obj A) (F.obj B)).f n)) α)

end Hom

/-- The dg functors from the dg categories over `X` to the sheafified dg categories are natural. -/
theorem toSheafified_comp_sheafified {P : DGPresheaf.{w, u, max u v} k X C}
    {Q : DGPresheaf.{w, u, max u v} k X D} (F : Hom P Q) :
    P.toSheafified.comp F.sheafified = (F.functor ⊤).comp Q.toSheafified := rfl

/-! ### Homotopies -/

/-- A homotopy from `F` to `G` for two morphisms `F, G : P → Q` of presheaves of dg categories. It
consists of closed isomorphisms `u_A : F(A) → G(A)` of degree zero over the open subset `X`, and of
maps `h` of degree `-1` on the complexes of morphisms over each open subset `O`, which commute with
the restrictions and satisfy `d h(α) + h(d α) = u_B|_O ∘ F(α) - G(α) ∘ u_A|_O` for the morphisms
`α : A → B` over `O`. As for `DGFunctor.Homotopy`, no condition on the values of `h` at compositions
is required. -/
structure Homotopy {P : DGPresheaf.{w, u, v} k X C} {Q : DGPresheaf.{w, u, v} k X D}
    (F G : Hom P Q) where
  /-- The closed isomorphism `u_A`, over the open subset `X`. -/
  iso (A : C) : ClosedIso k (C := Q.At ⊤) (F.obj A) (G.obj A)
  /-- The map `h` on the morphisms of degree `m` over `O`. -/
  hom (O : Opens X) (A B : C) {m n : ℤ} (h : n + 1 = m) :
    ((P.cat O).homComplex A B).X m →ₗ[k] ((Q.cat O).homComplex (F.obj A) (G.obj B)).X n
  /-- The maps `h` commute with the restrictions. -/
  hom_res {O O' : Opens X} (hO : O' ≤ O) (A B : C) {m n : ℤ} (h : n + 1 = m)
    (α : ((P.cat O).homComplex A B).X m) :
    hom O' A B h ((P.res hO A B).f m α) = (Q.res hO (F.obj A) (G.obj B)).f n (hom O A B h α)
  /-- The equation for `d h + h d` over `O`. -/
  comm (O : Opens X) (A B : C) {l m n : ℤ} (hl : l + 1 = m) (hn : m + 1 = n)
    (α : ((P.cat O).homComplex A B).X m) :
    ((Q.cat O).homComplex (F.obj A) (G.obj B)).d l m (hom O A B hl α) +
        hom O A B hn (((P.cat O).homComplex A B).d m n α) =
      (Q.cat O).comp (zero_add m) ((Q.res le_top (F.obj B) (G.obj B)).f 0 (iso B).hom)
          ((F.map O A B).f m α) -
        (Q.cat O).comp (add_zero m) ((G.map O A B).f m α)
          ((Q.res le_top (F.obj A) (G.obj A)).f 0 (iso A).hom)

namespace Homotopy

variable {P : DGPresheaf.{w, u, v} k X C} {Q : DGPresheaf.{w, u, v} k X D} {F G : Hom P Q}

/-- The maps `h` of a homotopy as a morphism of presheaves of modules. -/
def homMap (h : Homotopy F G) (A B : C) {m n : ℤ} (hm : n + 1 = m) :
    (P.hom A B).X m ⟶ (Q.hom (F.obj A) (G.obj B)).X n where
  app O := ModuleCat.ofHom (h.hom O.unop A B hm)
  naturality _ _ i := by
    ext α
    exact h.hom_res i.unop.le A B hm α

/-- The equation for `d h + h d` as an equation between morphisms of presheaves of modules. -/
theorem homMap_comm (h : Homotopy F G) (A B : C) {l m n : ℤ} (hl : l + 1 = m) (hn : m + 1 = n) :
    h.homMap A B hl ≫ (Q.hom (F.obj A) (G.obj B)).d l m + (P.hom A B).d m n ≫ h.homMap A B hn =
      (F.homMap A B).f m ≫ (Q.compBilinear (zero_add m)).left (h.iso B).hom -
        (G.homMap A B).f m ≫ (Q.compBilinear (add_zero m)).right (h.iso A).hom := by
  ext O α
  exact h.comm O.unop A B hl hn α

/-- **A homotopy of morphisms of presheaves of dg categories induces a homotopy of the dg functors
of the sheafified dg categories.** -/
def sheafified (h : Homotopy F G) : F.sheafified.Homotopy G.sheafified where
  iso A := Q.closedIso (h.iso A)
  hom A B _ _ hm := sheafifiedMap (h.homMap A B hm)
  comm A B l m n hl hn α := by
    have e := congrArg sheafifiedMap (h.homMap_comm A B hl hn)
    rw [sheafifiedMap_add, sheafifiedMap_comp, sheafifiedMap_comp, sheafifiedMap_sub,
      sheafifiedMap_comp, sheafifiedMap_comp] at e
    refine (LinearMap.congr_fun e α).trans ?_
    exact congrArg₂ (fun β γ => β - γ)
      (Bilinear.sheafifiedMap_left (Q.compBilinear (zero_add m)) (h.iso B).hom
        (sheafifiedMap ((F.homMap A B).f m) α))
      (Bilinear.sheafifiedMap_right (Q.compBilinear (add_zero m)) (h.iso A).hom
        (sheafifiedMap ((G.homMap A B).f m) α))

end Homotopy

/-! ### Chain homotopies of complexes of presheaves -/

section Conjugation

variable (P : DGPresheaf.{w, u, v} k X C) {A A' B B' : C}

/-- The restriction to the open subset `O` of a closed isomorphism over `X`. -/
def resIso (e : ClosedIso k (C := P.At ⊤) A B) (O : Opens X) : ClosedIso k (C := P.At O) A B :=
  e.map (P.resFunctor le_top)

/-- The conjugations with the restrictions of closed isomorphisms over `X` commute with the
restrictions of morphisms. -/
theorem res_conjugation (u : ClosedIso k (C := P.At ⊤) A A') (v : ClosedIso k (C := P.At ⊤) B B')
    {O O' : Opens X} (h : O' ≤ O) :
    P.res h A' B' ≫ ((P.resIso u O').conjugation (P.resIso v O')).hom =
      ((P.resIso u O).conjugation (P.resIso v O)).hom ≫ P.res h A B := by
  ext m ξ
  have hu : (P.res h A A').f 0 (P.resIso u O).hom = (P.resIso u O').hom :=
    congrArg (fun f => f.f 0 u.hom) (P.res_res le_top h A A')
  have hv : (P.res h B' B).f 0 (P.resIso v O).inv = (P.resIso v O').inv :=
    congrArg (fun f => f.f 0 v.inv) (P.res_res le_top h B' B)
  have e₁ := P.res_comp h (add_zero m) ξ (P.resIso u O).hom
  have e₂ := P.res_comp h (zero_add m) (P.resIso v O).inv
    ((P.cat O).comp (add_zero m) ξ (P.resIso u O).hom)
  exact (e₂.trans (congrArg₂ (fun a b => (P.cat O').comp (zero_add m) a b) hv (e₁.trans
    (congrArg (fun c => (P.cat O').comp (add_zero m) ((P.res h A' B').f m ξ) c) hu)))).symm

/-- Closed isomorphisms `u : A → A'` and `v : B → B'` over `X` give the isomorphism of complexes of
presheaves from `O ↦ Hom_O(A', B')` to `O ↦ Hom_O(A, B)` which maps `ξ` to `v⁻¹ ∘ ξ ∘ u`. -/
def conjugation (u : ClosedIso k (C := P.At ⊤) A A') (v : ClosedIso k (C := P.At ⊤) B B') :
    P.hom A' B' ≅ P.hom A B :=
  HomologicalComplex.Hom.isoOfComponents
    (fun m => NatIso.ofComponents (F := (P.hom A' B').X m) (G := (P.hom A B).X m)
      (fun O => (HomologicalComplex.eval _ _ m).mapIso
        ((P.resIso u O.unop).conjugation (P.resIso v O.unop)))
      fun i => congrArg (fun f => f.f m) (P.res_conjugation u v i.unop.le))
    fun m n _ => by
      ext O : 2
      exact ((P.resIso u O.unop).conjugation (P.resIso v O.unop)).hom.comm m n

end Conjugation

namespace Homotopy

variable {P : DGPresheaf.{w, u, v} k X C} {Q : DGPresheaf.{w, u, v} k X D} {F G : Hom P Q}

/-- The homotopy of the dg functors over an open subset `O`. -/
def functor (h : Homotopy F G) (O : Opens X) : (F.functor O).Homotopy (G.functor O) where
  iso A := Q.resIso (h.iso A) O
  hom := h.hom O
  comm := h.comm O

/-- On the complexes of presheaves `O ↦ Hom_O(A, B)` the morphism `F` is chain homotopic to `G`,
followed by the conjugation with the closed isomorphisms of a homotopy from `F` to `G`. -/
def toHomotopy (h : Homotopy F G) (A B : C) : _root_.Homotopy (F.homMap A B)
    (G.homMap A B ≫ (Q.conjugation (h.iso A) (h.iso B)).hom) := by
  refine _root_.Homotopy.equivSubZero.symm ?_
  have e : F.homMap A B - G.homMap A B ≫ (Q.conjugation (h.iso A) (h.iso B)).hom =
      _root_.Homotopy.nullHomotopicMap' fun i j (hij : (ComplexShape.up ℤ).Rel j i) =>
        h.homMap A B hij ≫ (Q.compBilinear (zero_add j)).left (h.iso B).inv := by
    ext m O α
    have hl : (ComplexShape.up ℤ).Rel (m - 1) m := sub_add_cancel m 1
    have hn : (ComplexShape.up ℤ).Rel m (m + 1) := rfl
    rw [_root_.Homotopy.nullHomotopicMap'_f hl hn]
    exact (h.functor O.unop).map_sub_conjugation A B hl hn α
  exact e ▸ _root_.Homotopy.nullHomotopy' _

/-- If the source of a homotopy induces chain homotopy equivalences on the complexes of presheaves
of morphisms, then so does the target. -/
theorem homotopyEquivalences_homMap (h : Homotopy F G) (A B : C)
    (hF : homotopyEquivalences (ModulePresheaf.{w, u, v} X k) (ComplexShape.up ℤ)
      (F.homMap A B)) :
    homotopyEquivalences (ModulePresheaf.{w, u, v} X k) (ComplexShape.up ℤ) (G.homMap A B) := by
  have hc := (HomotopyEquiv.ofIso (Q.conjugation (h.iso A) (h.iso B))).homotopyEquivalences_hom
  exact (homotopyEquivalences _ _).of_postcomp _ _ hc (hF.of_homotopy (h.toHomotopy A B))

end Homotopy

/-! ### Morphisms with an inverse up to homotopies -/

namespace Hom

variable {P : DGPresheaf.{w, u, v} k X C} {Q : DGPresheaf.{w, u, v} k X D} (F : Hom P Q)
  (G : Hom Q P)

/-- Let `F` and `G` be morphisms of presheaves of dg categories in opposite directions such that
both compositions are homotopic to the identities. Then `F` induces chain homotopy equivalences of
the complexes of presheaves of morphisms. Hence the same holds after applying an additive functor in
each degree, for example the sheafification. -/
theorem homotopyEquivalences_homMap (h : Homotopy (Hom.id P) (F.comp G))
    (h' : Homotopy (Hom.id Q) (G.comp F)) (A B : C) :
    homotopyEquivalences (ModulePresheaf.{w, u, v} X k) (ComplexShape.up ℤ) (F.homMap A B) :=
  (two_of_six (F.homMap A B) (G.homMap _ _) (F.homMap _ _)
    (h.homotopyEquivalences_homMap A B (HomotopyEquiv.refl _).homotopyEquivalences_hom)
    (h'.homotopyEquivalences_homMap _ _ (HomotopyEquiv.refl _).homotopyEquivalences_hom)).1

/-- A homotopy from the identity to a composition `G ∘ F` of morphisms of presheaves of dg
categories induces a homotopy from the identity to the composition of the induced dg functors. -/
def homotopyIdComp (h : Homotopy (Hom.id P) (F.comp G)) :
    (DGFunctor.id k P.Sheafified).Homotopy (F.sheafified.comp G.sheafified) := by
  have h' := h.sheafified
  rw [sheafified_id, sheafified_comp] at h'
  exact h'

/-- Let `F` and `G` be morphisms of presheaves of dg categories in opposite directions such that
both compositions are homotopic to the identities. Then `F` induces chain homotopy equivalences on
the complexes of morphisms of the Hom-sheafifications. This follows from
`homotopyEquivalences_homMap`, because the global sections of the sheafification form an additive
functor. -/
theorem homotopyEquivalences_sheafified (h : Homotopy (Hom.id P) (F.comp G))
    (h' : Homotopy (Hom.id Q) (G.comp F)) (A B : P.Sheafified) :
    homotopyEquivalences (ModuleCat.{max u v} k) (ComplexShape.up ℤ) (F.sheafified.map A B) :=
  (sheafifiedSectionsFunctor X k).homotopyEquivalences_mapHomologicalComplex_map _
    (F.homotopyEquivalences_homMap G h h' A B)

/-- Let `F` and `G` be morphisms of presheaves of dg categories in opposite directions such that
both compositions are homotopic to the identities. Then `F` induces a quasi-equivalence of the
Hom-sheafifications. -/
theorem isQuasiEquivalence_sheafified (h : Homotopy (Hom.id P) (F.comp G))
    (h' : Homotopy (Hom.id Q) (G.comp F)) : F.sheafified.IsQuasiEquivalence :=
  F.sheafified.isQuasiEquivalence_of_homotopies G.sheafified (F.homotopyIdComp G h)
    (G.homotopyIdComp F h')

end Hom

end DGPresheaf

end GlobalResolutions
