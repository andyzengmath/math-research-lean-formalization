module

public import GlobalResolutions.EnrichedValues
public import GlobalResolutions.Resolutions

/-!
# Simplicial functors on vertices and on edges

Let `C` be a simplicial category. A morphism `f : A ⟶ B` is a vertex of the mapping space from `A`
to `B`, and it gives a degenerate simplex of this mapping space in each dimension, the image of the
vertex under the only operator from `[n]` to `[0]`. These degenerate simplices are compatible with
the simplicial operators, with the identities and with the compositions.

Let `G` be a simplicial functor from `C` to `D`, that is, a functor of categories which are enriched
in simplicial sets. On the vertices of the mapping spaces it gives a functor `C ⥤ D`, the underlying
functor of `G`. The maps of `G` on the mapping spaces send edges to edges. So a morphism which has
an inverse up to edges is sent to a morphism with this property.

The full subcategory of the objects of `C` with a property `P` is a simplicial category with the
mapping spaces of `C`. This is an instance of Mathlib for `P.FullSubcategory`. Here we describe the
inclusion as a simplicial functor, and we compare the operations of the two simplicial categories.
In particular a simplicial functor on `C` restricts to full subcategories, by the composition with
the inclusion.

## Main definitions

* `Coherent.degenerateAt`: the degenerate simplices of a mapping space at a morphism.
* `Coherent.underlying`: the underlying functor of a simplicial functor.
* `Coherent.mapEdge`: the image of an edge between two morphisms.
* `Coherent.fullInclusion`: the inclusion of a full subcategory as a simplicial functor.

## Main results

* `Coherent.map_app_degenerateAt`: a simplicial functor `G` sends the degenerate simplices at `f` to
  those at the image of `f` under the underlying functor.
* `Coherent.underlying_eq_forget`: under the equivalences `ForgetEnrichment.equiv` of Mathlib the
  underlying functor corresponds to the functor `EnrichedFunctor.forget`.
* `HasInverseEdges.underlying_map`: the underlying functor preserves the morphisms which have an
  inverse up to edges.
* `Coherent.underlying_comp`: the underlying functor of a composition is the composition of the
  underlying functors.
* `Coherent.underlying_fullInclusion`: the underlying functor of the inclusion of a full subcategory
  is the inclusion.
* `Coherent.hasInverseEdges_full`: a morphism of a full subcategory has an inverse up to edges if
  and only if it has one in the simplicial category.
-/

@[expose] public section

open CategoryTheory CategoryTheory.SimplicialCategory Opposite
open scoped Simplicial

noncomputable section

namespace GlobalResolutions.Coherent

universe v u w

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {A B D : C}

/-! ### Degenerate simplices -/

section Degenerate

variable {m n : SimplexCategoryᵒᵖ}

/-- The degenerate simplex of the mapping space from `A` to `B` at the morphism `f`, in the
dimension of `m`. It is the image of the vertex `f` under the operator to `[0]`. -/
def degenerateAt (f : A ⟶ B) (m : SimplexCategoryᵒᵖ) : (sHom A B).obj m :=
  (sHom A B).map (SimplexCategory.const m.unop ⦋0⦌ 0).op (homEquiv' A B f)

/-- The degenerate simplices at `f` are the values of the map from the unit object to the mapping
space which belongs to `f`. -/
theorem eHomEquiv_app (f : A ⟶ B) (m : SimplexCategoryᵒᵖ) :
    (eHomEquiv SSet f).app m PUnit.unit = degenerateAt f m :=
  (eHomEquiv SSet f).naturality_apply (SimplexCategory.const m.unop ⦋0⦌ 0).op PUnit.unit

/-- The simplicial operators send the degenerate simplices at `f` to each other. -/
theorem map_degenerateAt (θ : m ⟶ n) (f : A ⟶ B) :
    (sHom A B).map θ (degenerateAt f m) = degenerateAt f n := by
  rw [← eHomEquiv_app, ← eHomEquiv_app]
  exact ((eHomEquiv SSet f).naturality_apply θ PUnit.unit).symm

/-- In dimension zero the degenerate simplex at `f` is the vertex `f`. -/
theorem degenerateAt_zero (f : A ⟶ B) : degenerateAt f (op ⦋0⦌) = homEquiv' A B f :=
  (eHomEquiv_app f _).symm

/-- The degenerate simplex at `f` is the image of the vertex `f` under any operator to `[0]`. -/
theorem map_homEquiv' {n : ℕ} (θ : ⦋n⦌ ⟶ ⦋0⦌) (f : A ⟶ B) :
    (sHom A B).map θ.op (homEquiv' A B f) = degenerateAt f (op ⦋n⦌) := by
  rw [← degenerateAt_zero, map_degenerateAt]

/-- The degenerate simplices at the identity are the identity simplices. -/
theorem degenerateAt_id (A : C) (m : SimplexCategoryᵒᵖ) : degenerateAt (𝟙 A) m = unitAt A m := by
  rw [← eHomEquiv_app, eHomEquiv_id]
  rfl

/-- The degenerate simplex at a composition is the composition of the degenerate simplices. -/
theorem degenerateAt_comp (f : A ⟶ B) (g : B ⟶ D) (m : SimplexCategoryᵒᵖ) :
    degenerateAt (f ≫ g) m = compose (degenerateAt f m) (degenerateAt g m) := by
  rw [← eHomEquiv_app, ← eHomEquiv_app, ← eHomEquiv_app, eHomEquiv_comp]
  rfl

end Degenerate

/-! ### The underlying functor -/

section Underlying

variable {D : Type w} [Category.{v} D] [SimplicialCategory D] (G : EnrichedFunctor SSet.{v} C D)

/-- The underlying functor of a simplicial functor `G`. It sends a morphism `f` to the morphism
which belongs to the image of the vertex `f` under the map of `G` on the mapping spaces. Under the
equivalences `ForgetEnrichment.equiv` of Mathlib it corresponds to the functor
`EnrichedFunctor.forget`, see `underlying_eq_forget`. -/
def underlying : C ⥤ D where
  obj := G.obj
  map {A B} f := (homEquiv' _ _).symm ((G.map A B).app _ (homEquiv' A B f))
  map_id A := by
    rw [Equiv.symm_apply_eq, ← degenerateAt_zero, ← degenerateAt_zero, degenerateAt_id,
      degenerateAt_id]
    exact congr($(G.map_id A).app (op ⦋0⦌) PUnit.unit)
  map_comp {A B B'} f g := by
    rw [Equiv.symm_apply_eq, ← degenerateAt_zero, ← degenerateAt_zero, degenerateAt_comp,
      degenerateAt_comp, degenerateAt_zero, degenerateAt_zero, degenerateAt_zero, degenerateAt_zero,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact congr($(G.map_comp A B B').app (op ⦋0⦌) (homEquiv' A B f, homEquiv' B B' g))

/-- The comparison with Mathlib. The category `ForgetEnrichment SSet C` has the objects of `C`, and
its morphisms are the maps from the unit object to the mapping spaces of `C`. It is equivalent to
`C` by `ForgetEnrichment.equiv`. Under these equivalences for `C` and for `D` the underlying functor
of `G` corresponds to the functor `EnrichedFunctor.forget`. -/
theorem underlying_eq_forget : underlying G = ForgetEnrichment.equivInverse SSet.{v} C ⋙
    G.forget ⋙ ForgetEnrichment.equivFunctor SSet.{v} D :=
  Functor.hext (fun _ => rfl) fun A B f => heq_of_eq <| (Equiv.symm_apply_eq _).mpr
    (congrArg (sHom (G.obj A) (G.obj B)).unitHomEquiv
      ((eHomEquiv SSet).apply_symm_apply (eHomEquiv SSet f ≫ G.map A B))).symm

variable {G} {f g : A ⟶ B}

/-- The simplicial functor `G` sends the vertex `f` to the vertex of its image under the underlying
functor. -/
theorem homEquiv'_underlying_map (f : A ⟶ B) :
    homEquiv' _ _ ((underlying G).map f) = (G.map A B).app _ (homEquiv' A B f) :=
  Equiv.apply_symm_apply _ _

/-- The simplicial functor `G` sends the degenerate simplices at `f` to the degenerate simplices at
its image under the underlying functor. -/
theorem map_app_degenerateAt (f : A ⟶ B) (m : SimplexCategoryᵒᵖ) :
    (G.map A B).app m (degenerateAt f m) = degenerateAt ((underlying G).map f) m := by
  rw [degenerateAt, degenerateAt, homEquiv'_underlying_map]
  exact (G.map A B).naturality_apply _ _

/-- The image of an edge from `f` to `g` under a simplicial functor. -/
def mapEdge (e : SSet.Edge (homEquiv' A B f) (homEquiv' A B g)) :
    SSet.Edge (homEquiv' _ _ ((underlying G).map f)) (homEquiv' _ _ ((underlying G).map g)) :=
  .mk ((G.map A B).app _ e.edge)
    ((e.map (G.map A B)).src_eq.trans (homEquiv'_underlying_map f).symm)
    ((e.map (G.map A B)).tgt_eq.trans (homEquiv'_underlying_map g).symm)

theorem mapEdge_edge (e : SSet.Edge (homEquiv' A B f) (homEquiv' A B g)) :
    (mapEdge (G := G) e).edge = (G.map A B).app _ e.edge := rfl

/-- The underlying functor of a simplicial functor preserves the morphisms which have an inverse up
to edges. -/
theorem _root_.GlobalResolutions.HasInverseEdges.underlying_map (h : HasInverseEdges f) :
    HasInverseEdges ((underlying G).map f) := by
  obtain ⟨g, ⟨e⟩, ⟨e'⟩⟩ := h
  refine ⟨(underlying G).map g, ⟨?_⟩, ⟨?_⟩⟩
  · rw [← (underlying G).map_comp, ← (underlying G).map_id]
    exact mapEdge e
  · rw [← (underlying G).map_comp, ← (underlying G).map_id]
    exact mapEdge e'

/-- The underlying functor of a composition of simplicial functors is the composition of the
underlying functors. -/
theorem underlying_comp {L : Type*} [Category.{v} L] [SimplicialCategory L]
    (F : EnrichedFunctor SSet.{v} L C) (G : EnrichedFunctor SSet.{v} C D) :
    underlying (F.comp SSet G) = underlying F ⋙ underlying G :=
  Functor.hext (fun _ => rfl) fun X Y f => heq_of_eq <|
    congrArg (fun x => (homEquiv' _ _).symm ((G.map (F.obj X) (F.obj Y)).app _ x))
      (homEquiv'_underlying_map f).symm

end Underlying

/-! ### Full subcategories -/

section FullSubcategory

variable (P : ObjectProperty C)

/-- The inclusion of the full subcategory of the objects with the property `P`, as a simplicial
functor. It is the identity on the mapping spaces. -/
def fullInclusion : EnrichedFunctor SSet.{v} P.FullSubcategory C where
  obj X := X.obj
  map X Y := 𝟙 (sHom X.obj Y.obj)
  map_id _ := Category.comp_id _
  map_comp _ _ _ := SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl

variable {P} {X Y Z : P.FullSubcategory} {m : SimplexCategoryᵒᵖ}

/-- The mapping spaces of a full subcategory are those of the simplicial category. -/
theorem sHom_full : sHom X Y = sHom X.obj Y.obj := rfl

/-- The identity simplices of a full subcategory are those of the simplicial category. -/
theorem unitAt_full : unitAt X m = unitAt X.obj m := rfl

/-- The composition in a full subcategory is that of the simplicial category. -/
theorem compose_full (x : (sHom X Y).obj m) (y : (sHom Y Z).obj m) :
    compose x y = compose (A := X.obj) (B := Y.obj) (D := Z.obj) x y := rfl

/-- The vertex of a morphism of a full subcategory is its vertex in the simplicial category. -/
theorem homEquiv'_full (f : X ⟶ Y) : homEquiv' X Y f = homEquiv' X.obj Y.obj f.hom := rfl

/-- The degenerate simplices at a morphism of a full subcategory are those of the simplicial
category. -/
theorem degenerateAt_full (f : X ⟶ Y) : degenerateAt f m = degenerateAt f.hom m := rfl

variable (P) in
/-- The underlying functor of the inclusion of a full subcategory is the inclusion. -/
theorem underlying_fullInclusion : underlying (fullInclusion P) = P.ι :=
  Functor.hext (fun _ => rfl) fun X Y f =>
    heq_of_eq ((homEquiv' X.obj Y.obj).symm_apply_apply f.hom)

/-- A morphism of a full subcategory has an inverse up to edges if and only if it has one in the
simplicial category. -/
theorem hasInverseEdges_full {f : X ⟶ Y} : HasInverseEdges f ↔ HasInverseEdges f.hom :=
  ⟨fun ⟨g, h⟩ => ⟨g.hom, h⟩, fun ⟨g, h⟩ => ⟨P.homMk g, h⟩⟩

end FullSubcategory

end GlobalResolutions.Coherent
