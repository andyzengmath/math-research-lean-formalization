module

public import GlobalResolutions.FibrantSlices
public import GlobalResolutions.WeakHomotopyEquivalences
public import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
# The infinity-localizations of the slice and of the fibrant slice

Let `B` be an object of a category of fibrant objects `C`. After Proposition 4.7 the paper says that
the natural weak equivalences `j : (X, u) ⟶ T_B(u)` identify the infinity-localizations of the slice
`Over B` and of its full subcategory on the fibrations over `B`. This file proves the statement for
every category of fibrant objects. The paper applies it to the locally Kan simplicial sheaves, which
do not occur here.

An infinity-localization is characterized by the functors from it to all quasi-categories. This
universal property is formulated with marked simplicial sets, as in Section 3.1 of J. Lurie, *Higher
Topos Theory*. The existence of infinity-localizations is not proved here.

* `MarkedSSet`: simplicial sets with a set of marked edges which contains the degenerate edges. The
  examples are the nerve of a category with a class `W` of morphisms (`markedNerve W`) and a
  simplicial set `D` with its invertible edges (`MarkedSSet.natural D`, in symbols `D^♮`). In the
  nerve of a category the invertible edges are the isomorphisms (`mem_marked_natural_nerve_iff`).
* `MarkedSSet.MarkedHomotopic`, `MarkedSSet.IsMarkedHomotopyEquivalence`: homotopic morphisms and
  homotopy equivalences of marked simplicial sets.
* `MarkedSSet.mapSharp X Y`: the mapping space `Map^♯(X, Y)` of marked simplicial sets. Its
  connected components are the homotopy classes of morphisms (`MarkedSSet.mk_vertexEquiv_eq_iff`).
* `MarkedSSet.IsMarkedEquivalence f`: for every quasi-category `D` the morphism `f : X ⟶ Y` induces
  a simplicial homotopy equivalence `Map^♯(Y, D^♮) ⟶ Map^♯(X, D^♮)`.
* `IsInfinityLocalization γ`: the functor `γ : nerve C ⟶ L` to a quasi-category `L` is an
  infinity-localization of `C` at `W`. Infinity-localizations are unique up to equivalence
  (`IsInfinityLocalization.exists_isMarkedHomotopyEquivalence`).

The results are:

* `isMarkedHomotopyEquivalence_of_unit_of_unit`, `isInfinityLocalization_comp_iff`: if two functors
  in opposite directions are inverse to each other up to natural weak equivalences `1 ⟶ Ψ ∘ Φ` and
  `1 ⟶ Φ ∘ Ψ`, then they identify the infinity-localizations.
* `FibrantSlice.isInfinityLocalization_comp_iff`,
  `mappingPathFunctor.isInfinityLocalization_comp_iff`: the inclusion of the fibrant slice into
  `Over B` and the functor `T_B` of mapping path objects identify the infinity-localizations at the
  weak equivalences.
* `FibrantSlice.exists_isMarkedHomotopyEquivalence`: if `L` is an infinity-localization of `Over B`
  and `L'` is an infinity-localization of the fibrant slice, then `L` and `L'` are equivalent.
-/

@[expose] public section

open CategoryTheory Limits HomotopicalAlgebra MonoidalCategory CartesianMonoidalCategory
open SSet Opposite
open scoped Simplicial

universe v u

namespace GlobalResolutions

open WeakHomotopy

/-! ### Marked simplicial sets -/

/-- A **marked simplicial set** is a simplicial set with a set of edges which contains all
degenerate edges. The edges in this set are called marked. -/
structure MarkedSSet where
  /-- The underlying simplicial set. -/
  toSSet : SSet.{u}
  /-- The set of the marked edges. -/
  marked : Set (toSSet _⦋1⦌)
  /-- The degenerate edges are marked. -/
  σ_mem (x : toSSet _⦋0⦌) : toSSet.σ 0 x ∈ marked

namespace MarkedSSet

/-- A morphism of marked simplicial sets is a map of the underlying simplicial sets which sends
marked edges to marked edges. -/
@[ext]
structure Hom (X Y : MarkedSSet.{u}) where
  /-- The map of the underlying simplicial sets. -/
  hom : X.toSSet ⟶ Y.toSSet
  /-- The image of a marked edge is marked. -/
  app_mem {e : X.toSSet _⦋1⦌} (he : e ∈ X.marked) : hom.app _ e ∈ Y.marked

instance : Category MarkedSSet.{u} where
  Hom := Hom
  id X := ⟨𝟙 _, fun he => he⟩
  comp f g := ⟨f.hom ≫ g.hom, fun he => g.app_mem (f.app_mem he)⟩

variable {X X' X'' Y Z : MarkedSSet.{u}}

/-! ### Homotopies of marked simplicial sets -/

/-- Two morphisms `f g : X ⟶ Y` of marked simplicial sets are **marked homotopic** if they are
related by a finite chain of homotopies `H : X × Δ[1] ⟶ Y`, which may have both directions, such
that `H(e, t)` is marked for every marked edge `e` of `X` and for every edge `t` of `Δ[1]`. -/
def MarkedHomotopic (f g : X ⟶ Y) : Prop :=
  Relation.EqvGen (fun f g : X ⟶ Y => ∃ H : X.toSSet ⊗ Δ[1] ⟶ Y.toSSet,
    ι₀ ≫ H = f.hom ∧ ι₁ ≫ H = g.hom ∧
      ∀ e ∈ X.marked, ∀ t, H.app (op ⦋1⦌) (e, t) ∈ Y.marked) f g

namespace MarkedHomotopic

@[refl]
protected theorem refl (f : X ⟶ Y) : MarkedHomotopic f f := Relation.EqvGen.refl f

@[symm]
protected theorem symm {f g : X ⟶ Y} (h : MarkedHomotopic f g) : MarkedHomotopic g f :=
  Relation.EqvGen.symm _ _ h

@[trans]
protected theorem trans {f g h : X ⟶ Y} (h₁ : MarkedHomotopic f g) (h₂ : MarkedHomotopic g h) :
    MarkedHomotopic f h := Relation.EqvGen.trans _ _ _ h₁ h₂

/-- Marked homotopic morphisms stay marked homotopic after composition with a morphism on the
right. -/
theorem postcomp {f g : X ⟶ Y} (h : MarkedHomotopic f g) (k : Y ⟶ Z) :
    MarkedHomotopic (f ≫ k) (g ≫ k) := by
  induction h with
  | rel f g h =>
    obtain ⟨H, h₀, h₁, hH⟩ := h
    exact .rel _ _ ⟨H ≫ k.hom, (reassoc_of% h₀) k.hom, (reassoc_of% h₁) k.hom,
      fun e he t => k.app_mem (hH e he t)⟩
  | refl => rfl
  | symm _ _ _ h => exact h.symm
  | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂

end MarkedHomotopic

/-- A morphism `f : X ⟶ Y` of marked simplicial sets is a **marked homotopy equivalence** if there
is a morphism `g : Y ⟶ X` such that both compositions of `f` and `g` are marked homotopic to the
identities. -/
def IsMarkedHomotopyEquivalence (f : X ⟶ Y) : Prop :=
  ∃ g : Y ⟶ X, MarkedHomotopic (f ≫ g) (𝟙 X) ∧ MarkedHomotopic (g ≫ f) (𝟙 Y)

/-! ### The mapping space -/

/-- The **mapping space** `Map^♯(X, Y)` of marked simplicial sets. Its `n`-simplices are the maps
`φ : X × Δ[n] ⟶ Y` of simplicial sets such that the edge `φ(e, t)` is marked for every marked edge
`e` of `X` and for every edge `t` of `Δ[n]`. -/
def mapSharp (X Y : MarkedSSet.{u}) : SSet.{u} where
  obj n := {φ : X.toSSet ⊗ stdSimplex.obj n.unop ⟶ Y.toSSet //
    ∀ e ∈ X.marked, ∀ t, φ.app (op ⦋1⦌) (e, t) ∈ Y.marked}
  map θ := ↾fun φ => ⟨X.toSSet ◁ stdSimplex.map θ.unop ≫ φ.1, fun e he _ => φ.2 e he _⟩
  map_id n := by
    ext φ : 3
    apply Subtype.ext
    change X.toSSet ◁ stdSimplex.map (𝟙 n.unop) ≫ φ.1 = φ.1
    simp
  map_comp θ θ' := by
    ext φ : 3
    apply Subtype.ext
    change X.toSSet ◁ stdSimplex.map (θ'.unop ≫ θ.unop) ≫ φ.1 =
      X.toSSet ◁ stdSimplex.map θ'.unop ≫ X.toSSet ◁ stdSimplex.map θ.unop ≫ φ.1
    simp

/-- The vertices of the mapping space `Map^♯(X, Y)` are the morphisms `X ⟶ Y` of marked simplicial
sets. -/
def vertexEquiv : (X ⟶ Y) ≃ mapSharp X Y _⦋0⦌ where
  toFun f := ⟨fst _ _ ≫ f.hom, fun _ he _ => f.app_mem he⟩
  invFun φ := ⟨lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _) ≫ φ.1, fun he => φ.2 _ he _⟩
  left_inv f := rfl
  right_inv φ := by
    have h : fst X.toSSet Δ[0] ≫ lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _) = 𝟙 _ := by
      ext : 1
      · simp
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    exact Subtype.ext ((reassoc_of% h) φ.1)

/-- An edge of the mapping space `Map^♯(X, Y)` from `f` to `g` is a homotopy `H : X × Δ[1] ⟶ Y` from
`f` to `g` such that `H(e, t)` is marked for every marked edge `e` of `X` and for every edge `t` of
`Δ[1]`. -/
theorem π₀Rel_vertexEquiv_iff {f g : X ⟶ Y} :
    π₀Rel (vertexEquiv f) (vertexEquiv g) ↔ ∃ H : X.toSSet ⊗ Δ[1] ⟶ Y.toSSet,
      ι₀ ≫ H = f.hom ∧ ι₁ ≫ H = g.hom ∧
        ∀ e ∈ X.marked, ∀ t, H.app (op ⦋1⦌) (e, t) ∈ Y.marked := by
  -- the two ends of an edge, as morphisms
  have key₀ (H : mapSharp X Y _⦋1⦌) : vertexEquiv.symm ((mapSharp X Y).δ 1 H) = f ↔
      ι₀ ≫ H.1 = f.hom := by
    rw [Hom.ext_iff]
    exact Iff.rfl
  have key₁ (H : mapSharp X Y _⦋1⦌) : vertexEquiv.symm ((mapSharp X Y).δ 0 H) = g ↔
      ι₁ ≫ H.1 = g.hom := by
    rw [Hom.ext_iff]
    exact Iff.rfl
  simp only [Equiv.symm_apply_eq] at key₀ key₁
  constructor
  · rintro ⟨e⟩
    exact ⟨e.edge.1, (key₀ _).1 e.src_eq, (key₁ _).1 e.tgt_eq, e.edge.2⟩
  · rintro ⟨H, h₀, h₁, hH⟩
    exact ⟨Edge.mk ⟨H, hH⟩ ((key₀ ⟨H, hH⟩).2 h₀) ((key₁ ⟨H, hH⟩).2 h₁)⟩

/-- The connected components of the mapping space `Map^♯(X, Y)` are the homotopy classes: two
morphisms `X ⟶ Y` belong to the same component if and only if they are marked homotopic. -/
theorem mk_vertexEquiv_eq_iff {f g : X ⟶ Y} :
    π₀.mk (vertexEquiv f) = π₀.mk (vertexEquiv g) ↔ MarkedHomotopic f g := by
  rw [π₀.mk_eq_mk_iff]
  constructor
  · intro h
    have key {x y : mapSharp X Y _⦋0⦌} (h : Relation.EqvGen π₀Rel x y) :
        MarkedHomotopic (vertexEquiv.symm x) (vertexEquiv.symm y) := by
      induction h with
      | rel x y h => exact .rel _ _ (π₀Rel_vertexEquiv_iff.1 (by simpa using h))
      | refl => rfl
      | symm _ _ _ h => exact h.symm
      | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂
    simpa using key h
  · intro h
    induction h with
    | rel f g h => exact .rel _ _ (π₀Rel_vertexEquiv_iff.2 h)
    | refl => exact .refl _
    | symm _ _ _ h => exact .symm _ _ h
    | trans _ _ _ _ _ h₁ h₂ => exact .trans _ _ _ h₁ h₂

/-- The map `Map^♯(X', Y) ⟶ Map^♯(X, Y)` which is given by the composition with a morphism
`f : X ⟶ X'`. -/
def precomp (f : X ⟶ X') (Y : MarkedSSet.{u}) : mapSharp X' Y ⟶ mapSharp X Y where
  app n := ↾fun φ => ⟨f.hom ▷ _ ≫ φ.1, fun _ he t => φ.2 _ (f.app_mem he) t⟩
  naturality n n' θ := by
    ext φ
    apply Subtype.ext
    exact (whisker_exchange_assoc _ _ _).symm

theorem precomp_id (X Y : MarkedSSet.{u}) : precomp (𝟙 X) Y = 𝟙 _ := by
  ext n φ
  apply Subtype.ext
  change 𝟙 X.toSSet ▷ _ ≫ φ.1 = φ.1
  simp

theorem precomp_comp (f : X ⟶ X') (g : X' ⟶ X'') (Y : MarkedSSet.{u}) :
    precomp (f ≫ g) Y = precomp g Y ≫ precomp f Y := by
  ext n φ
  apply Subtype.ext
  change (f.hom ≫ g.hom) ▷ _ ≫ φ.1 = f.hom ▷ _ ≫ g.hom ▷ _ ≫ φ.1
  simp

/-- Marked homotopic morphisms `f g : X ⟶ X'` induce homotopic maps
`Map^♯(X', Y) ⟶ Map^♯(X, Y)`. -/
theorem MarkedHomotopic.homotopic_precomp {f g : X ⟶ X'} (h : MarkedHomotopic f g)
    (Y : MarkedSSet.{u}) : Homotopic (precomp f Y) (precomp g Y) := by
  induction h with
  | rel f g h =>
    obtain ⟨H, h₀, h₁, hH⟩ := h
    -- an `n`-simplex `(φ, t)` is sent to the map `(x, s) ↦ φ(H(x, t(s)), s)` on `X × Δ[n]`
    let K : mapSharp X' Y ⊗ Δ[1] ⟶ mapSharp X Y := {
      app n := ↾fun x => ⟨lift (X.toSSet ◁ yonedaEquiv.symm x.2 ≫ H) (snd _ _) ≫ x.1.1,
        fun e he t => x.1.2 _ (hH e he _) t⟩
      naturality n n' θ := by
        ext x
        apply Subtype.ext
        rfl }
    refine .of_homotopy (nonempty_homotopy_iff.2 ⟨K, ?_, ?_⟩)
    · ext n φ
      apply Subtype.ext
      change _ = f.hom ▷ _ ≫ φ.1
      rw [← h₀]
      rfl
    · ext n φ
      apply Subtype.ext
      change _ = g.hom ▷ _ ≫ φ.1
      rw [← h₁]
      rfl
  | refl => rfl
  | symm _ _ _ h => exact h.symm
  | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂

/-! ### Marked equivalences -/

/-- The marked simplicial set `D^♮`: a simplicial set `D` in which the **invertible edges** are
marked. An edge is invertible if there is an edge in the other direction such that both compositions
are identities, where the compositions are given by `2`-simplices of `D`. In a quasi-category these
are the edges which become isomorphisms in the homotopy category. -/
def natural (D : SSet.{u}) : MarkedSSet.{u} where
  toSSet := D
  marked := {e | Nonempty (Edge.mk' e).InvStruct}
  σ_mem x := ⟨(Edge.InvStruct.invStructId x).ofEq rfl⟩

/-- A morphism `f : X ⟶ Y` of marked simplicial sets is a **marked equivalence** if for every
quasi-category `D` the map `Map^♯(Y, D^♮) ⟶ Map^♯(X, D^♮)` is a simplicial homotopy equivalence. The
quasi-categories `D` belong to the universe of `X` and `Y`.

This is the second condition in Proposition 3.1.3.3 of J. Lurie, *Higher Topos Theory*, for marked
simplicial sets over a point. -/
def IsMarkedEquivalence (f : X ⟶ Y) : Prop :=
  ∀ (D : SSet.{u}) [Quasicategory D], IsHomotopyEquivalence (precomp f (natural D))

/-- Marked homotopy equivalences are marked equivalences. -/
theorem IsMarkedHomotopyEquivalence.isMarkedEquivalence {f : X ⟶ Y}
    (hf : IsMarkedHomotopyEquivalence f) : IsMarkedEquivalence f := by
  obtain ⟨g, h₁, h₂⟩ := hf
  intro D _
  refine ⟨precomp g _, ?_, ?_⟩
  · rw [← precomp_comp, ← precomp_id]
    exact h₂.homotopic_precomp _
  · rw [← precomp_comp, ← precomp_id]
    exact h₁.homotopic_precomp _

namespace IsMarkedEquivalence

/-- Let `f` be a marked equivalence. Then `g` is a marked equivalence if and only if the composition
of `f` and `g` is one. -/
theorem comp_iff {f : X ⟶ Y} {g : Y ⟶ Z} (hf : IsMarkedEquivalence f) :
    IsMarkedEquivalence (f ≫ g) ↔ IsMarkedEquivalence g := by
  refine forall₂_congr fun D _ => ?_
  rw [precomp_comp]
  exact ⟨(hf D).of_postcomp, fun h => h.comp (hf D)⟩

/-- Let `g` be a marked equivalence. Then `f` is a marked equivalence if and only if the composition
of `f` and `g` is one. -/
theorem comp_iff' {f : X ⟶ Y} {g : Y ⟶ Z} (hg : IsMarkedEquivalence g) :
    IsMarkedEquivalence (f ≫ g) ↔ IsMarkedEquivalence f := by
  refine forall₂_congr fun D _ => ?_
  rw [precomp_comp]
  exact ⟨(hg D).of_precomp, fun h => (hg D).comp h⟩

/-- Let `f : X ⟶ Y` be a marked equivalence, and let `D` be a quasi-category. Then every morphism
`X ⟶ D^♮` is marked homotopic to the composition of `f` with a morphism `Y ⟶ D^♮`. -/
theorem exists_comp {f : X ⟶ Y} (hf : IsMarkedEquivalence f) {D : SSet.{u}} [Quasicategory D]
    (g : X ⟶ natural D) : ∃ h : Y ⟶ natural D, MarkedHomotopic (f ≫ h) g := by
  obtain ⟨x, hx⟩ := (hf D).isWeakHomotopyEquivalence.bijective_mapπ₀.2 (π₀.mk (vertexEquiv g))
  obtain ⟨y, rfl⟩ := π₀.mk_surjective x
  obtain ⟨h, rfl⟩ := vertexEquiv.surjective y
  exact ⟨h, mk_vertexEquiv_eq_iff.1 hx⟩

/-- Let `f : X ⟶ Y` be a marked equivalence, and let `D` be a quasi-category. If the compositions of
`f` with two morphisms `h h' : Y ⟶ D^♮` are marked homotopic, then `h` and `h'` are marked
homotopic. -/
theorem markedHomotopic_of_comp {f : X ⟶ Y} (hf : IsMarkedEquivalence f) {D : SSet.{u}}
    [Quasicategory D] {h h' : Y ⟶ natural D} (H : MarkedHomotopic (f ≫ h) (f ≫ h')) :
    MarkedHomotopic h h' :=
  mk_vertexEquiv_eq_iff.1 ((hf D).isWeakHomotopyEquivalence.bijective_mapπ₀.1
    (mk_vertexEquiv_eq_iff.2 H))

end IsMarkedEquivalence

end MarkedSSet

open MarkedSSet

/-! ### The nerve of a category with weak equivalences -/

section Nerve

variable {C C' : Type u} [Category.{v} C] [Category.{v} C']

/-- The nerve of a category `C` as a marked simplicial set: the marked edges are the morphisms in a
class `W` which contains the identities. -/
def markedNerve (W : MorphismProperty C) [W.ContainsIdentities] : MarkedSSet.{max u v} where
  toSSet := nerve C
  marked := {e : ComposableArrows C 1 | W e.hom}
  σ_mem x := by
    have h : ComposableArrows.hom (n := 1) ((nerve C).σ 0 x) = 𝟙 _ := x.map_id _
    change W _
    rw [h]
    exact W.id_mem _

/-- In the nerve of a category the invertible edges are the isomorphisms. -/
theorem mem_marked_natural_nerve_iff (e : ComposableArrows C 1) :
    e ∈ (natural (nerve C)).marked ↔ IsIso e.hom := by
  constructor
  · rintro ⟨I⟩
    have h₁ := (nerve.homEquiv_comp I.homInvId).trans (nerve.homEquiv_id _)
    have h₂ := (nerve.homEquiv_comp I.invHomId).trans (nerve.homEquiv_id _)
    have h : IsIso (𝟙 _ ≫ e.hom ≫ 𝟙 _) := ⟨_, h₁, h₂⟩
    simpa using h
  · intro h
    obtain ⟨X, Y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
    have : IsIso f := h
    obtain ⟨s⟩ := (nerve.nonempty_compStruct_iff f (inv f) (𝟙 X)).2 (IsIso.hom_inv_id f)
    obtain ⟨t⟩ := (nerve.nonempty_compStruct_iff (inv f) f (𝟙 Y)).2 (IsIso.inv_hom_id f)
    rw [nerve.edgeMk_id] at s t
    exact ⟨(Edge.InvStruct.mk _ s t).ofEq rfl⟩

/-- A functor which sends the class `W` to the class `W'` induces a morphism of the marked
nerves. -/
def markedNerveMap {W : MorphismProperty C} {W' : MorphismProperty C'} [W.ContainsIdentities]
    [W'.ContainsIdentities] (Φ : LocalizerMorphism W W') : markedNerve W ⟶ markedNerve W' where
  hom := nerveMap Φ.functor
  app_mem he := Φ.map _ he

/-- The homotopy `nerve C × Δ[1] ⟶ nerve C'` which is given by a natural transformation
`α : F ⟶ G` between functors from `C` to `C'`. -/
def nerveHomotopy {F G : C ⥤ C'} (α : F ⟶ G) : nerve C ⊗ Δ[1] ⟶ nerve C' where
  app n := ↾fun x => (Functor.prod' (stdSimplex.asOrderHom x.2).monotone.functor x.1 ⋙
    Functor.uncurry.obj (ComposableArrows.mk₁ α) : ComposableArrows C' n.unop.len)
  naturality _ _ _ := rfl

/-- The homotopy of a natural transformation `F ⟶ G` starts at the map of nerves which is given
by `F`. -/
theorem ι₀_nerveHomotopy {F G : C ⥤ C'} (α : F ⟶ G) : ι₀ ≫ nerveHomotopy α = nerveMap F := by
  ext n x
  exact Functor.hext (fun _ => rfl) fun _ _ f => heq_of_eq (Category.id_comp (F.map (x.map f)))

/-- The homotopy of a natural transformation `F ⟶ G` ends at the map of nerves which is given
by `G`. -/
theorem ι₁_nerveHomotopy {F G : C ⥤ C'} (α : F ⟶ G) : ι₁ ≫ nerveHomotopy α = nerveMap G := by
  ext n x
  exact Functor.hext (fun _ => rfl) fun _ _ f => heq_of_eq (Category.id_comp (G.map (x.map f)))

/-- Let `F` and `G` send `W` to `W'`, and let the components of `α : F ⟶ G` belong to `W'`. Then the
homotopy of `α` sends `(e, t)` to a morphism in `W'` if `e` belongs to `W`: this morphism is the
composition of a component of `α` or an identity with the image of `e` under `F` or `G`. -/
theorem nerveHomotopy_app_mem {W : MorphismProperty C} {W' : MorphismProperty C'}
    [W.ContainsIdentities] [W'.IsMultiplicative] {F G : C ⥤ C'} (α : F ⟶ G)
    (hF : W ≤ W'.inverseImage F) (hG : W ≤ W'.inverseImage G) (hα : ∀ c, W' (α.app c))
    (e : (nerve C) _⦋1⦌) (he : e ∈ (markedNerve W).marked) (t : Δ[1] _⦋1⦌) :
    (nerveHomotopy α).app (op ⦋1⦌) (e, t) ∈ (markedNerve W').marked := by
  have key (i j : Fin 2) (h : i ⟶ j) {c d : C} (f : c ⟶ d) (hf : W f) :
      W' (((ComposableArrows.mk₁ α).map h).app c ≫ ((ComposableArrows.mk₁ α).obj j).map f) := by
    refine W'.comp_mem _ _ ?_ ?_
    · fin_cases i <;> fin_cases j
      · exact W'.id_mem (F.obj c)
      · exact hα c
      · exact absurd (leOfHom h) (by decide)
      · exact W'.id_mem (G.obj c)
    · fin_cases j
      · exact hF f hf
      · exact hG f hf
  exact key (t 0) (t 1) _ _ he

/-- Two functors which are related by a natural transformation with components in `W'` induce marked
homotopic morphisms of the marked nerves. -/
theorem markedHomotopic_markedNerveMap {W : MorphismProperty C} {W' : MorphismProperty C'}
    [W.ContainsIdentities] [W'.IsMultiplicative] (Φ Ψ : LocalizerMorphism W W')
    (α : Φ.functor ⟶ Ψ.functor) (hα : ∀ c, W' (α.app c)) :
    MarkedHomotopic (markedNerveMap Φ) (markedNerveMap Ψ) :=
  .rel _ _ ⟨nerveHomotopy α, ι₀_nerveHomotopy α, ι₁_nerveHomotopy α,
    nerveHomotopy_app_mem α Φ.map Ψ.map hα⟩

/-- **Functors which are inverse to each other up to natural weak equivalences.** Let `W` and `W'`
be classes of morphisms of `C` and `C'` which contain the identities and are closed under
composition. Let `Φ : C ⥤ C'` and `Ψ : C' ⥤ C` be functors which preserve these classes, and let
`1 ⟶ Ψ ∘ Φ` and `1 ⟶ Φ ∘ Ψ` be natural transformations with components in `W` and `W'`. Then the
morphism `(nerve C, W) ⟶ (nerve C', W')` which is given by `Φ` is a marked homotopy equivalence. -/
theorem isMarkedHomotopyEquivalence_of_unit_of_unit {W : MorphismProperty C}
    {W' : MorphismProperty C'} [W.IsMultiplicative] [W'.IsMultiplicative]
    (Φ : LocalizerMorphism W W') (Ψ : LocalizerMorphism W' W) (ε : 𝟭 C ⟶ Φ.functor ⋙ Ψ.functor)
    (ε' : 𝟭 C' ⟶ Ψ.functor ⋙ Φ.functor) (hε : ∀ c, W (ε.app c)) (hε' : ∀ c, W' (ε'.app c)) :
    IsMarkedHomotopyEquivalence (markedNerveMap Φ) :=
  ⟨markedNerveMap Ψ, (markedHomotopic_markedNerveMap (.id W) (Φ.comp Ψ) ε hε).symm,
    (markedHomotopic_markedNerveMap (.id W') (Ψ.comp Φ) ε' hε').symm⟩

/-! ### Infinity-localizations -/

/-- Let `W` be a class of morphisms of a category `C`, and let `γ : nerve C ⟶ L` be a functor which
sends the morphisms in `W` to invertible edges. In other words, `γ` is a morphism from
`(nerve C, W)` to `L^♮`. It is an **infinity-localization** of `C` at `W` if `L` is a quasi-category
and if `γ` is a marked equivalence: for every quasi-category `D` the composition with `γ` is a
homotopy equivalence from `Map^♯(L^♮, D^♮)` to the space `Map^♯((nerve C, W), D^♮)` of the functors
`nerve C ⟶ D` which send `W` to invertible edges.

By Proposition 3.1.3.3 of J. Lurie, *Higher Topos Theory*, this is equivalent to the definition with
functor quasi-categories: for every quasi-category `D` the composition with `γ` is an equivalence
from `Fun(L, D)` to the full subcategory of `Fun(nerve C, D)` on the functors which send `W` to
invertible edges. This proposition is not proved here. -/
structure IsInfinityLocalization {W : MorphismProperty C} [W.ContainsIdentities]
    {L : SSet.{max u v}} (γ : markedNerve W ⟶ natural L) : Prop where
  /-- The simplicial set `L` is a quasi-category. -/
  quasicategory : Quasicategory L
  /-- The functor `γ` is a marked equivalence. -/
  isMarkedEquivalence : IsMarkedEquivalence γ

variable (C) in
/-- The identity of the nerve of `C`, as a morphism of marked simplicial sets. The isomorphisms are
marked in the source, and the invertible edges are marked in the target. -/
def nerveToNatural : markedNerve (MorphismProperty.isomorphisms C) ⟶ natural (nerve C) where
  hom := 𝟙 _
  app_mem {e} he := (mem_marked_natural_nerve_iff e).2 he

variable (C) in
/-- The simplest example: the nerve of `C` is an infinity-localization of `C` at the
isomorphisms. -/
theorem isInfinityLocalization_nerveToNatural : IsInfinityLocalization (nerveToNatural C) where
  quasicategory := inferInstance
  isMarkedEquivalence := IsMarkedHomotopyEquivalence.isMarkedEquivalence
    ⟨⟨𝟙 _, fun {e} he => (mem_marked_natural_nerve_iff e).1 he⟩, .refl _, .refl _⟩

/-- **Infinity-localizations are unique up to equivalence.** Let `γ : nerve C ⟶ L` and
`γ' : nerve C ⟶ L'` be infinity-localizations of `C` at `W`. Then there is a marked homotopy
equivalence `u : L^♮ ⟶ L'^♮` such that the composition of `γ` and `u` is marked homotopic to `γ'`.

A marked homotopy equivalence `L^♮ ⟶ L'^♮` is the same as an equivalence of quasi-categories
`L ⟶ L'`, because a natural transformation between functors to a quasi-category is invertible if and
only if all its components are invertible. This criterion is well known; it is not proved here. -/
theorem IsInfinityLocalization.exists_isMarkedHomotopyEquivalence {W : MorphismProperty C}
    [W.ContainsIdentities] {L L' : SSet.{max u v}} {γ : markedNerve W ⟶ natural L}
    {γ' : markedNerve W ⟶ natural L'} (h : IsInfinityLocalization γ)
    (h' : IsInfinityLocalization γ') :
    ∃ u : natural L ⟶ natural L', IsMarkedHomotopyEquivalence u ∧ MarkedHomotopic (γ ≫ u) γ' := by
  have := h.quasicategory
  have := h'.quasicategory
  obtain ⟨u, hu⟩ := h.isMarkedEquivalence.exists_comp γ'
  obtain ⟨v, hv⟩ := h'.isMarkedEquivalence.exists_comp γ
  refine ⟨u, ⟨v, ?_, ?_⟩, hu⟩
  · refine h.isMarkedEquivalence.markedHomotopic_of_comp ?_
    simpa using (hu.postcomp v).trans hv
  · refine h'.isMarkedEquivalence.markedHomotopic_of_comp ?_
    simpa using (hv.postcomp u).trans hu

/-- Conversely, the composition of an infinity-localization `γ : nerve C ⟶ L` with an equivalence
`u` from `L` to a quasi-category `L'` is an infinity-localization. -/
theorem IsInfinityLocalization.comp {W : MorphismProperty C} [W.ContainsIdentities]
    {L L' : SSet.{max u v}} [Quasicategory L'] {γ : markedNerve W ⟶ natural L}
    (h : IsInfinityLocalization γ) {u : natural L ⟶ natural L'}
    (hu : IsMarkedHomotopyEquivalence u) : IsInfinityLocalization (γ ≫ u) :=
  ⟨inferInstance, hu.isMarkedEquivalence.comp_iff'.2 h.isMarkedEquivalence⟩

/-- A marked equivalence of nerves identifies the infinity-localizations. -/
theorem MarkedSSet.IsMarkedEquivalence.isInfinityLocalization_comp_iff {W : MorphismProperty C}
    {W' : MorphismProperty C'} [W.ContainsIdentities] [W'.ContainsIdentities]
    {f : markedNerve W ⟶ markedNerve W'} (hf : IsMarkedEquivalence f) {L : SSet.{max u v}}
    (γ : markedNerve W' ⟶ natural L) :
    IsInfinityLocalization (f ≫ γ) ↔ IsInfinityLocalization γ :=
  ⟨fun h => ⟨h.1, hf.comp_iff.1 h.2⟩, fun h => ⟨h.1, hf.comp_iff.2 h.2⟩⟩

/-- **Functors which are inverse to each other up to natural weak equivalences identify the
infinity-localizations.** In the situation of `isMarkedHomotopyEquivalence_of_unit_of_unit`, let
`γ : nerve C' ⟶ L` be a functor which sends `W'` to invertible edges. Then `γ` is an
infinity-localization of `C'` at `W'` if and only if its composition with the nerve of `Φ` is an
infinity-localization of `C` at `W`. -/
theorem isInfinityLocalization_comp_iff {W : MorphismProperty C} {W' : MorphismProperty C'}
    [W.IsMultiplicative] [W'.IsMultiplicative] (Φ : LocalizerMorphism W W')
    (Ψ : LocalizerMorphism W' W) (ε : 𝟭 C ⟶ Φ.functor ⋙ Ψ.functor)
    (ε' : 𝟭 C' ⟶ Ψ.functor ⋙ Φ.functor) (hε : ∀ c, W (ε.app c)) (hε' : ∀ c, W' (ε'.app c))
    {L : SSet.{max u v}} (γ : markedNerve W' ⟶ natural L) :
    IsInfinityLocalization (markedNerveMap Φ ≫ γ) ↔ IsInfinityLocalization γ :=
  (isMarkedHomotopyEquivalence_of_unit_of_unit Φ Ψ ε ε' hε hε').isMarkedEquivalence
    |>.isInfinityLocalization_comp_iff γ

end Nerve

/-! ### The slices of a category of fibrant objects -/

section Slice

variable {C : Type u} [Category.{v} C] [CategoryWithFibrations C] [CategoryWithWeakEquivalences C]
  [CategoryOfFibrantObjects C]

/-- The weak equivalences of `Over B` contain the identities and are closed under composition. -/
instance isMultiplicative_weakEquivalences_over (B : C) :
    (weakEquivalences (Over B)).IsMultiplicative :=
  inferInstanceAs ((weakEquivalences C).inverseImage (Over.forget B)).IsMultiplicative

/-- The inclusion of the fibrant slice into `Over B` is a marked homotopy equivalence of the nerves,
in which the weak equivalences are marked. An inverse up to homotopy is given by the functor `T_B`
of mapping path objects, and the homotopies are given by `j`. -/
theorem FibrantSlice.isMarkedHomotopyEquivalence_markedNerveMap (B : C) :
    IsMarkedHomotopyEquivalence (markedNerveMap (FibrantSlice.localizerMorphism B)) := by
  obtain ⟨P, _⟩ := CategoryOfFibrantObjects.exists_isGood B
  exact isMarkedHomotopyEquivalence_of_unit_of_unit _ (mappingPathFunctor.localizerMorphism P)
    (mappingPathFunctor.jFibrant P) (mappingPathFunctor.j P)
    (fun X => mem_weakEquivalences ((mappingPathFunctor.jFibrant P).app X))
    (fun X => mem_weakEquivalences ((mappingPathFunctor.j P).app X))

/-- **The slice and the fibrant slice have the same infinity-localizations.** Let `γ` be a functor
from the nerve of `Over B` to `L` which sends the weak equivalences to invertible edges. Then `γ` is
an infinity-localization of `Over B` at the weak equivalences if and only if its restriction to the
nerve of the fibrant slice is an infinity-localization of the fibrant slice at the weak
equivalences. -/
theorem FibrantSlice.isInfinityLocalization_comp_iff (B : C) {L : SSet.{max u v}}
    (γ : markedNerve (weakEquivalences (Over B)) ⟶ natural L) :
    IsInfinityLocalization (markedNerveMap (FibrantSlice.localizerMorphism B) ≫ γ) ↔
      IsInfinityLocalization γ :=
  (FibrantSlice.isMarkedHomotopyEquivalence_markedNerveMap B).isMarkedEquivalence
    |>.isInfinityLocalization_comp_iff γ

/-- **The infinity-localizations of the slice and of the fibrant slice are equivalent.** Let `γ` be
an infinity-localization of `Over B` with values in `L`, and let `γ'` be an infinity-localization of
the fibrant slice with values in `L'`, both at the weak equivalences. Then there is an equivalence
`u` from `L'` to `L` such that the composition of `γ'` and `u` is homotopic to the restriction of
`γ` to the fibrant slice. For the notion of equivalence see
`IsInfinityLocalization.exists_isMarkedHomotopyEquivalence`. -/
theorem FibrantSlice.exists_isMarkedHomotopyEquivalence (B : C) {L L' : SSet.{max u v}}
    {γ : markedNerve (weakEquivalences (Over B)) ⟶ natural L} (h : IsInfinityLocalization γ)
    {γ' : markedNerve (weakEquivalences (FibrantSlice B)) ⟶ natural L'}
    (h' : IsInfinityLocalization γ') :
    ∃ u : natural L' ⟶ natural L, IsMarkedHomotopyEquivalence u ∧
      MarkedHomotopic (γ' ≫ u) (markedNerveMap (FibrantSlice.localizerMorphism B) ≫ γ) :=
  h'.exists_isMarkedHomotopyEquivalence ((FibrantSlice.isInfinityLocalization_comp_iff B γ).2 h)

variable {B : C} (P : PathObject B) [P.IsGood]

/-- The functor `T_B` of mapping path objects is a marked homotopy equivalence of the nerves, in
which the weak equivalences are marked. -/
theorem mappingPathFunctor.isMarkedHomotopyEquivalence_markedNerveMap :
    IsMarkedHomotopyEquivalence (markedNerveMap (mappingPathFunctor.localizerMorphism P)) :=
  isMarkedHomotopyEquivalence_of_unit_of_unit _ (FibrantSlice.localizerMorphism B)
    (mappingPathFunctor.j P) (mappingPathFunctor.jFibrant P)
    (fun X => mem_weakEquivalences ((mappingPathFunctor.j P).app X))
    (fun X => mem_weakEquivalences ((mappingPathFunctor.jFibrant P).app X))

/-- The functor `T_B` of mapping path objects identifies the infinity-localizations, too: a functor
`γ` from the nerve of the fibrant slice to `L` which sends the weak equivalences to invertible edges
is an infinity-localization if and only if its composition with the nerve of `T_B` is an
infinity-localization of `Over B`. -/
theorem mappingPathFunctor.isInfinityLocalization_comp_iff {L : SSet.{max u v}}
    (γ : markedNerve (weakEquivalences (FibrantSlice B)) ⟶ natural L) :
    IsInfinityLocalization (markedNerveMap (mappingPathFunctor.localizerMorphism P) ≫ γ) ↔
      IsInfinityLocalization γ :=
  (mappingPathFunctor.isMarkedHomotopyEquivalence_markedNerveMap P).isMarkedEquivalence
    |>.isInfinityLocalization_comp_iff γ

end Slice

end GlobalResolutions
