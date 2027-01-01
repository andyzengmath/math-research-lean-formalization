module

public import GlobalResolutions.WeakHomotopyEquivalences
public import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
public import Mathlib.AlgebraicTopology.SimplicialSet.Subdivision
public import Mathlib.CategoryTheory.Limits.Preserves.Filtered
public import Mathlib.Order.Interval.Finset.Fin

import Mathlib.AlgebraicTopology.SimplicialSet.Presentable

/-!
# Kan's functor `Ex`

Mathlib defines Kan's functor `Ex` as the right adjoint `SSet.ex` of the subdivision functor
`SSet.sd`. This file describes the simplicial set `Ex X` explicitly and proves the elementary
properties of the functor.

Let `P[n]` be the set of the nonempty subsets of `{0, …, n}`, ordered by inclusion (`Face n`). The
subdivision `Sd Δ[n]` of `Δ[n]` is the nerve of `P[n]`. So an `n`-simplex of `Ex X` is a map
`φ : N(P[n]) → X`. Such a map is described by its values on the chains `A 0 ⊆ ⋯ ⊆ A m` in `P[n]`,
see `NerveMap` and `exEquiv`. A simplicial operator `θ : {0, …, m} → {0, …, n}` acts by
`θ^* φ = φ ∘ N(A ↦ θ(A))`, and a map `g : X → Y` acts by `φ ↦ g ∘ φ`. The statements on single
simplices use only this description. The statements on limits and homotopies use that `Ex` is a
right adjoint, and those on filtered colimits use that `Sd Δ[n]` is a finite simplicial set.

The map `A ↦ max A` from `P[n]` to `{0, …, n}` is monotone. Its nerve `N(P[n]) → Δ[n]` is the last
vertex map of the simplex `Δ[n]`. These maps are compatible with the simplicial operators. Hence the
composition `x ↦ x ∘ N(max)` is a natural map `j_X : X → Ex X` (`toEx`), which is called the last
vertex map of `X`. Since `max {0, …, i} = i`, it is injective, and a simplex `φ` is in its image if
and only if `φ ∘ N(A ↦ {0, …, max A}) = φ`.

## Main definitions

* `NerveMap Q X`: the maps `N(Q) → X` from the nerve of a preordered set.
* `Face n`: the ordered set `P[n]`, with the monotone maps `Face.map θ : A ↦ θ(A)`, `Face.max` and
  `Face.low : i ↦ {0, …, i}`.
* `exEquiv`: the `n`-simplices of `Ex X` are the maps `N(P[n]) → X`.
* `toEx`: the last vertex map `j_X : X → Ex X`, as a natural transformation.
* `IsConstant`: simplicial sets with bijective simplicial operators.
* `mapHomotopy`: let `F` be an endofunctor of the category of simplicial sets which preserves finite
  products, with a natural map from the identity to `F`. A homotopy from `f` to `g` gives a homotopy
  from `F f` to `F g`.

## Main statements

* `exEquiv_map`, `exEquiv_app`, `ex_ext`: the operators of `Ex X`, the maps `Ex g`, and the
  extensionality.
* `mono_toEx`: the map `j_X` is a monomorphism; `mem_range_toEx_iff` describes its image.
* `toEx_app_zero_bijective`: the map `j_X` is bijective on vertices.
* `isIso_toEx_of_isConstant`: for a constant simplicial set the map `j_X` is an isomorphism.
* `preservesLimits_ex`, `preservesFilteredColimits_ex`: the functor `Ex` preserves all limits, since
  it is a right adjoint, and it preserves filtered colimits, since the nerve of `P[n]` is a finite
  simplicial set.
* `exHomotopy`, `exHomotopy_apply`: a homotopy `H : X × Δ[1] → Y` from `f` to `g` gives a homotopy
  from `Ex f` to `Ex g`. It sends a pair of `φ : N(P[n]) → X` and `τ : {0, …, n} → {0, 1}` to the
  map with the values `H(φ(a), τ ∘ max ∘ a)`.
* `app_whiskerRight_comp_mapHomotopy`, `map_whiskerRight_comp_mapHomotopy`: the homotopy from `F f`
  to `F g` extends the homotopy from `f` to `g`, and it is natural.
* `exists_homotopyInverse_map`, `WeakHomotopy.Homotopic.map`,
  `WeakHomotopy.IsHomotopyEquivalence.map`: functors as in `mapHomotopy` preserve homotopic maps
  and simplicial homotopy equivalences.
-/

@[expose] public section

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory
open scoped Simplicial

noncomputable section

namespace GlobalResolutions.KanEx

open WeakHomotopy

universe v v' v'' u

/-! ### Maps from nerves -/

/-- A map of simplicial sets `N(Q) → X` from the nerve of a preordered set `Q`, given by its values
on the chains `a 0 ≤ ⋯ ≤ a m` of `Q`. The set `Q` can lie in any universe. If `Q` lies in the
universe of `X`, then these maps are the morphisms `nerve Q ⟶ X` of Mathlib, see
`NerveMap.homEquiv`. -/
@[ext]
structure NerveMap (Q : Type v) [Preorder Q] (X : SSet.{u}) where
  /-- The `m`-simplex of `X` which is the value on a chain `a 0 ≤ ⋯ ≤ a m`. -/
  toFun : ∀ {m : ℕ}, (Fin (m + 1) →o Q) → X _⦋m⦌
  /-- The values are compatible with the simplicial operators. -/
  toFun_comp : ∀ {m m' : ℕ} (θ : ⦋m⦌ ⟶ ⦋m'⦌) (a : Fin (m' + 1) →o Q),
    toFun (a.comp θ.toOrderHom) = X.map θ.op (toFun a)

namespace NerveMap

variable {Q : Type v} {Q' : Type v'} {Q'' : Type v''} [Preorder Q] [Preorder Q'] [Preorder Q'']
  {X Y Z : SSet.{u}}

/-- The composition `φ ∘ N(f)` of a map from a nerve with the nerve of a monotone map. -/
def comp (φ : NerveMap Q X) (f : Q' →o Q) : NerveMap Q' X where
  toFun a := φ.toFun (f.comp a)
  toFun_comp θ a := φ.toFun_comp θ (f.comp a)

@[simp]
theorem comp_toFun (φ : NerveMap Q X) (f : Q' →o Q) {m : ℕ} (a : Fin (m + 1) →o Q') :
    (φ.comp f).toFun a = φ.toFun (f.comp a) := rfl

theorem comp_comp (φ : NerveMap Q X) (f : Q' →o Q) (g : Q'' →o Q') :
    (φ.comp f).comp g = φ.comp (f.comp g) := rfl

@[simp]
theorem comp_id (φ : NerveMap Q X) : φ.comp OrderHom.id = φ := rfl

/-- Isomorphic preordered sets have the same maps from their nerves. -/
def congr (e : Q ≃o Q') : NerveMap Q' X ≃ NerveMap Q X where
  toFun φ := φ.comp ⟨e, e.monotone⟩
  invFun φ := φ.comp ⟨e.symm, e.symm.monotone⟩
  left_inv φ := by
    have h : (⟨e, e.monotone⟩ : Q →o Q').comp ⟨e.symm, e.symm.monotone⟩ = OrderHom.id :=
      OrderHom.ext _ _ (funext e.apply_symm_apply)
    exact congrArg φ.comp h
  right_inv φ := by
    have h : (⟨e.symm, e.symm.monotone⟩ : Q' →o Q).comp ⟨e, e.monotone⟩ = OrderHom.id :=
      OrderHom.ext _ _ (funext e.symm_apply_apply)
    exact congrArg φ.comp h

/-- The composition `g ∘ φ` of a map from a nerve with a map of simplicial sets. -/
def map (φ : NerveMap Q X) (g : X ⟶ Y) : NerveMap Q Y where
  toFun a := g.app _ (φ.toFun a)
  toFun_comp θ a := by rw [φ.toFun_comp, NatTrans.naturality_apply]

@[simp]
theorem map_toFun (φ : NerveMap Q X) (g : X ⟶ Y) {m : ℕ} (a : Fin (m + 1) →o Q) :
    (φ.map g).toFun a = g.app _ (φ.toFun a) := rfl

theorem map_comp (φ : NerveMap Q X) (g : X ⟶ Y) (f : Q' →o Q) :
    (φ.comp f).map g = (φ.map g).comp f := rfl

/-- For a preordered set `Q` in the universe of `X` the maps from the nerve are the morphisms
`nerve Q ⟶ X` of Mathlib. -/
def homEquiv (Q : Type u) [Preorder Q] (X : SSet.{u}) : NerveMap Q X ≃ (nerve Q ⟶ X) where
  toFun φ :=
    { app := fun n => ↾fun s => φ.toFun (m := n.unop.len) ⟨s.obj, s.monotone⟩
      naturality := fun m n f => by
        ext s
        exact φ.toFun_comp f.unop ⟨s.obj, s.monotone⟩ }
  invFun g :=
    { toFun := fun {m} a => g.app (op ⦋m⦌) a.monotone.functor
      toFun_comp := fun θ a => NatTrans.naturality_apply g θ.op a.monotone.functor }
  left_inv _ := rfl
  right_inv _ := rfl

/-- The map `Δ[n] → X` which belongs to an `n`-simplex `x`. Here `Δ[n]` is the nerve of
`{0, …, n}`, and a chain `a` is sent to `a^* x`. -/
def ofSimplex {n : ℕ} (x : X _⦋n⦌) : NerveMap (Fin (n + 1)) X where
  toFun a := X.map (SimplexCategory.mkHom a).op x
  toFun_comp θ a := by
    rw [← Functor.map_comp_apply, ← op_comp]
    rfl

@[simp]
theorem ofSimplex_toFun {n : ℕ} (x : X _⦋n⦌) {m : ℕ} (a : Fin (m + 1) →o Fin (n + 1)) :
    (ofSimplex x).toFun a = X.map (SimplexCategory.mkHom a).op x := rfl

/-- The value of the map of a simplex `x` on the chain `0 ≤ ⋯ ≤ n` is `x`. -/
theorem ofSimplex_toFun_id {n : ℕ} (x : X _⦋n⦌) : (ofSimplex x).toFun OrderHom.id = x :=
  X.map_id_apply (op ⦋n⦌) x

/-- A map from the nerve of `{0, …, n}` is the map of its value on the chain `0 ≤ ⋯ ≤ n`. -/
theorem ofSimplex_toFun_self {n : ℕ} (φ : NerveMap (Fin (n + 1)) X) :
    ofSimplex (φ.toFun OrderHom.id) = φ :=
  NerveMap.ext (funext fun {_} => funext fun a =>
    (φ.toFun_comp (SimplexCategory.mkHom a) OrderHom.id).symm)

theorem ofSimplex_map {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (x : X _⦋n⦌) :
    ofSimplex (X.map θ.op x) = (ofSimplex x).comp θ.toOrderHom :=
  NerveMap.ext (funext fun {_} => funext fun a => by
    rw [ofSimplex_toFun, ← Functor.map_comp_apply, ← op_comp]
    rfl)

theorem ofSimplex_app {n : ℕ} (g : X ⟶ Y) (x : X _⦋n⦌) :
    ofSimplex (g.app _ x) = (ofSimplex x).map g :=
  NerveMap.ext (funext fun {_} => funext fun a =>
    (NatTrans.naturality_apply g (SimplexCategory.mkHom a).op x).symm)

end NerveMap

/-! ### The faces of a simplex -/

/-- The set `P[n]` of the nonempty subsets of `{0, …, n}`, ordered by inclusion. Its elements are
the faces of the simplex `Δ[n]`. -/
abbrev Face (n : ℕ) : Type := {A : Finset (Fin (n + 1)) // A.Nonempty}

namespace Face

variable {m n l : ℕ}

/-- The monotone map `P[m] → P[n]`, `A ↦ θ(A)`, for a map `θ : {0, …, m} → {0, …, n}`. -/
def map (θ : Fin (m + 1) → Fin (n + 1)) : Face m →o Face n where
  toFun A := ⟨A.1.image θ, A.2.image θ⟩
  monotone' _ _ h := Finset.image_subset_image h

@[simp]
theorem coe_map (θ : Fin (m + 1) → Fin (n + 1)) (A : Face m) : (map θ A).1 = A.1.image θ := rfl

theorem map_comp (θ : Fin (m + 1) → Fin (n + 1)) (θ' : Fin (l + 1) → Fin (m + 1)) :
    (map θ).comp (map θ') = map (θ ∘ θ') :=
  OrderHom.ext _ _ (funext fun _ => Subtype.ext Finset.image_image)

theorem map_id : map (id : Fin (n + 1) → Fin (n + 1)) = OrderHom.id :=
  OrderHom.ext _ _ (funext fun _ => Subtype.ext Finset.image_id)

/-- The monotone map `P[n] → {0, …, n}`, `A ↦ max A`. Its nerve is the last vertex map
`N(P[n]) → Δ[n]` of the simplex `Δ[n]`. -/
def max : Face n →o Fin (n + 1) where
  toFun A := A.1.max' A.2
  monotone' A _ h := Finset.max'_subset A.2 h

theorem max_mem (A : Face n) : max A ∈ A.1 := Finset.max'_mem _ A.2

theorem le_max {A : Face n} {i : Fin (n + 1)} (h : i ∈ A.1) : i ≤ max A := Finset.le_max' _ _ h

theorem max_le {A : Face n} {i : Fin (n + 1)} (h : ∀ j ∈ A.1, j ≤ i) : max A ≤ i :=
  Finset.max'_le _ A.2 _ h

theorem max_map (θ : Fin (m + 1) →o Fin (n + 1)) (A : Face m) : max (map θ A) = θ (max A) := by
  refine le_antisymm (max_le fun i hi => ?_) (le_max (Finset.mem_image_of_mem θ (max_mem A)))
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
  exact θ.monotone (le_max hj)

/-- The monotone map `{0, …, n} → P[n]`, `i ↦ {0, …, i}`. -/
def low : Fin (n + 1) →o Face n where
  toFun i := ⟨Finset.Iic i, ⟨i, Finset.mem_Iic.mpr le_rfl⟩⟩
  monotone' _ _ h := Finset.Iic_subset_Iic.mpr h

@[simp]
theorem coe_low (i : Fin (n + 1)) : (low i).1 = Finset.Iic i := rfl

@[simp]
theorem max_low (i : Fin (n + 1)) : max (low i) = i :=
  le_antisymm (max_le fun _ h => Finset.mem_Iic.mp h) (le_max (Finset.mem_Iic.mpr le_rfl))

theorem max_comp_low : max.comp low = (OrderHom.id : Fin (n + 1) →o Fin (n + 1)) :=
  OrderHom.ext _ _ (funext max_low)

/-- The nonempty subsets of `{0, …, n}` are the nonempty finite chains in this ordered set. -/
def chainIso (n : ℕ) :
    Face n ≃o PartialOrder.NonemptyFiniteChains (ULift.{u} (Fin (n + 1))) where
  toFun A :=
    { finset := A.1.map Equiv.ulift.symm.toEmbedding
      nonempty := by simpa using A.2
      comparable := fun a b => le_total _ _ }
  invFun C := ⟨C.finset.map Equiv.ulift.toEmbedding, by simp⟩
  left_inv A := by
    ext i
    simp
  right_inv C := by
    ext i
    simp
  map_rel_iff' := by
    intro A B
    simp

theorem mem_chainIso {A : Face n} {i : ULift.{u} (Fin (n + 1))} :
    i ∈ (chainIso.{u} n A).finset ↔ i.down ∈ A.1 := by
  simp [chainIso]

theorem chainIso_map (θ : ⦋m⦌ ⟶ ⦋n⦌) (A : Face m) :
    chainIso.{u} n (map θ.toOrderHom A) =
      (chainIso.{u} m A).map (SimplexCategory.toPartOrd.{u}.map θ).hom := by
  ext i
  refine (mem_chainIso.trans Finset.mem_image).trans
    (Iff.trans ?_ (PartialOrder.NonemptyFiniteChains.mem_map_iff (chainIso.{u} m A) _ i).symm)
  exact ⟨fun ⟨a, ha, h⟩ => ⟨⟨a⟩, mem_chainIso.mpr ha, ULift.ext h⟩, fun ⟨x, hx, h⟩ =>
    ⟨x.down, mem_chainIso.mp hx, congrArg ULift.down h⟩⟩

end Face

/-! ### The simplices of `Ex X` -/

section Simplices

variable {X Y : SSet.{u}} {m n : ℕ}

/-- The `n`-simplices of `Ex X` are the morphisms `Sd Δ[n] → X`. Here `Sd Δ[n]` is the nerve of the
ordered set of the nonempty finite chains in `{0, …, n}`. -/
def exHomEquiv (X : SSet.{u}) (n : ℕ) :
    (SSet.ex.obj X) _⦋n⦌ ≃ (SimplexCategory.sd.obj ⦋n⦌ ⟶ X) :=
  Equiv.ulift

/-- The `n`-simplices of `Ex X` are the maps `N(P[n]) → X`. -/
def exEquiv (X : SSet.{u}) (n : ℕ) : (SSet.ex.obj X) _⦋n⦌ ≃ NerveMap (Face n) X :=
  (exHomEquiv X n).trans ((NerveMap.homEquiv _ X).symm.trans (NerveMap.congr (Face.chainIso.{u} n)))

/-- A simplicial operator `θ` acts on the simplices of `Ex X` by `θ^* φ = φ ∘ N(A ↦ θ(A))`. -/
theorem exEquiv_map (θ : ⦋m⦌ ⟶ ⦋n⦌) (φ : (SSet.ex.obj X) _⦋n⦌) :
    exEquiv X m ((SSet.ex.obj X).map θ.op φ) = (exEquiv X n φ).comp (Face.map θ.toOrderHom) := by
  have h : (⟨Face.chainIso.{u} n, (Face.chainIso n).monotone⟩ : Face n →o _).comp
      (Face.map θ.toOrderHom) = (PartialOrder.NonemptyFiniteChains.orderHomMap
        (SimplexCategory.toPartOrd.{u}.map θ).hom).comp
          ⟨Face.chainIso.{u} m, (Face.chainIso m).monotone⟩ :=
    OrderHom.ext _ _ (funext fun A => Face.chainIso_map θ A)
  exact (congrArg ((NerveMap.homEquiv _ X).symm φ.down).comp h).symm

/-- A map `g : X → Y` acts on the simplices of `Ex X` by `φ ↦ g ∘ φ`. -/
theorem exEquiv_app (g : X ⟶ Y) (φ : (SSet.ex.obj X) _⦋n⦌) :
    exEquiv Y n ((SSet.ex.map g).app _ φ) = (exEquiv X n φ).map g := rfl

theorem map_exEquiv_symm (θ : ⦋m⦌ ⟶ ⦋n⦌) (φ : NerveMap (Face n) X) :
    (SSet.ex.obj X).map θ.op ((exEquiv X n).symm φ) =
      (exEquiv X m).symm (φ.comp (Face.map θ.toOrderHom)) := by
  rw [Equiv.eq_symm_apply, exEquiv_map, Equiv.apply_symm_apply]

/-- The face `d_i φ` is `φ ∘ N(A ↦ δ_i(A))`. -/
theorem exEquiv_δ (i : Fin (n + 2)) (φ : (SSet.ex.obj X) _⦋n + 1⦌) :
    exEquiv X n ((SSet.ex.obj X).δ i φ) = (exEquiv X (n + 1) φ).comp (Face.map i.succAbove) :=
  exEquiv_map (SimplexCategory.δ i) φ

/-- The degeneracy `s_i φ` is `φ ∘ N(A ↦ σ_i(A))`. -/
theorem exEquiv_σ (i : Fin (n + 1)) (φ : (SSet.ex.obj X) _⦋n⦌) :
    exEquiv X (n + 1) ((SSet.ex.obj X).σ i φ) = (exEquiv X n φ).comp (Face.map i.predAbove) :=
  exEquiv_map (SimplexCategory.σ i) φ

/-- Two simplices of `Ex X` are equal if they have the same values on all chains of `P[n]`. -/
theorem ex_ext {φ ψ : (SSet.ex.obj X) _⦋n⦌} (h : ∀ (m : ℕ) (a : Fin (m + 1) →o Face n),
    (exEquiv X n φ).toFun a = (exEquiv X n ψ).toFun a) : φ = ψ :=
  (exEquiv X n).injective (NerveMap.ext (funext fun {m} => funext fun a => h m a))

end Simplices

/-! ### The map from `X` to `Ex X` -/

section LastVertex

variable {X Y : SSet.{u}} {m n : ℕ}

/-- The maps `x ↦ x ∘ N(max)` are compatible with the simplicial operators. -/
theorem ofSimplex_map_comp_max (θ : ⦋m⦌ ⟶ ⦋n⦌) (x : X _⦋n⦌) :
    (NerveMap.ofSimplex (X.map θ.op x)).comp Face.max =
      ((NerveMap.ofSimplex x).comp Face.max).comp (Face.map θ.toOrderHom) := by
  have h : θ.toOrderHom.comp Face.max = Face.max.comp (Face.map θ.toOrderHom) :=
    OrderHom.ext _ _ (funext fun A => (Face.max_map θ.toOrderHom A).symm)
  rw [NerveMap.ofSimplex_map]
  exact congrArg (NerveMap.ofSimplex x).comp h

/-- The last vertex map `j_X : X → Ex X`, as a natural transformation. An `n`-simplex `x` of `X` is
sent to `x ∘ N(max)`, where `max : P[n] → {0, …, n}` is the map `A ↦ max A`. So `j_X` is induced by
the last vertex maps `N(P[n]) → Δ[n]` of the simplices. -/
def toEx : 𝟭 SSet.{u} ⟶ SSet.ex where
  app X :=
    { app := fun n => ↾fun x => (exEquiv X n.unop.len).symm ((NerveMap.ofSimplex x).comp Face.max)
      naturality := fun n m f => by
        ext x
        exact (congrArg (exEquiv X m.unop.len).symm (ofSimplex_map_comp_max f.unop x)).trans
          (map_exEquiv_symm f.unop _).symm }
  naturality X Y g := by
    ext n x
    refine (exEquiv Y n.unop.len).injective (((exEquiv Y n.unop.len).apply_symm_apply _).trans ?_)
    refine Eq.trans ?_ (exEquiv_app g _).symm
    refine Eq.trans ?_ (congrArg (fun φ => NerveMap.map φ g)
      ((exEquiv X n.unop.len).apply_symm_apply _).symm)
    exact congrArg (fun φ => NerveMap.comp φ Face.max) (NerveMap.ofSimplex_app g x)

/-- The simplex `j_X(x)` is the map `x ∘ N(max)`. -/
theorem exEquiv_toEx (x : X _⦋n⦌) :
    exEquiv X n ((toEx.app X).app _ x) = (NerveMap.ofSimplex x).comp Face.max :=
  (exEquiv X n).apply_symm_apply _

/-- On the chain `{0} ⊆ {0, 1} ⊆ ⋯ ⊆ {0, …, n}` the simplex `j_X(x)` has the value `x`. -/
theorem exEquiv_toEx_low (x : X _⦋n⦌) :
    (exEquiv X n ((toEx.app X).app _ x)).toFun Face.low = x := by
  rw [exEquiv_toEx, NerveMap.comp_toFun, Face.max_comp_low, NerveMap.ofSimplex_toFun_id]

/-- The map `j_X : X → Ex X` is a monomorphism. -/
instance mono_toEx (X : SSet.{u}) : Mono (toEx.app X) := by
  have (n : SimplexCategoryᵒᵖ) : Mono ((toEx.app X).app n) := by
    refine (mono_iff_injective _).mpr fun x y h => ?_
    have h' := congrArg (fun φ => (exEquiv X n.unop.len φ).toFun Face.low) h
    exact (exEquiv_toEx_low x).symm.trans (h'.trans (exEquiv_toEx_low y))
  exact NatTrans.mono_of_mono_app _

/-- A simplex `φ` of `Ex X` is in the image of `j_X` if and only if it does not change under the
composition with the map `A ↦ {0, …, max A}`. -/
theorem mem_range_toEx_iff (φ : (SSet.ex.obj X) _⦋n⦌) :
    φ ∈ (SSet.Subcomplex.range (toEx.app X)).obj (op ⦋n⦌) ↔
      (exEquiv X n φ).comp (Face.low.comp Face.max) = exEquiv X n φ := by
  constructor
  · rintro ⟨x, rfl⟩
    have h : (Face.max.comp (Face.low.comp Face.max) : Face n →o Fin (n + 1)) = Face.max :=
      OrderHom.ext _ _ (funext fun A => Face.max_low _)
    refine (congrArg (fun φ => NerveMap.comp φ _) (exEquiv_toEx x)).trans
      (Eq.trans ?_ (exEquiv_toEx x).symm)
    exact congrArg (NerveMap.ofSimplex x).comp h
  · intro h
    refine ⟨(exEquiv X n φ).toFun Face.low, (exEquiv X n).injective ?_⟩
    refine (exEquiv_toEx _).trans (Eq.trans ?_ h)
    exact congrArg (fun φ => NerveMap.comp φ Face.max)
      (NerveMap.ofSimplex_toFun_self ((exEquiv X n φ).comp Face.low))

/-- The map `j_X : X → Ex X` is bijective on vertices. -/
theorem toEx_app_zero_bijective (X : SSet.{u}) :
    Function.Bijective ((toEx.app X).app (op ⦋0⦌)) := by
  refine ⟨(mono_iff_injective _).mp inferInstance, fun φ => (mem_range_toEx_iff φ).mpr ?_⟩
  have h : (Face.low.comp Face.max : Face 0 →o Face 0) = OrderHom.id :=
    OrderHom.ext _ _ (funext fun A => by
      have hA (B : Face 0) : B.1 = Finset.univ := by
        obtain ⟨i, hi⟩ := B.2
        refine Finset.eq_univ_of_forall fun j => ?_
        rwa [show j = i from Fin.ext (by lia)]
      exact Subtype.ext ((hA _).trans (hA A).symm))
  exact (congrArg (exEquiv X 0 φ).comp h).trans (NerveMap.comp_id _)

end LastVertex

/-! ### Constant simplicial sets -/

section Constant

variable {X Y : SSet.{u}} {m n : ℕ}

/-- A simplicial set is constant if all its simplicial operators are bijective. By
`isConstant_iff` this means that it is isomorphic to a constant functor. -/
def IsConstant (X : SSet.{u}) : Prop :=
  ∀ ⦃m n : ℕ⦄ (θ : ⦋m⦌ ⟶ ⦋n⦌), Function.Bijective (X.map θ.op)

theorem isConstant_const (S : Type u) : IsConstant ((SimplicialObject.const (Type u)).obj S) :=
  fun _ _ _ => Function.bijective_id

theorem IsConstant.of_iso (e : X ≅ Y) (hX : IsConstant X) : IsConstant Y := by
  intro m n θ
  have h : Y.map θ.op = e.inv.app _ ≫ X.map θ.op ≫ e.hom.app _ := by
    rw [e.hom.naturality, ← Category.assoc, Iso.inv_hom_id_app, Category.id_comp]
  have h₁ : Function.Bijective (e.inv.app (op ⦋n⦌)) := (isIso_iff_bijective _).mp inferInstance
  have h₂ : Function.Bijective (e.hom.app (op ⦋m⦌)) := (isIso_iff_bijective _).mp inferInstance
  rw [h]
  exact (h₂.comp (hX θ)).comp h₁

/-- A constant simplicial set is isomorphic to the constant functor with its set of vertices as
value. The isomorphism sends a vertex to its degeneracies. -/
def IsConstant.isoConst (hX : IsConstant X) :
    (SimplicialObject.const (Type u)).obj (X _⦋0⦌) ≅ X :=
  have (n : SimplexCategoryᵒᵖ) : IsIso (X.map (SimplexCategory.const n.unop ⦋0⦌ 0).op) :=
    (isIso_iff_bijective _).mpr (hX _)
  NatIso.ofComponents (fun n => asIso (X.map (SimplexCategory.const n.unop ⦋0⦌ 0).op))
    fun {n _} f => (Category.id_comp _).trans
      (X.map_comp (SimplexCategory.const n.unop ⦋0⦌ 0).op f)

/-- A simplicial set is constant if and only if it is isomorphic to a constant functor. -/
theorem isConstant_iff :
    IsConstant X ↔ ∃ S : Type u, Nonempty (X ≅ (SimplicialObject.const (Type u)).obj S) :=
  ⟨fun hX => ⟨_, ⟨hX.isoConst.symm⟩⟩, fun ⟨S, ⟨e⟩⟩ => (isConstant_const S).of_iso e.symm⟩

/-- In a constant simplicial set two simplicial operators with the same source and target agree. -/
theorem IsConstant.map_eq (hX : IsConstant X) (θ θ' : ⦋m⦌ ⟶ ⦋n⦌) (x : X _⦋n⦌) :
    X.map θ.op x = X.map θ'.op x := by
  obtain ⟨y, rfl⟩ := (hX (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0)).2 x
  rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp]
  exact congrArg (fun f : ⦋m⦌ ⟶ ⦋0⦌ => X.map f.op y) (Subsingleton.elim _ _)

/-- Let `X` be constant, and let `Q` be a preordered set with a greatest element. Then for every `m`
a map `N(Q) → X` has the same value on all chains `a 0 ≤ ⋯ ≤ a m`. -/
theorem IsConstant.toFun_eq {Q : Type v} [Preorder Q] (hX : IsConstant X) (φ : NerveMap Q X)
    {t : Q} (ht : ∀ q, q ≤ t) (a b : Fin (m + 1) →o Q) : φ.toFun a = φ.toFun b := by
  have vertex (q : Q) :
      φ.toFun (OrderHom.const (Fin 1) q) = φ.toFun (OrderHom.const (Fin 1) t) := by
    let e : Fin 2 →o Q := ⟨![q, t], by
      intro i j h
      fin_cases i <;> fin_cases j <;> simp_all⟩
    have h (i : Fin 2) : φ.toFun (OrderHom.const (Fin 1) (e i)) =
        X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op (φ.toFun e) :=
      (φ.toFun_comp (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) e)
    exact (h 0).trans ((hX.map_eq _ _ _).trans (h 1).symm)
  have first (c : Fin (m + 1) →o Q) : X.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ 0).op (φ.toFun c) =
      φ.toFun (OrderHom.const (Fin 1) t) :=
    (φ.toFun_comp (SimplexCategory.const ⦋0⦌ ⦋m⦌ 0) c).symm.trans (vertex (c 0))
  exact (hX (SimplexCategory.const ⦋0⦌ ⦋m⦌ 0)).1 ((first a).trans (first b).symm)

/-- For a constant simplicial set `X` the map `j_X : X → Ex X` is an isomorphism. The reason is that
the nerve of `P[n]` is connected. -/
theorem isIso_toEx_of_isConstant (hX : IsConstant X) : IsIso (toEx.app X) := by
  have (n : SimplexCategoryᵒᵖ) : IsIso ((toEx.app X).app n) := by
    refine (isIso_iff_bijective _).mpr ⟨(mono_iff_injective _).mp inferInstance, fun φ => ?_⟩
    refine (mem_range_toEx_iff (n := n.unop.len) φ).mpr
      (NerveMap.ext (funext fun {m} => funext fun a => ?_))
    exact hX.toFun_eq (exEquiv X n.unop.len φ) (t := (⟨Finset.univ, Finset.univ_nonempty⟩ : Face _))
      (fun A => Finset.subset_univ A.1) _ _
  exact NatIso.isIso_of_isIso_app _

/-- If `X` is constant, then `Ex X` is constant. -/
theorem IsConstant.ex (hX : IsConstant X) : IsConstant (SSet.ex.obj X) :=
  have := isIso_toEx_of_isConstant hX
  hX.of_iso (asIso (toEx.app X))

end Constant

/-! ### Limits and filtered colimits -/

section Colimits

/-- The nerve of a finite partially ordered set has finitely many nondegenerate simplices. -/
theorem finite_nerve (Q : Type u) [PartialOrder Q] [Finite Q] : (nerve Q).Finite := by
  have : Fintype Q := Fintype.ofFinite Q
  have : (nerve Q).HasDimensionLT (Fintype.card Q) := by
    refine ⟨fun n hn => ?_⟩
    ext s
    simp only [Set.top_eq_univ, Set.mem_univ, iff_true]
    by_contra h
    have h' := Fintype.card_le_of_injective _
      ((PartialOrder.mem_nerve_nonDegenerate_iff_injective s).mp h)
    simp at h'
    lia
  refine SSet.finite_of_hasDimensionLT _ (Fintype.card Q) fun n _ => ?_
  have : Finite ((nerve Q) _⦋n⦌) :=
    Finite.of_injective (β := Fin (n + 1) → Q) (fun s => s.obj) fun s t h => nerve.ext_of_isThin h
  infer_instance

/-- The subdivision `Sd Δ[n]` is a finite simplicial set, for every object `n` of the simplex
category. -/
instance finite_sd (n : SimplexCategory) : (SimplexCategory.sd.{u}.obj n).Finite := by
  have : Finite (PartialOrder.NonemptyFiniteChains (ULift.{u} (Fin (n.len + 1)))) :=
    Finite.of_injective (fun C => C.finset) fun C D h => PartialOrder.NonemptyFiniteChains.ext h
  exact finite_nerve (PartialOrder.NonemptyFiniteChains (ULift.{u} (Fin (n.len + 1))))

/-- The functor `Ex` preserves filtered colimits: a map from the finite simplicial set `N(P[n])` to
a filtered colimit factors through one of the terms, and two such factorizations agree in a later
term. The index categories are the filtered categories in the universe of the simplicial sets. -/
instance preservesFilteredColimits_ex : PreservesFilteredColimits SSet.ex.{u} where
  preserves_filtered_colimits J _ _ := preservesColimitsOfShape_of_evaluation _ _ fun n => by
    have : PreservesFilteredColimits
        (coyoneda.obj (op (SimplexCategory.sd.{u}.obj ⦋n.unop.len⦌))) :=
      isFinitelyPresentable_iff_preservesFilteredColimits.mp inferInstance
    exact preservesColimitsOfShape_of_natIso
      (F := coyoneda.obj (op (SimplexCategory.sd.{u}.obj ⦋n.unop.len⦌)))
      (NatIso.ofComponents (fun X => Equiv.ulift.symm.toIso))

/-- The functor `Ex` preserves colimits of sequences. -/
instance preservesColimitsOfShape_nat_ex : PreservesColimitsOfShape ℕ SSet.ex.{u} :=
  have := preservesSmallestFilteredColimits_of_preservesFilteredColimits SSet.ex.{u}
  inferInstance

/-- The functor `Ex` is a right adjoint, so it preserves all limits. -/
theorem preservesLimits_ex : PreservesLimits SSet.ex.{u} := inferInstance

end Colimits

/-! ### Homotopies -/

section Homotopies

variable (F : SSet.{u} ⥤ SSet.{u}) [PreservesFiniteProducts F] (η : 𝟭 SSet.{u} ⟶ F)
variable {X Y X' Y' : SSet.{u}} {f g : X ⟶ Y}

/-- Let `F` be a functor which preserves finite products, with a natural map `η : X → F X`. The map
`F X × Δ[1] → F X × F Δ[1] ≅ F (X × Δ[1])`, which is used to apply `F` to homotopies. -/
def cylinderMap (X : SSet.{u}) : F.obj X ⊗ Δ[1] ⟶ F.obj (X ⊗ Δ[1]) :=
  F.obj X ◁ η.app Δ[1] ≫ inv (CartesianMonoidalCategory.prodComparison F X Δ[1])

theorem cylinderMap_comp_prodComparison (X : SSet.{u}) :
    cylinderMap F η X ≫ CartesianMonoidalCategory.prodComparison F X Δ[1] =
      F.obj X ◁ η.app Δ[1] := by
  rw [cylinderMap, Category.assoc, IsIso.inv_hom_id, Category.comp_id]

/-- The functor `F` and the natural map `η` are compatible with constant maps: the image under `F`
of the constant map with the value `v` is the constant map with the value `η(v)`. -/
theorem const_comp_app (X : SSet.{u}) (v : Y _⦋0⦌) :
    (SSet.const v : F.obj X ⟶ Y) ≫ η.app Y = F.map (SSet.const v) := by
  have hT : IsTerminal (F.obj Δ[0]) :=
    IsTerminal.isTerminalObj F _ SSet.stdSimplex.isTerminalObj₀
  let w : Δ[0] ⟶ Y := SSet.const v
  have h (Z : SSet.{u}) : (SSet.const v : Z ⟶ Y) =
      SSet.stdSimplex.isTerminalObj₀.from Z ≫ w := rfl
  rw [h, h, Category.assoc, F.map_comp]
  have hw : w ≫ η.app Y = η.app Δ[0] ≫ F.map w := η.naturality w
  rw [hw, ← Category.assoc]
  exact congrArg (fun a => a ≫ F.map w) (hT.hom_ext _ _)

theorem ι₀_comp_cylinderMap (X : SSet.{u}) :
    SSet.ι₀ ≫ cylinderMap F η X = F.map SSet.ι₀ := by
  rw [← cancel_mono (CartesianMonoidalCategory.prodComparison F X Δ[1]), Category.assoc,
    cylinderMap_comp_prodComparison]
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · simp [← F.map_comp]
  · simp [← F.map_comp, const_comp_app F η]

theorem ι₁_comp_cylinderMap (X : SSet.{u}) :
    SSet.ι₁ ≫ cylinderMap F η X = F.map SSet.ι₁ := by
  rw [← cancel_mono (CartesianMonoidalCategory.prodComparison F X Δ[1]), Category.assoc,
    cylinderMap_comp_prodComparison]
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · simp [← F.map_comp]
  · simp [← F.map_comp, const_comp_app F η]

/-- A homotopy `H : X × Δ[1] → Y` from `f` to `g` gives the homotopy
`F X × Δ[1] → F X × F Δ[1] ≅ F (X × Δ[1]) → F Y` from `F f` to `F g`. -/
def mapHomotopy (H : SSet.Homotopy f g) : SSet.Homotopy (F.map f) (F.map g) where
  h := cylinderMap F η X ≫ F.map H.h
  h₀ := by
    rw [← Category.assoc, ι₀_comp_cylinderMap, ← F.map_comp, H.h₀]
    rfl
  h₁ := by
    rw [← Category.assoc, ι₁_comp_cylinderMap, ← F.map_comp, H.h₁]
    rfl
  rel := by
    ext n x
    exact False.elim x.1.property

/-- On the image of `X` the map `F X × Δ[1] → F (X × Δ[1])` is the natural map of `X × Δ[1]`. -/
theorem app_whiskerRight_comp_cylinderMap (X : SSet.{u}) :
    η.app X ▷ Δ[1] ≫ cylinderMap F η X = η.app (X ⊗ Δ[1]) := by
  rw [← cancel_mono (CartesianMonoidalCategory.prodComparison F X Δ[1]), Category.assoc,
    cylinderMap_comp_prodComparison]
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · simpa using η.naturality (fst X Δ[1])
  · simpa using η.naturality (snd X Δ[1])

/-- The homotopy from `F f` to `F g` extends the given homotopy from `f` to `g` along the natural
maps `X → F X` and `Y → F Y`. -/
theorem app_whiskerRight_comp_mapHomotopy (H : SSet.Homotopy f g) :
    η.app X ▷ Δ[1] ≫ (mapHomotopy F η H).h = H.h ≫ η.app Y := by
  change η.app X ▷ Δ[1] ≫ cylinderMap F η X ≫ F.map H.h = _
  rw [← Category.assoc, app_whiskerRight_comp_cylinderMap]
  exact (η.naturality H.h).symm

theorem map_whiskerRight_comp_cylinderMap (a : X ⟶ X') :
    F.map a ▷ Δ[1] ≫ cylinderMap F η X' = cylinderMap F η X ≫ F.map (a ▷ Δ[1]) := by
  rw [← cancel_mono (CartesianMonoidalCategory.prodComparison F X' Δ[1]), Category.assoc,
    cylinderMap_comp_prodComparison, Category.assoc, prodComparison_natural_whiskerRight,
    ← Category.assoc, cylinderMap_comp_prodComparison]
  exact (whisker_exchange (F.map a) (η.app Δ[1])).symm

/-- The homotopy from `F f` to `F g` is natural: a map between two homotopies gives a map between
their images. -/
theorem map_whiskerRight_comp_mapHomotopy {f' g' : X' ⟶ Y'} (H : SSet.Homotopy f g)
    (H' : SSet.Homotopy f' g') (a : X ⟶ X') (b : Y ⟶ Y') (h : a ▷ Δ[1] ≫ H'.h = H.h ≫ b) :
    F.map a ▷ Δ[1] ≫ (mapHomotopy F η H').h = (mapHomotopy F η H).h ≫ F.map b := by
  change F.map a ▷ Δ[1] ≫ cylinderMap F η X' ≫ F.map H'.h = (cylinderMap F η X ≫ F.map H.h) ≫ _
  rw [← Category.assoc, map_whiskerRight_comp_cylinderMap, Category.assoc, ← F.map_comp, h,
    F.map_comp, Category.assoc]

include η in
/-- The functor `F` sends maps with an inverse up to homotopy to such maps. Here the homotopies go
from the compositions to the identities. -/
theorem exists_homotopyInverse_map {f : X ⟶ Y}
    (h : ∃ g : Y ⟶ X, Nonempty (SSet.Homotopy (f ≫ g) (𝟙 X)) ∧
      Nonempty (SSet.Homotopy (g ≫ f) (𝟙 Y))) :
    ∃ g : F.obj Y ⟶ F.obj X, Nonempty (SSet.Homotopy (F.map f ≫ g) (𝟙 (F.obj X))) ∧
      Nonempty (SSet.Homotopy (g ≫ F.map f) (𝟙 (F.obj Y))) := by
  obtain ⟨g, ⟨H⟩, ⟨K⟩⟩ := h
  refine ⟨F.map g, ?_, ?_⟩
  · rw [← F.map_comp, ← F.map_id]
    exact ⟨mapHomotopy F η H⟩
  · rw [← F.map_comp, ← F.map_id]
    exact ⟨mapHomotopy F η K⟩

include η in
/-- The functor `F` sends homotopic maps to homotopic maps. -/
theorem _root_.GlobalResolutions.WeakHomotopy.Homotopic.map (h : Homotopic f g) :
    Homotopic (F.map f) (F.map g) := by
  induction h with
  | rel a b h => exact .of_homotopy (h.map fun H => mapHomotopy F η H)
  | refl a => exact .refl _
  | symm a b _ h => exact h.symm
  | trans a b c _ _ h h' => exact h.trans h'

include η in
/-- The functor `F` sends simplicial homotopy equivalences to simplicial homotopy equivalences. -/
theorem _root_.GlobalResolutions.WeakHomotopy.IsHomotopyEquivalence.map {f : X ⟶ Y}
    (h : IsHomotopyEquivalence f) : IsHomotopyEquivalence (F.map f) := by
  obtain ⟨g, h, h'⟩ := h
  refine ⟨F.map g, ?_, ?_⟩
  · rw [← F.map_comp, ← F.map_id]
    exact h.map F η
  · rw [← F.map_comp, ← F.map_id]
    exact h'.map F η

/-- A homotopy from `f` to `g` gives a homotopy from `Ex f` to `Ex g`. By `exHomotopy_apply` it
sends `φ : N(P[n]) → X` and `τ : {0, …, n} → {0, 1}` to the map with the values
`H(φ(a), τ ∘ max ∘ a)`. -/
def exHomotopy (H : SSet.Homotopy f g) : SSet.Homotopy (SSet.ex.map f) (SSet.ex.map g) :=
  mapHomotopy SSet.ex toEx H

/-- The values of the homotopy on `Ex X`. -/
theorem exHomotopy_apply (H : SSet.Homotopy f g) {n m : ℕ} (φ : (SSet.ex.obj X) _⦋n⦌)
    (τ : (Δ[1] : SSet.{u}) _⦋n⦌) (a : Fin (m + 1) →o Face n) :
    (exEquiv Y n ((exHomotopy H).h.app (op ⦋n⦌) (φ, τ))).toFun a =
      H.h.app (op ⦋m⦌) ((exEquiv X n φ).toFun a,
        (Δ[1] : SSet.{u}).map (SimplexCategory.mkHom (Face.max.comp a)).op τ) := by
  let z : NerveMap (Face n) (X ⊗ Δ[1]) :=
    { toFun := fun b => ((exEquiv X n φ).toFun b, ((NerveMap.ofSimplex τ).comp Face.max).toFun b)
      toFun_comp := fun θ b => Prod.ext ((exEquiv X n φ).toFun_comp θ b)
        (((NerveMap.ofSimplex τ).comp Face.max).toFun_comp θ b) }
  have h : (cylinderMap SSet.ex toEx X).app (op ⦋n⦌) (φ, τ) = (exEquiv (X ⊗ Δ[1]) n).symm z := by
    have hp : Function.Injective
        ((CartesianMonoidalCategory.prodComparison SSet.ex X Δ[1]).app (op ⦋n⦌)) :=
      ((isIso_iff_bijective _).mp inferInstance).1
    have h₁ : φ = (SSet.ex.map (fst X Δ[1])).app (op ⦋n⦌) ((exEquiv (X ⊗ Δ[1]) n).symm z) := by
      refine (exEquiv X n).injective ?_
      rw [exEquiv_app, Equiv.apply_symm_apply]
      rfl
    have h₂ : (toEx.app Δ[1]).app (op ⦋n⦌) τ =
        (SSet.ex.map (snd X Δ[1])).app (op ⦋n⦌) ((exEquiv (X ⊗ Δ[1]) n).symm z) := by
      refine (exEquiv Δ[1] n).injective ?_
      rw [exEquiv_app, Equiv.apply_symm_apply]
      exact exEquiv_toEx τ
    have e := NatTrans.congr_app (cylinderMap_comp_prodComparison SSet.ex toEx X) (op ⦋n⦌)
    let w : (SSet.ex.obj X ⊗ Δ[1] : SSet.{u}) _⦋n⦌ := (φ, τ)
    have h₃ : (SSet.ex.obj X ◁ toEx.app Δ[1]).app (op ⦋n⦌) w =
        (CartesianMonoidalCategory.prodComparison SSet.ex X Δ[1]).app (op ⦋n⦌)
          ((exEquiv (X ⊗ Δ[1]) n).symm z) := Prod.ext h₁ h₂
    exact hp ((ConcreteCategory.congr_hom e w).trans h₃)
  have h' := congrArg (fun w => (exEquiv Y n ((SSet.ex.map H.h).app (op ⦋n⦌) w)).toFun a) h
  refine h'.trans ?_
  rw [exEquiv_app, NerveMap.map_toFun, Equiv.apply_symm_apply]
  rfl

end Homotopies

end GlobalResolutions.KanEx
