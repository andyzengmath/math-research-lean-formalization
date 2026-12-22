module

public import Mathlib.AlgebraicTopology.SimplicialNerve

@[expose] public section

/-!
# Simplexwise composition in a simplicial category

These are the enriched category laws evaluated at an arbitrary simplex.
The transport lemmas keep track of object labels when two faces agree.
-/

open CategoryTheory CategoryTheory.SimplicialCategory MonoidalCategory

namespace GlobalResolutions.Coherent

universe v u w

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]
    {A B D E : C} {m n : SimplexCategoryᵒᵖ}

def unitAt (A : C) (m : SimplexCategoryᵒᵖ) : (sHom A A).obj m :=
  (eId SSet A).app m PUnit.unit

def compose (x : (sHom A B).obj m) (y : (sHom B D).obj m) : (sHom A D).obj m :=
  (sHomComp A B D).app m (x, y)

theorem unit_compose (x : (sHom A B).obj m) : compose (unitAt A m) x = x :=
  congr($(e_id_comp SSet A B).app m x)

theorem compose_unit (x : (sHom A B).obj m) : compose x (unitAt B m) = x :=
  congr($(e_comp_id SSet A B).app m x)

theorem compose_assoc (x : (sHom A B).obj m) (y : (sHom B D).obj m)
    (z : (sHom D E).obj m) :
    compose (compose x y) z = compose x (compose y z) :=
  congr($(e_assoc SSet A B D E).app m (x, y, z))

theorem map_compose (θ : m ⟶ n) (x : (sHom A B).obj m) (y : (sHom B D).obj m) :
    (sHom A D).map θ (compose x y) =
      compose ((sHom A B).map θ x) ((sHom B D).map θ y) :=
  congr($(((sHomComp A B D).naturality θ).symm) (x, y))

theorem map_unitAt (θ : m ⟶ n) (A : C) :
    (sHom A A).map θ (unitAt A m) = unitAt A n :=
  ((eId SSet A).naturality_apply θ PUnit.unit).symm

section Transport

variable {A' B' D' : C}

def castValue (ha : A = A') (hb : B = B') (x : (sHom A B).obj m) :
    (sHom A' B').obj m :=
  (eqToHom (show sHom A B = sHom A' B' by rw [ha, hb])).app m x

theorem cast_heq (ha : A = A') (hb : B = B') (x : (sHom A B).obj m) :
    HEq (castValue ha hb x) x := by
  subst A' B'
  rfl

theorem compose_heq (ha : A = A') (hb : B = B') (hd : D = D')
    {x : (sHom A B).obj m} {x' : (sHom A' B').obj m}
    {y : (sHom B D).obj m} {y' : (sHom B' D').obj m}
    (hx : HEq x x') (hy : HEq y y') : HEq (compose x y) (compose x' y') := by
  subst A' B' D'
  rw [eq_of_heq hx, eq_of_heq hy]

theorem unitAt_heq (m : SimplexCategoryᵒᵖ) (ha : A = A') :
    HEq (unitAt A m) (unitAt A' m) := by subst A'; rfl

theorem map_heq (θ : m ⟶ n) (ha : A = A') (hb : B = B')
    {x : (sHom A B).obj m} {x' : (sHom A' B').obj m} (hx : HEq x x') :
    HEq ((sHom A B).map θ x) ((sHom A' B').map θ x') := by
  subst A' B'
  rw [eq_of_heq hx]

end Transport

variable {L : Type w} [Category.{v} L] [SimplicialCategory L]

theorem enriched_ext {F G : EnrichedFunctor SSet L C}
    (ho : ∀ i, F.obj i = G.obj i)
    (hm : ∀ i j m (p : (sHom i j).obj m),
      HEq ((F.map i j).app m p) ((G.map i j).app m p)) : F = G := by
  refine EnrichedFunctor.ext SSet ho ?_
  intro i j
  ext m p
  exact eq_of_heq ((cast_heq (ho i) (ho j) ((F.map i j).app m p)).trans (hm i j m p))

def constantFunctor (L : Type w) [Category.{v} L] [SimplicialCategory L]
    (A : C) : EnrichedFunctor SSet L C where
  obj _ := A
  map _ _ :=
    { app m := ↾fun _ => unitAt A m
      naturality := by intro m n θ; ext; exact (map_unitAt θ A).symm }
  map_id _ := by
    ext m t
    cases t
    rfl
  map_comp _ _ _ := by
    ext m _
    exact (unit_compose (unitAt A m)).symm

end GlobalResolutions.Coherent
