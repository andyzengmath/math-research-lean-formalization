module

public import GlobalResolutions.Sign
public import GlobalResolutions.TwoOfSix
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.ShortComplex.Abelian

/-!
# Differential graded categories and quasi-equivalences

A differential graded category over a commutative ring `k` has a cochain complex of `k`-modules
`Hom(A, B)` for any two objects, and an associative composition with units such that
`d(β ∘ α) = dβ ∘ α + (-1)^m β ∘ dα` for a morphism `β` of degree `m`. The composition is given on
homogeneous morphisms. A morphism `u` is closed if `du = 0`.

A dg functor is a quasi-equivalence if it induces quasi-isomorphisms on all complexes of morphisms
and if each object of the target is isomorphic, in the homotopy category, to an object in the image.
We prove the criterion which is used for pull-backs along homotopy equivalences. A homotopy from a
dg functor `F` to a dg functor `G` consists of closed isomorphisms `u_A : F(A) → G(A)` of degree
zero and of maps `h` of degree `-1` with `d h(α) + h(d α) = u_B ∘ F(α) - G(α) ∘ u_A`. It is not
required that `u` is natural. Then `G`, followed by the conjugation with `u`, is chain homotopic to
`F` on each complex of morphisms. If `F : C → D` and `G : D → C` are dg functors such that both
composites are homotopic to the identity functors, then `F` is a quasi-equivalence, and its maps on
the complexes of morphisms are even chain homotopy equivalences. No compatibility of the two
homotopies is needed, because one can use the two-out-of-six property.

## Main definitions

* `DGCategory`: dg categories over `k`. The complexes of morphisms are `DGCategory.homComplex`.
* `DGCategory.ClosedIso`: closed isomorphisms of degree zero.
* `DGCategory.HomotopyEquivalent`: isomorphic objects of the homotopy category.
* `DGCategory.induced`: the dg category which is induced by a map to the objects of a dg category.
* `DGFunctor`, `DGFunctor.IsQuasiEquivalence`, `DGFunctor.IsIsomorphism`: dg functors,
  quasi-equivalences and isomorphisms of dg categories.
* `DGFunctor.Homotopy`: homotopies between dg functors.
* `DGFunctor.restrict`: the restriction of a dg functor to full subcategories. A full subcategory is
  the subtype of the objects with a given property.

## Main results

* `DGFunctor.Homotopy.toHomotopy`: a homotopy of dg functors gives chain homotopies on the complexes
  of morphisms.
* `DGFunctor.homotopyEquivalences_map`, `DGFunctor.isQuasiEquivalence_of_homotopies`: the criterion.
* `DGFunctor.isQuasiEquivalence_restrict`: the criterion for full subcategories.
* `DGFunctor.IsQuasiEquivalence.of_isomorphisms`: a dg functor which corresponds to a
  quasi-equivalence under isomorphisms of dg categories is a quasi-equivalence.
-/

@[expose] public section

open CategoryTheory HomologicalComplex

noncomputable section

namespace GlobalResolutions

universe v w u u' u'' u₁ u₂

/-- A differential graded category over the commutative ring `k` with the set of objects `C`. -/
class DGCategory (k : Type w) [CommRing k] (C : Type u) where
  /-- The complex of the morphisms from `A` to `B`. The elements of its term with the index `n` are
  the morphisms of degree `n`. -/
  homComplex (k) (A B : C) : CochainComplex (ModuleCat.{v} k) ℤ
  /-- The composition `β ∘ α` of the morphisms `α : A → B` of degree `n` and `β : B → D` of degree
  `m`. It is bilinear and has the degree `m + n`. -/
  comp {A B D : C} {m n l : ℤ} (h : m + n = l) :
    (homComplex B D).X m →ₗ[k] (homComplex A B).X n →ₗ[k] (homComplex A D).X l
  /-- The identity morphism of `A`. It has the degree zero. -/
  one (k) (A : C) : (homComplex A A).X 0
  /-- The composition is associative. -/
  assoc {A B D E : C} {m n l : ℤ} (γ : (homComplex D E).X m) (β : (homComplex B D).X n)
    (α : (homComplex A B).X l) :
    comp rfl (comp rfl γ β) α = comp (add_assoc m n l).symm γ (comp rfl β α)
  /-- The identity morphism is a unit from the left. -/
  one_comp {A B : C} {n : ℤ} (α : (homComplex A B).X n) : comp (zero_add n) (one B) α = α
  /-- The identity morphism is a unit from the right. -/
  comp_one {A B : C} {n : ℤ} (α : (homComplex A B).X n) : comp (add_zero n) α (one A) = α
  /-- The Leibniz rule `d(β ∘ α) = dβ ∘ α + (-1)^m β ∘ dα` for `β` of degree `m`. -/
  leibniz {A B D : C} {m n : ℤ} (β : (homComplex B D).X m) (α : (homComplex A B).X n) :
    (homComplex A D).d (m + n) (m + n + 1) (comp rfl β α) =
      comp (add_right_comm m 1 n) ((homComplex B D).d m (m + 1) β) α +
        koszul m • comp (add_assoc m n 1).symm β ((homComplex A B).d n (n + 1) α)

namespace DGCategory

variable {k : Type w} [CommRing k] {C : Type u} [DGCategory.{v} k C] {A B D E : C}

/-- Associativity, with arbitrary names of the degrees. -/
theorem comp_assoc {m n l i j t : ℤ} (hi : m + n = i) (hj : n + l = j) (ht : i + l = t)
    (ht' : m + j = t) (γ : (homComplex k D E).X m) (β : (homComplex k B D).X n)
    (α : (homComplex k A B).X l) :
    comp ht (comp hi γ β) α = comp ht' γ (comp hj β α) := by
  subst hi hj ht
  exact assoc γ β α

/-- The Leibniz rule, with arbitrary names of the degrees. -/
theorem d_comp {m m' n n' l l' : ℤ} (h : m + n = l) (hm : m + 1 = m') (hn : n + 1 = n')
    (h₁ : m' + n = l') (h₂ : m + n' = l') (β : (homComplex k B D).X m)
    (α : (homComplex k A B).X n) :
    (homComplex k A D).d l l' (comp h β α) =
      comp h₁ ((homComplex k B D).d m m' β) α +
        koszul m • comp h₂ β ((homComplex k A B).d n n' α) := by
  subst h hm hn
  obtain rfl : m + n + 1 = l' := by omega
  exact leibniz β α

/-- The identity morphisms are closed. -/
theorem d_one (A : C) : (homComplex k A A).d 0 1 (one k A) = 0 := by
  have h := d_comp (k := k) (add_zero 0) rfl rfl (add_zero 1) (zero_add 1) (one k A) (one k A)
  rw [one_comp, one_comp, comp_one, koszul_zero, one_smul] at h
  exact left_eq_add.mp h

/-- The composition with a closed morphism of degree zero from the left is a chain map. -/
def postcomp (A : C) (u : (homComplex k B D).X 0) (hu : (homComplex k B D).d 0 1 u = 0) :
    homComplex k A B ⟶ homComplex k A D where
  f n := ModuleCat.ofHom (comp (zero_add n) u)
  comm' i j hij := by
    ext α
    refine (d_comp (zero_add i) (zero_add 1) hij ((add_comm 1 i).trans hij) (zero_add j)
      u α).trans ?_
    rw [hu, map_zero, LinearMap.zero_apply, zero_add, koszul_zero, one_smul]
    rfl

/-- The composition with a closed morphism of degree zero from the right is a chain map. -/
def precomp (D : C) (u : (homComplex k A B).X 0) (hu : (homComplex k A B).d 0 1 u = 0) :
    homComplex k B D ⟶ homComplex k A D where
  f n := ModuleCat.ofHom ((comp (add_zero n)).flip u)
  comm' i j hij := by
    ext β
    refine (d_comp (add_zero i) hij (zero_add 1) (add_zero j) hij β u).trans ?_
    rw [hu, map_zero, smul_zero, add_zero]
    rfl

@[simp] theorem postcomp_apply {u : (homComplex k B D).X 0}
    (hu : (homComplex k B D).d 0 1 u = 0) (n : ℤ) (α : (homComplex k A B).X n) :
    (postcomp A u hu).f n α = comp (zero_add n) u α := rfl

@[simp] theorem precomp_apply {u : (homComplex k A B).X 0}
    (hu : (homComplex k A B).d 0 1 u = 0) (n : ℤ) (β : (homComplex k B D).X n) :
    (precomp D u hu).f n β = comp (add_zero n) β u := rfl

variable (k) in
/-- A closed isomorphism from `A` to `B`: closed morphisms of degree zero in both directions which
are inverse to each other. -/
structure ClosedIso (A B : C) where
  /-- The morphism from `A` to `B`. -/
  hom : (homComplex k A B).X 0
  /-- The inverse morphism from `B` to `A`. -/
  inv : (homComplex k B A).X 0
  /-- The morphism from `A` to `B` is closed. -/
  d_hom : (homComplex k A B).d 0 1 hom = 0
  /-- The inverse morphism is closed. -/
  d_inv : (homComplex k B A).d 0 1 inv = 0
  /-- The composite on `A` is the identity. -/
  inv_comp_hom : comp (add_zero 0) inv hom = one k A
  /-- The composite on `B` is the identity. -/
  hom_comp_inv : comp (add_zero 0) hom inv = one k B

namespace ClosedIso

/-- The identity as a closed isomorphism. -/
@[simps] def refl (A : C) : ClosedIso k A A where
  hom := one k A
  inv := one k A
  d_hom := d_one A
  d_inv := d_one A
  inv_comp_hom := one_comp _
  hom_comp_inv := one_comp _

/-- The inverse of a closed isomorphism. -/
@[simps] def symm (e : ClosedIso k A B) : ClosedIso k B A where
  hom := e.inv
  inv := e.hom
  d_hom := e.d_inv
  d_inv := e.d_hom
  inv_comp_hom := e.hom_comp_inv
  hom_comp_inv := e.inv_comp_hom

/-- A closed morphism `u` of degree zero with an inverse `v` of degree zero is a closed isomorphism.
The inverse is closed, because `0 = d(v ∘ u) = dv ∘ u` and hence `dv = (dv ∘ u) ∘ v = 0`. -/
@[simps] def ofInverse (u : (homComplex k A B).X 0) (v : (homComplex k B A).X 0)
    (hu : (homComplex k A B).d 0 1 u = 0) (hvu : comp (add_zero 0) v u = one k A)
    (huv : comp (add_zero 0) u v = one k B) : ClosedIso k A B where
  hom := u
  inv := v
  d_hom := hu
  d_inv := by
    have h := d_comp (k := k) (add_zero 0) (zero_add 1) (zero_add 1) (add_zero 1) (zero_add 1) v u
    rw [hvu, d_one, hu, map_zero, smul_zero, add_zero] at h
    rw [← comp_one ((homComplex k B A).d 0 1 v), ← huv,
      ← comp_assoc (add_zero 1) (add_zero 0) (add_zero 1) (add_zero 1)]
    exact (congrArg (fun x => comp (add_zero 1) x v) h.symm).trans
      (by rw [map_zero, LinearMap.zero_apply])
  inv_comp_hom := hvu
  hom_comp_inv := huv

theorem inv_comp_hom_comp (e : ClosedIso k A B) {n : ℤ} (α : (homComplex k D A).X n) :
    comp (zero_add n) e.inv (comp (zero_add n) e.hom α) = α := by
  rw [← comp_assoc (add_zero 0) (zero_add n) (zero_add n) (zero_add n), e.inv_comp_hom, one_comp]

theorem comp_inv_comp_hom (e : ClosedIso k A B) {n : ℤ} (β : (homComplex k A D).X n) :
    comp (add_zero n) (comp (add_zero n) β e.inv) e.hom = β := by
  rw [comp_assoc (add_zero n) (add_zero 0) (add_zero n) (add_zero n), e.inv_comp_hom, comp_one]

/-- The composition with a closed isomorphism from the left is an isomorphism of complexes. -/
@[simps] def postcompIso (A : C) (e : ClosedIso k B D) : homComplex k A B ≅ homComplex k A D where
  hom := postcomp A e.hom e.d_hom
  inv := postcomp A e.inv e.d_inv
  hom_inv_id := by
    ext n α
    exact e.inv_comp_hom_comp α
  inv_hom_id := by
    ext n α
    exact e.symm.inv_comp_hom_comp α

/-- The composition with a closed isomorphism from the right is an isomorphism of complexes. -/
@[simps] def precompIso (D : C) (e : ClosedIso k A B) : homComplex k B D ≅ homComplex k A D where
  hom := precomp D e.hom e.d_hom
  inv := precomp D e.inv e.d_inv
  hom_inv_id := by
    ext n β
    exact e.symm.comp_inv_comp_hom β
  inv_hom_id := by
    ext n β
    exact e.comp_inv_comp_hom β

/-- Closed isomorphisms `u : A → A'` and `v : B → B'` give the isomorphism of complexes
`ξ ↦ v⁻¹ ∘ ξ ∘ u` from the morphisms `A' → B'` to the morphisms `A → B`. -/
def conjugation {A A' B B' : C} (u : ClosedIso k A A') (v : ClosedIso k B B') :
    homComplex k A' B' ≅ homComplex k A B :=
  u.precompIso B' ≪≫ v.symm.postcompIso A

@[simp] theorem conjugation_hom_apply {A A' B B' : C} (u : ClosedIso k A A')
    (v : ClosedIso k B B') (n : ℤ) (ξ : (homComplex k A' B').X n) :
    (u.conjugation v).hom.f n ξ = comp (zero_add n) v.inv (comp (add_zero n) ξ u.hom) := rfl

end ClosedIso

variable (k) in
/-- Two objects are homotopy equivalent if they are isomorphic in the homotopy category: there are
closed morphisms `u : A → B` and `v : B → A` of degree zero such that `v ∘ u - 1` and `u ∘ v - 1`
are differentials of morphisms of degree `-1`. -/
def HomotopyEquivalent (A B : C) : Prop :=
  ∃ (u : (homComplex k A B).X 0) (v : (homComplex k B A).X 0),
    (homComplex k A B).d 0 1 u = 0 ∧ (homComplex k B A).d 0 1 v = 0 ∧
      (∃ h, comp (add_zero 0) v u - one k A = (homComplex k A A).d (-1) 0 h) ∧
        ∃ h, comp (add_zero 0) u v - one k B = (homComplex k B B).d (-1) 0 h

/-- Objects with a closed isomorphism between them are homotopy equivalent. -/
theorem ClosedIso.homotopyEquivalent (e : ClosedIso k A B) : HomotopyEquivalent k A B :=
  ⟨e.hom, e.inv, e.d_hom, e.d_inv, ⟨0, by rw [e.inv_comp_hom, sub_self, map_zero]⟩,
    ⟨0, by rw [e.hom_comp_inv, sub_self, map_zero]⟩⟩

/-- The dg category with the set of objects `D` and the morphisms `φ(A) → φ(B)`, for a map `φ` from
`D` to the objects of a dg category `C`. -/
@[instance_reducible] def induced (k : Type w) [CommRing k] {C : Type u} [DGCategory.{v} k C]
    {D : Type u'} (φ : D → C) : DGCategory.{v} k D where
  homComplex A B := homComplex k (φ A) (φ B)
  comp h := comp h
  one A := one k (φ A)
  assoc := assoc
  one_comp := one_comp
  comp_one := comp_one
  leibniz := leibniz

/-- The full subcategory of the objects with the property `P`. -/
instance fullSubcategory (P : C → Prop) : DGCategory.{v} k {A : C // P A} :=
  induced k Subtype.val

end DGCategory

open DGCategory

/-- A dg functor from `C` to `D`: a map on objects and chain maps on the complexes of morphisms
which are compatible with the composition and with the identities. -/
structure DGFunctor (k : Type w) [CommRing k] (C : Type u) [DGCategory.{v} k C] (D : Type u')
    [DGCategory.{v} k D] where
  /-- The map on objects. -/
  obj : C → D
  /-- The chain map on the complex of the morphisms from `A` to `B`. -/
  map (A B : C) : homComplex k A B ⟶ homComplex k (obj A) (obj B)
  /-- The identities are preserved. -/
  map_one (A : C) : (map A A).f 0 (one k A) = one k (obj A)
  /-- The composition is preserved. -/
  map_comp {A B E : C} {m n l : ℤ} (h : m + n = l) (β : (homComplex k B E).X m)
    (α : (homComplex k A B).X n) :
    (map A E).f l (comp h β α) = comp h ((map B E).f m β) ((map A B).f n α)

namespace DGFunctor

variable {k : Type w} [CommRing k] {C : Type u} [DGCategory.{v} k C] {D : Type u'}
  [DGCategory.{v} k D] {E : Type u''} [DGCategory.{v} k E]

/-- Two dg functors are equal if they agree on objects and on homogeneous morphisms. -/
theorem ext_of_heq {F G : DGFunctor k C D} (h : ∀ A, F.obj A = G.obj A)
    (h' : ∀ A B n (α : (homComplex k A B).X n), HEq ((F.map A B).f n α) ((G.map A B).f n α)) :
    F = G := by
  obtain ⟨obj, map, _, _⟩ := F
  obtain ⟨obj', map', _, _⟩ := G
  obtain rfl : obj = obj' := funext h
  obtain rfl : map = map' := by
    funext A B
    ext n α
    exact eq_of_heq (h' A B n α)
  rfl

variable (k C) in
/-- The identity functor. -/
@[simps] def id : DGFunctor k C C where
  obj A := A
  map A B := 𝟙 (homComplex k A B)
  map_one _ := rfl
  map_comp _ _ _ := rfl

/-- The composition `G ∘ F` of dg functors `F : C → D` and `G : D → E`. -/
@[simps] def comp (F : DGFunctor k C D) (G : DGFunctor k D E) : DGFunctor k C E where
  obj A := G.obj (F.obj A)
  map A B := F.map A B ≫ G.map (F.obj A) (F.obj B)
  map_one A := (congrArg _ (F.map_one A)).trans (G.map_one _)
  map_comp h β α := (congrArg _ (F.map_comp h β α)).trans (G.map_comp h _ _)

/-- A dg functor commutes with the differentials. -/
theorem map_d (F : DGFunctor k C D) {A B : C} (m n : ℤ) (α : (homComplex k A B).X m) :
    (F.map A B).f n ((homComplex k A B).d m n α) =
      (homComplex k (F.obj A) (F.obj B)).d m n ((F.map A B).f m α) :=
  (ConcreteCategory.congr_hom ((F.map A B).comm m n) α).symm

/-- A dg functor maps closed isomorphisms to closed isomorphisms. -/
@[simps] def _root_.GlobalResolutions.DGCategory.ClosedIso.map (F : DGFunctor k C D) {A B : C}
    (e : ClosedIso k A B) : ClosedIso k (F.obj A) (F.obj B) where
  hom := (F.map A B).f 0 e.hom
  inv := (F.map B A).f 0 e.inv
  d_hom := (F.map_d 0 1 e.hom).symm.trans ((congrArg _ e.d_hom).trans (map_zero _))
  d_inv := (F.map_d 0 1 e.inv).symm.trans ((congrArg _ e.d_inv).trans (map_zero _))
  inv_comp_hom := (F.map_comp (add_zero 0) e.inv e.hom).symm.trans
    ((congrArg _ e.inv_comp_hom).trans (F.map_one A))
  hom_comp_inv := (F.map_comp (add_zero 0) e.hom e.inv).symm.trans
    ((congrArg _ e.hom_comp_inv).trans (F.map_one B))

/-- A dg functor is a quasi-equivalence if it induces quasi-isomorphisms on the complexes of
morphisms, and if every object of the target is isomorphic in the homotopy category to an object in
the image. -/
structure IsQuasiEquivalence (F : DGFunctor k C D) : Prop where
  /-- The maps on the complexes of morphisms are quasi-isomorphisms. -/
  quasiIso (A B : C) : QuasiIso (F.map A B)
  /-- Every object is homotopy equivalent to an object in the image. -/
  essSurj (P : D) : ∃ A : C, HomotopyEquivalent k (F.obj A) P

/-- A homotopy from the dg functor `F` to the dg functor `G`. It consists of closed isomorphisms
`u_A : F(A) → G(A)` of degree zero and of maps `h` which lower the degree of morphisms by one, such
that `d h(α) + h(d α) = u_B ∘ F(α) - G(α) ∘ u_A` for `α : A → B`. In particular the isomorphisms
`u_A` form a natural transformation on the homotopy categories.

This is less than the usual notion, which also requires
`h(β ∘ α) = h(β) ∘ F(α) + (-1)^m G(β) ∘ h(α)` for `β` of degree `m`. On the other hand, the usual
notion admits homotopy equivalences `u_A`. The criterion below does not need the condition on
compositions. -/
structure Homotopy (F G : DGFunctor k C D) where
  /-- The closed isomorphism `u_A`. -/
  iso (A : C) : ClosedIso k (F.obj A) (G.obj A)
  /-- The map `h` on the morphisms of degree `m`. -/
  hom (A B : C) {m n : ℤ} (h : n + 1 = m) :
    (homComplex k A B).X m →ₗ[k] (homComplex k (F.obj A) (G.obj B)).X n
  /-- The equation for `d h + h d`. -/
  comm (A B : C) {l m n : ℤ} (hl : l + 1 = m) (hn : m + 1 = n) (α : (homComplex k A B).X m) :
    (homComplex k (F.obj A) (G.obj B)).d l m (hom A B hl α) +
        hom A B hn ((homComplex k A B).d m n α) =
      DGCategory.comp (zero_add m) (iso B).hom ((F.map A B).f m α) -
        DGCategory.comp (add_zero m) ((G.map A B).f m α) (iso A).hom

namespace Homotopy

variable {F G : DGFunctor k C D} (h : F.Homotopy G) (A B : C)

/-- The components `α ↦ u_B⁻¹ ∘ h(α)` of the chain homotopy. -/
def component (i j : ℤ) (hij : (ComplexShape.up ℤ).Rel j i) :
    (homComplex k A B).X i ⟶ (homComplex k (F.obj A) (F.obj B)).X j :=
  ModuleCat.ofHom ((DGCategory.comp (zero_add j) (h.iso B).inv).comp (h.hom A B hij))

/-- The maps `α ↦ u_B⁻¹ ∘ h(α)` form a chain homotopy from `F` to `G`, followed by the conjugation
with the closed isomorphisms `u_A : F(A) → G(A)`. This is the equation for the chain homotopy
`toHomotopy`. -/
theorem map_sub_conjugation {l m n : ℤ} (hl : l + 1 = m) (hn : m + 1 = n)
    (α : (homComplex k A B).X m) :
    (F.map A B).f m α - ((h.iso A).conjugation (h.iso B)).hom.f m ((G.map A B).f m α) =
      DGCategory.comp (zero_add m) (h.iso B).inv (h.hom A B hn ((homComplex k A B).d m n α)) +
        (homComplex k (F.obj A) (F.obj B)).d l m
          (DGCategory.comp (zero_add l) (h.iso B).inv (h.hom A B hl α)) := by
  rw [ClosedIso.conjugation_hom_apply, d_comp (zero_add l) (zero_add 1) hl
    ((add_comm 1 _).trans hl) (zero_add m), (h.iso B).d_inv, map_zero, LinearMap.zero_apply,
    zero_add, koszul_zero, one_smul, add_comm, ← map_add, h.comm A B hl hn α, map_sub,
    (h.iso B).inv_comp_hom_comp]

/-- On the complexes of morphisms the functor `F` is chain homotopic to `G`, followed by the
conjugation with the closed isomorphisms of a homotopy from `F` to `G`. -/
def toHomotopy : _root_.Homotopy (F.map A B)
    (G.map A B ≫ ((h.iso A).conjugation (h.iso B)).hom) := by
  refine _root_.Homotopy.equivSubZero.symm ?_
  have e : F.map A B - G.map A B ≫ ((h.iso A).conjugation (h.iso B)).hom =
      _root_.Homotopy.nullHomotopicMap' (h.component A B) := by
    ext m α
    have hl : (ComplexShape.up ℤ).Rel (m - 1) m := sub_add_cancel m 1
    have hn : (ComplexShape.up ℤ).Rel m (m + 1) := rfl
    rw [_root_.Homotopy.nullHomotopicMap'_f hl hn]
    exact h.map_sub_conjugation A B hl hn α
  exact e ▸ _root_.Homotopy.nullHomotopy' _

include h in
/-- If the source of a homotopy induces chain homotopy equivalences on the complexes of morphisms,
then so does the target. -/
theorem homotopyEquivalences_map
    (hF : homotopyEquivalences (ModuleCat.{v} k) (ComplexShape.up ℤ) (F.map A B)) :
    homotopyEquivalences (ModuleCat.{v} k) (ComplexShape.up ℤ) (G.map A B) := by
  have hc := (HomotopyEquiv.ofIso ((h.iso A).conjugation (h.iso B))).homotopyEquivalences_hom
  exact (homotopyEquivalences _ _).of_postcomp _ _ hc (hF.of_homotopy (h.toHomotopy A B))

end Homotopy

section Criterion

variable (F : DGFunctor k C D) (G : DGFunctor k D C)

/-- If both composites of two dg functors `F` and `G` are homotopic to the identity functors, then
the maps of `F` on the complexes of morphisms are chain homotopy equivalences. -/
theorem homotopyEquivalences_map (h : (id k C).Homotopy (F.comp G))
    (h' : (id k D).Homotopy (G.comp F)) (A B : C) :
    homotopyEquivalences (ModuleCat.{v} k) (ComplexShape.up ℤ) (F.map A B) :=
  (two_of_six (F.map A B) (G.map _ _) (F.map _ _)
    (h.homotopyEquivalences_map A B (HomotopyEquiv.refl _).homotopyEquivalences_hom)
    (h'.homotopyEquivalences_map _ _ (HomotopyEquiv.refl _).homotopyEquivalences_hom)).1

/-- If both composites of two dg functors `F` and `G` are homotopic to the identity functors, then
`F` is a quasi-equivalence. The same holds for `G`, with the roles of `F` and `G` exchanged. -/
theorem isQuasiEquivalence_of_homotopies (h : (id k C).Homotopy (F.comp G))
    (h' : (id k D).Homotopy (G.comp F)) : F.IsQuasiEquivalence where
  quasiIso A B := homotopyEquivalences_le_quasiIso _ _ _ (F.homotopyEquivalences_map G h h' A B)
  essSurj P := ⟨G.obj P, (h'.iso P).symm.homotopyEquivalent⟩

end Criterion

section Restriction

variable (F : DGFunctor k C D) (G : DGFunctor k D C) {P : C → Prop} {Q : D → Prop}

/-- The restriction of a dg functor to full subcategories. -/
@[simps] def restrict (hF : ∀ A, P A → Q (F.obj A)) :
    DGFunctor k {A : C // P A} {B : D // Q B} where
  obj A := ⟨F.obj A.1, hF A.1 A.2⟩
  map A B := F.map A.1 B.1
  map_one A := F.map_one A.1
  map_comp := F.map_comp

/-- The restriction of a homotopy to full subcategories. -/
def Homotopy.restrict {F G : DGFunctor k C D} (h : F.Homotopy G) (hF : ∀ A, P A → Q (F.obj A))
    (hG : ∀ A, P A → Q (G.obj A)) : (F.restrict hF).Homotopy (G.restrict hG) where
  iso A := ⟨(h.iso A.1).hom, (h.iso A.1).inv, (h.iso A.1).d_hom, (h.iso A.1).d_inv,
    (h.iso A.1).inv_comp_hom, (h.iso A.1).hom_comp_inv⟩
  hom A B := h.hom A.1 B.1
  comm A B := h.comm A.1 B.1

/-- Let the composites of `F` and `G` be homotopic to the identity functors. If `F` and `G` map the
full subcategories given by `P` and `Q` to each other, then the restriction of `F` to these full
subcategories is a quasi-equivalence. -/
theorem isQuasiEquivalence_restrict (h : (id k C).Homotopy (F.comp G))
    (h' : (id k D).Homotopy (G.comp F)) (hF : ∀ A, P A → Q (F.obj A))
    (hG : ∀ B, Q B → P (G.obj B)) : (F.restrict hF).IsQuasiEquivalence :=
  (F.restrict hF).isQuasiEquivalence_of_homotopies (G.restrict hG)
    (h.restrict (fun _ hA => hA) fun A hA => hG _ (hF A hA))
    (h'.restrict (fun _ hB => hB) fun B hB => hF _ (hG B hB))

end Restriction

section Isomorphisms

/-- An isomorphism of dg categories is a dg functor which is bijective on objects and which induces
isomorphisms on the complexes of morphisms. -/
structure IsIsomorphism (F : DGFunctor k C D) : Prop where
  /-- The map on objects is bijective. -/
  bijective_obj : Function.Bijective F.obj
  /-- The maps on the complexes of morphisms are isomorphisms. -/
  isIso_map (A B : C) : IsIso (F.map A B)

/-- If a dg functor induces isomorphisms on the complexes of morphisms, then it reflects the
homotopy equivalence of objects. -/
theorem homotopyEquivalent_of_map (F : DGFunctor k C D) (hF : ∀ A B, IsIso (F.map A B)) {A B : C}
    (h : HomotopyEquivalent k (F.obj A) (F.obj B)) : HomotopyEquivalent k A B := by
  have hb (A B : C) (n : ℤ) : Function.Bijective ((F.map A B).f n) :=
    have := hF A B
    ConcreteCategory.bijective_of_isIso _
  obtain ⟨u, v, hu, hv, ⟨s, hs⟩, ⟨t, ht⟩⟩ := h
  obtain ⟨u, rfl⟩ := (hb A B 0).2 u
  obtain ⟨v, rfl⟩ := (hb B A 0).2 v
  obtain ⟨s, rfl⟩ := (hb A A (-1)).2 s
  obtain ⟨t, rfl⟩ := (hb B B (-1)).2 t
  refine ⟨u, v, (hb A B 1).1 ?_, (hb B A 1).1 ?_, ⟨s, (hb A A 0).1 ?_⟩, ⟨t, (hb B B 0).1 ?_⟩⟩
  · rw [map_d, hu, map_zero]
  · rw [map_d, hv, map_zero]
  · rw [map_sub, F.map_comp, F.map_one, hs, map_d]
  · rw [map_sub, F.map_comp, F.map_one, ht, map_d]

/-- An isomorphism of dg categories is a quasi-equivalence. -/
theorem IsIsomorphism.isQuasiEquivalence {F : DGFunctor k C D} (hF : F.IsIsomorphism) :
    F.IsQuasiEquivalence where
  quasiIso A B := by
    have := hF.isIso_map A B
    infer_instance
  essSurj P := by
    obtain ⟨A, rfl⟩ := hF.bijective_obj.2 P
    exact ⟨A, (ClosedIso.refl _).homotopyEquivalent⟩

variable {C' : Type u₁} [DGCategory.{v} k C'] {D' : Type u₂} [DGCategory.{v} k D']
  {F : DGFunctor k C D} {F' : DGFunctor k C' D'} {G : DGFunctor k C C'} {G' : DGFunctor k D D'}

/-- Let `F' ∘ G = G' ∘ F` for dg functors `F : C → D` and `F' : C' → D'` and isomorphisms
`G : C → C'` and `G' : D → D'` of dg categories. If `F'` is a quasi-equivalence, then `F` is a
quasi-equivalence. -/
theorem IsQuasiEquivalence.of_isomorphisms (hF' : F'.IsQuasiEquivalence) (hG : G.IsIsomorphism)
    (hG' : G'.IsIsomorphism) (h : F.comp G' = G.comp F') : F.IsQuasiEquivalence where
  quasiIso A B := by
    have h₁ : QuasiIso ((F.comp G').map A B) := by
      rw [h]
      have := hG.isIso_map A B
      have := hF'.quasiIso (G.obj A) (G.obj B)
      exact inferInstanceAs (QuasiIso (G.map A B ≫ F'.map (G.obj A) (G.obj B)))
    have h₂ : QuasiIso (F.map A B ≫ G'.map (F.obj A) (F.obj B)) := h₁
    have := hG'.isIso_map (F.obj A) (F.obj B)
    exact quasiIso_of_comp_right (F.map A B) (G'.map (F.obj A) (F.obj B))
  essSurj P := by
    obtain ⟨B', hB'⟩ := hF'.essSurj (G'.obj P)
    obtain ⟨B, rfl⟩ := hG.bijective_obj.2 B'
    refine ⟨B, G'.homotopyEquivalent_of_map hG'.isIso_map ?_⟩
    have e : G'.obj (F.obj B) = F'.obj (G.obj B) := congrArg (fun K => K.obj B) h
    rw [e]
    exact hB'

/-- Let `F' ∘ G = G' ∘ F` for dg functors `F : C → D` and `F' : C' → D'` and isomorphisms
`G : C → C'` and `G' : D → D'` of dg categories. If `F'` induces a chain homotopy equivalence on the
morphisms `G(A) → G(B)`, then `F` induces a chain homotopy equivalence on the morphisms `A → B`. -/
theorem homotopyEquivalences_of_isomorphisms (hG : G.IsIsomorphism)
    (hG' : G'.IsIsomorphism) (h : F.comp G' = G.comp F') (A B : C)
    (hF' : homotopyEquivalences (ModuleCat.{v} k) (ComplexShape.up ℤ)
      (F'.map (G.obj A) (G.obj B))) :
    homotopyEquivalences (ModuleCat.{v} k) (ComplexShape.up ℤ) (F.map A B) := by
  have := hG.isIso_map A B
  have := hG'.isIso_map (F.obj A) (F.obj B)
  have h₁ : homotopyEquivalences (ModuleCat.{v} k) (ComplexShape.up ℤ)
      ((F.comp G').map A B) := by
    rw [h]
    exact (homotopyEquivalences _ _).comp_mem _ _
      (HomotopyEquiv.ofIso (asIso (G.map A B))).homotopyEquivalences_hom hF'
  exact (homotopyEquivalences _ _).of_postcomp _ _
    (HomotopyEquiv.ofIso (asIso (G'.map (F.obj A) (F.obj B)))).homotopyEquivalences_hom h₁

/-- An isomorphism of dg categories restricts to an isomorphism between full subcategories which
correspond to each other. -/
theorem IsIsomorphism.restrict (hF : F.IsIsomorphism) {P : C → Prop} {Q : D → Prop}
    (h : ∀ A, P A ↔ Q (F.obj A)) : (F.restrict fun A => (h A).mp).IsIsomorphism where
  bijective_obj := by
    refine ⟨fun A B e => Subtype.ext (hF.bijective_obj.1 (congrArg Subtype.val e)), fun B => ?_⟩
    obtain ⟨A, hA⟩ := hF.bijective_obj.2 B.1
    exact ⟨⟨A, (h A).mpr (hA ▸ B.2)⟩, Subtype.ext hA⟩
  isIso_map A B := hF.isIso_map A.1 B.1

end Isomorphisms

end DGFunctor

end GlobalResolutions
