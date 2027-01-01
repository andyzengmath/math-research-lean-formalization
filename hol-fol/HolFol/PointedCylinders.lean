module

public import HolFol.CochainTensor
public import HolFol.StrictLocalization

/-!
# Homotopy inverses and the tensor product of cochains and polynomial forms

Let `A` be a commutative algebra over a field `k` of characteristic zero. Two `L∞`-morphisms between
`L∞`-algebroids over `A` are homotopic if they are joined by a finite chain of edges of the mapping
space (`HolFol.LInfAlgebroidCat.Homotopic`). The paper on global `L∞`-algebroid resolutions joins
them by pointed polynomial cylinders. These are homomorphisms of dg algebras from the
Chevalley–Eilenberg algebra of the target to the tensor product of the polynomial forms on the
interval and the Chevalley–Eilenberg algebra of the source
(`HolFol.LInfAlgebroidCat.JoinedByCylinder`). Here we state the theorems on homotopy inverses in
terms of these cylinders.

**Comparison of the relations.** Let `F` and `G` be `L∞`-morphisms from `X` to `Y`, where `X` and
`Y` lie in negative degrees.

* `HolFol.LInfAlgebroidCat.joinedByCylinder_iff_pointedPolynomialHomotopic`: if `X` is finitely
  generated in each degree, then `F` and `G` are joined by a pointed polynomial cylinder if and only
  if the pull-backs of cochains along `F` and `G` are joined by a pointed homomorphism to the
  families of cochains on `X` over the interval. These families are the cochains on the scalar
  extension of `X` to the polynomial forms on the interval.
* `HolFol.LInfAlgebroidCat.homotopic_iff_joinedByCylinder`: if `X` and `Y` are projective and
  finitely generated in each degree, then `F` and `G` are homotopic if and only if they are joined
  by *one* pointed polynomial cylinder. For the relation in terms of the families of cochains
  (`HolFol.LInfAlgebroidCat.homotopic_iff_pointedPolynomialHomotopic`) the module `X` need not be
  finitely generated.

**Homotopy inverses.** In the following theorems `X` and `Y` lie in negative degrees, and both are
projective and finitely generated in each degree.

* `HolFol.LInfAlgebroidCat.IsWeakEquiv.exists_homotopyInverse_cylinder`: for every weak equivalence
  `F : X → Y` there are a weak equivalence `G : Y → X` and pointed polynomial cylinders from `F ∘ G`
  and from `G ∘ F` to the identities.
* `HolFol.LInfAlgebroidCat.WeaklyEquivalent.exists_homotopyEquiv_cylinder`: if `X` and `Y` are
  joined by a zigzag of weak equivalences, then there are weak equivalences in both directions with
  this property.
* `HolFol.exists_cylinderEquiv_of_iso_strictLocalization`: the same conclusion if `X` and `Y` are
  isomorphic in the localization of the category of connective `L∞`-algebroids over `A` and strict
  morphisms at the quasi-isomorphisms. This is the theorem on homotopy inverses in the form of the
  paper. The paper allows finite chains of cylinders, and one cylinder for each composition is
  enough. It forms the localization as an `∞`-category, whose objects are equivalent if and only if
  they are isomorphic in the ordinary localization.
-/

@[expose] public section

universe u v w

namespace HolFol

open CategoryTheory SimplicialCategory

namespace LInfAlgebroidCat

variable {k A : Type u} [Field k] [CharZero k] [CommRing A] [Algebra k A]
  {X Y : LInfAlgebroidCat (Cdga.ofComm k A)}

/-- **The two descriptions of pointed polynomial cylinders.** Let `X` and `Y` lie in negative
degrees, and let `X` be finitely generated in each degree. There is a pointed polynomial cylinder
from `F` to `G` with values in the tensor product of the polynomial forms on the interval and the
Chevalley–Eilenberg algebra of `X` if and only if there is one with values in the families of
cochains on `X` over the interval. -/
theorem joinedByCylinder_iff_pointedPolynomialHomotopic (hX : X.IsConnective)
    (hX' : X.IsDegreewiseFinite) (hY : Y.IsConnective) {F G : X ⟶ Y} :
    JoinedByCylinder F G ↔ PointedPolynomialHomotopic hX (cePull F) (cePull G) := by
  refine (joinedByCylinder_iff_exists_family hX hX').trans (exists_congr fun H ↦ ?_)
  rw [isPointed_ceCylinder_iff hX hY, and_assoc]
  rfl

/-- **Homotopic morphisms and the pull-backs of cochains.** Let `X` and `Y` lie in negative degrees,
let both be projective, and let `Y` be finitely generated in each degree. Two `L∞`-morphisms from
`X` to `Y` are homotopic if and only if the pull-backs of cochains are joined by a pointed
polynomial cylinder with values in the families of cochains on `X` over the interval. -/
theorem homotopic_iff_pointedPolynomialHomotopic [Module.Projective A X.carrier]
    [Module.Projective A Y.carrier] (hX : X.IsConnective) (hY : Y.IsConnective)
    (hY' : Y.IsDegreewiseFinite) {F G : X ⟶ Y} :
    Homotopic F G ↔ PointedPolynomialHomotopic hX (cePull F) (cePull G) :=
  (homotopic_iff_nonempty_edge hX.gr_eq_bot hY.strictAnchor).trans
    (nonempty_edge_iff_pointedPolynomialHomotopic hX hY hY')

/-- **Homotopic morphisms are joined by a pointed polynomial cylinder.** Let `X` and `Y` lie in
negative degrees, and let both be projective and finitely generated in each degree. Two
`L∞`-morphisms from `X` to `Y` are homotopic if and only if there is a pointed polynomial cylinder
from the first one to the second one. In particular this is an equivalence relation. -/
theorem homotopic_iff_joinedByCylinder [Module.Projective A X.carrier]
    [Module.Projective A Y.carrier] (hX : X.IsConnective) (hX' : X.IsDegreewiseFinite)
    (hY : Y.IsConnective) (hY' : Y.IsDegreewiseFinite) {F G : X ⟶ Y} :
    Homotopic F G ↔ JoinedByCylinder F G :=
  (homotopic_iff_nonempty_edge hX.gr_eq_bot hY.strictAnchor).trans
    (nonempty_edge_iff_joinedByCylinder hX hX' hY hY')

/-- **Homotopy inverses in terms of pointed polynomial cylinders.** Let `X` and `Y` be
`L∞`-algebroids over a commutative algebra `A` over a field of characteristic zero, in negative
degrees, projective and finitely generated in each degree. Let `F : X → Y` be a weak equivalence,
that is, an `L∞`-morphism whose first Taylor coefficient is a quasi-isomorphism. Then there are a
weak equivalence `G : Y → X`, a pointed polynomial cylinder from `F ∘ G` to the identity of `Y` and
a pointed polynomial cylinder from `G ∘ F` to the identity of `X`. -/
theorem IsWeakEquiv.exists_homotopyInverse_cylinder [Module.Projective A X.carrier]
    [Module.Projective A Y.carrier] (hX : X.IsConnective) (hX' : X.IsDegreewiseFinite)
    (hY : Y.IsConnective) (hY' : Y.IsDegreewiseFinite) {F : X ⟶ Y} (hF : IsWeakEquiv F) :
    ∃ G : Y ⟶ X, IsWeakEquiv G ∧ JoinedByCylinder (G ≫ F) (𝟙 Y) ∧
      JoinedByCylinder (F ≫ G) (𝟙 X) :=
  let ⟨G, hG, h₁, h₂⟩ := hF.exists_homotopyInverse hX hY
  ⟨G, hG, (homotopic_iff_joinedByCylinder hY hY' hY hY').1 h₁,
    (homotopic_iff_joinedByCylinder hX hX' hX hX').1 h₂⟩

/-- **Weakly equivalent `L∞`-algebroids are homotopy equivalent by pointed polynomial cylinders.**
Let `X` and `Y` be `L∞`-algebroids over a commutative algebra `A` over a field of characteristic
zero, in negative degrees, projective and finitely generated in each degree. Suppose that `X` and
`Y` are joined by a finite zigzag of weak equivalences between `L∞`-algebroids in negative degrees
over `A`, whose modules can be arbitrary. Then there are weak equivalences `F : X → Y` and
`G : Y → X` in both directions, a pointed polynomial cylinder from `F ∘ G` to the identity of `Y`
and a pointed polynomial cylinder from `G ∘ F` to the identity of `X`. By
`HolFol.LInfAlgebroidCat.IsWeakEquiv.exists_homotopyInverse_cylinder` every weak equivalence from
`X` to `Y` can be taken as `F`. -/
theorem WeaklyEquivalent.exists_homotopyEquiv_cylinder [Module.Projective A X.carrier]
    [Module.Projective A Y.carrier] {hX : X.IsConnective} (hX' : X.IsDegreewiseFinite)
    {hY : Y.IsConnective} (hY' : Y.IsDegreewiseFinite) (h : WeaklyEquivalent ⟨X, hX⟩ ⟨Y, hY⟩) :
    ∃ (F : X ⟶ Y) (G : Y ⟶ X), IsWeakEquiv F ∧ IsWeakEquiv G ∧
      JoinedByCylinder (G ≫ F) (𝟙 Y) ∧ JoinedByCylinder (F ≫ G) (𝟙 X) :=
  let ⟨F, G, hF, hG, h₁, h₂⟩ := h.exists_homotopyEquiv
  ⟨F, G, hF, hG, (homotopic_iff_joinedByCylinder hY hY' hY hY').1 h₁,
    (homotopic_iff_joinedByCylinder hX hX' hX hX').1 h₂⟩

end LInfAlgebroidCat

open LInfAlgebroidCat

/-- **Equivalent objects of the localization are homotopy equivalent by pointed polynomial
cylinders.** Let `A` be a commutative algebra over a field of characteristic zero. Let `X` and `Y`
be connective `L∞`-algebroids over `A` whose parts of fixed degree are finitely generated projective
modules over `A`. Let `L` be a localization functor of the category of connective `L∞`-algebroids
over `A` and *strict* morphisms at the quasi-isomorphisms, and let `e : L X ≅ L Y` be an
isomorphism. Then there are `L∞`-morphisms `F : X → Y` and `G : Y → X` in both directions which
represent `e` and its inverse. Their first Taylor coefficients are quasi-isomorphisms, and there are
pointed polynomial cylinders from `F ∘ G` to the identity of `Y` and from `G ∘ F` to the identity of
`X`.

This is the theorem on homotopy inverses in the paper on global `L∞`-algebroid resolutions. The
paper allows finite chains of cylinders. -/
theorem exists_cylinderEquiv_of_iso_strictLocalization {k A : Type u} [Field k] [CharZero k]
    [CommRing A] [Algebra k A] {D : Type w} [Category.{v} D] (L : StrictAlgebroid k A ⥤ D)
    [L.IsLocalization (strictWeakEquivalences k A)] {X Y : ConnectiveAlgebroid k A}
    [Module.Projective A X.obj.carrier] [Module.Projective A Y.obj.carrier]
    (hX : X.obj.IsDegreewiseFinite) (hY : Y.obj.IsDegreewiseFinite) (e : L.obj ⟨X⟩ ≅ L.obj ⟨Y⟩) :
    ∃ (F : X ⟶ Y) (G : Y ⟶ X),
      (extendLocalization L).map F = e.hom ∧ (extendLocalization L).map G = e.inv ∧
      weakEquivalences k A F ∧ weakEquivalences k A G ∧
      JoinedByCylinder (G ≫ F).hom (𝟙 Y.obj) ∧ JoinedByCylinder (F ≫ G).hom (𝟙 X.obj) := by
  obtain ⟨F, G, h₁, h₂, hF, hG, h, h'⟩ := exists_homotopyEquiv_of_iso_strictLocalization L e
  exact ⟨F, G, h₁, h₂, hF, hG,
    (nonempty_edge_iff_joinedByCylinder Y.property hY Y.property hY).1 h,
    (nonempty_edge_iff_joinedByCylinder X.property hX X.property hX).1 h'⟩

end HolFol
