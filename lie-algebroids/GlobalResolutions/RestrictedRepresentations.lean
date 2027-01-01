module

public import GlobalResolutions.DGPresheaf
public import GlobalResolutions.RestrictedSimplices
public import GlobalResolutions.SheafPrism

/-!
# The restriction of representations up to homotopy to open subsets

Let `S` be a simplicial presheaf with a morphism to the simplicial presheaf of the smooth simplices
of `M`. For an open subset `O` of `M` let `S|_O` consist of the simplices whose base map has its
values in `O`. A representation up to homotopy `P` of `S` has the restriction `ι_O^* P` to `S|_O`,
where `ι_O` is the inclusion. For two representations `P` and `Q` of `S` we obtain the presheaf of
complexes `O ↦ Hom(ι_O^* P, ι_O^* Q)` of Section 7.3 of the paper. Its restrictions are the
pull-backs along the inclusions `S|_O' → S|_O` for `O' ⊆ O`. The compositions over the open subsets
commute with the restrictions. So these complexes form a presheaf of dg categories on `M`, with the
representations of `S` as objects.

In the paper the restriction of `P` to `O` is a representation with a vector bundle on the manifold
`O`. Here the vector bundle stays on `M`. The cochains on `S|_O` use only its fibres at the vertices
of the simplices in `S|_O`, and these vertices lie in `O`.

The pull-back along a morphism `f : S → T` over the smooth simplices of `M` is a morphism of these
presheaves of dg categories, because `f` maps `S|_O` to `T|_O`. Let `H` be a homotopy from `f` to
`g` relative to the constant simplices on the vertices. If it preserves the base maps, then for a
simplex `σ` of `S|_O` all simplices `H(s_i σ, τ_i)` of the prism lie in `T|_O`. Hence the prism
operator and the gauges commute with the restriction to open subsets, and `f^*` and `g^*` are
homotopic as morphisms of presheaves of dg categories.

## Main definitions

* `SheafRep.restrictPresheaf`: the presheaf of dg categories `O ↦ Hom(ι_O^* P, ι_O^* Q)`.
* `SheafRep.restrictPullback`: the pull-back as a morphism of presheaves of dg categories.
* `SheafRep.restrictPullbackHomotopy`: the homotopy which is given by the prism operators and the
  gauges.

## Main results

* `SheafRep.restrict_prism`, `SheafRep.restrictLE_prism`: the prism operator commutes with the
  restriction to open subsets.
* `SheafRep.restrictPullback_id`, `SheafRep.restrictPullback_comp`: the pull-back is functorial.
* `SheafRep.homotopyEquivalences_restrictPullback`: the pull-back along a morphism with an inverse
  up to homotopies which preserve the base maps is a chain homotopy equivalence of the complexes of
  presheaves `O ↦ Hom(ι_O^* P, ι_O^* Q)`.
-/

@[expose] public section

open CategoryTheory HomologicalComplex Opposite TopologicalSpace
open scoped ContDiff Manifold Simplicial

noncomputable section

namespace GlobalResolutions

open SimplicialPresheaf

universe u v

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]

namespace SheafRep

/-- The presheaf of dg categories on `M` which assigns to an open subset `O` the dg category with
the representations `P` of `S` as objects and with the complexes of morphisms
`Hom(ι_O^* P, ι_O^* Q)` of representations of `S|_O`. The restrictions are the pull-backs along the
inclusions `S|_O' → S|_O`. For `S = Int(E)` these are the presheaves of complexes in Section 7.3 of
the paper.

The paper restricts the vector bundles to the manifold `O`. Here the vector bundles stay on `M`, and
only their values at the simplices of `S|_O` are used. -/
def restrictPresheaf (S : Over (smoothSimplices I M)) :
    DGPresheaf.{0, u, max u v} ℝ M (SheafRep.{u, v} S.left) where
  cat O := DGCategory.induced ℝ (pullback (restrictι S O))
  res h A B := (pullbackFunctor (restrictLE S h)).map (pullback (restrictι S _) A)
    (pullback (restrictι S _) B)
  res_self _ _ _ := rfl
  res_res _ _ _ _ := rfl
  res_one h A := (pullbackFunctor (restrictLE S h)).map_one (pullback (restrictι S _) A)
  res_comp h _ _ _ _ _ _ hl β α := (pullbackFunctor (restrictLE S h)).map_comp hl β α

/-- The morphisms over `O` of the presheaf of dg categories are the morphisms between the restricted
representations of `S|_O`. -/
theorem homComplex_restrictPresheaf (S : Over (smoothSimplices I M)) (O : Opens M)
    (A B : SheafRep.{u, v} S.left) : ((restrictPresheaf S).cat O).homComplex A B =
      homComplex (pullback (restrictι S O) A) (pullback (restrictι S O) B) := rfl

variable {S T R : Over (smoothSimplices I M)}

/-- The restriction of representations to an open subset is compatible with pull-backs. -/
theorem restrict_pullback (f : S ⟶ T) (O : Opens M) (A : SheafRep.{u, v} T.left) :
    pullback (restrictMap f O) (pullback (restrictι T O) A) =
      pullback (restrictι S O) (pullback f.left A) := rfl

/-- The pull-back along a morphism `f : S → T` over the smooth simplices of `M`, as a morphism of
presheaves of dg categories. Over the open subset `O` it is the pull-back along the restriction
`S|_O → T|_O` of `f`. -/
def restrictPullback (f : S ⟶ T) :
    DGPresheaf.Hom (restrictPresheaf.{u, v} T) (restrictPresheaf.{u, v} S) where
  obj := pullback f.left
  map O A B := (pullbackFunctor (restrictMap f O)).map (pullback (restrictι T O) A)
    (pullback (restrictι T O) B)
  map_one O A := (pullbackFunctor (restrictMap f O)).map_one (pullback (restrictι T O) A)
  map_comp O {_ _ _ _ _ _} h β α := (pullbackFunctor (restrictMap f O)).map_comp h β α
  map_res _ _ _ := rfl

variable (S) in
/-- The pull-back along the identity is the identity. -/
theorem restrictPullback_id :
    restrictPullback (𝟙 S) = DGPresheaf.Hom.id (restrictPresheaf.{u, v} S) :=
  DGPresheaf.Hom.ext_of_heq (fun _ => rfl) fun _ _ _ _ _ => HEq.rfl

/-- The pull-back along a composition is the composition of the pull-backs. -/
theorem restrictPullback_comp (f : S ⟶ T) (g : T ⟶ R) :
    restrictPullback.{u, v} (f ≫ g) = (restrictPullback g).comp (restrictPullback f) :=
  DGPresheaf.Hom.ext_of_heq (pullback_comp f.left g.left) fun O _ _ _ α =>
    heq_of_eq (Subtype.ext (Family.pullback_comp (restrictMap f O) (restrictMap g O) α.1))

variable {f g : S ⟶ T} (h : RelativeHomotopy f.left g.left) (hb : h.PreservesBase)

/-- The prism operator commutes with the restriction to open subsets of `M`, because the prism of a
simplex in `S|_O` consists of simplices in `T|_O`. -/
theorem restrict_prism (O : Opens M) {V W : GradedBundle.{v} I M} (α : Family T.left V W) :
    Family.prism (h.restrict O hb) (α.pullback (restrictι T O)) =
      (Family.prism h α).pullback (restrictι S O) :=
  Family.prism_pullback h (h.restrict O hb) (h.restrictι_restrict O hb) α

/-- The prism operator commutes with the restriction to smaller open subsets. -/
theorem restrictLE_prism {O O' : Opens M} (hO : O' ≤ O) {V W : GradedBundle.{v} I M}
    (α : Family (restrict T O) V W) :
    Family.prism (h.restrict O' hb) (α.pullback (restrictLE T hO)) =
      (Family.prism (h.restrict O hb) α).pullback (restrictLE S hO) :=
  Family.prism_pullback (h.restrict O hb) (h.restrict O' hb) (h.restrictLE_restrict hb hO) α

/-- **The homotopy of the pull-backs.** Let `h` be a relative homotopy from `f` to `g` which
preserves the base maps. The gauges over `M` and the prism operators of the restricted homotopies
form a homotopy from `g^*` to `f^*`, for the morphisms `g^*` and `f^*` of presheaves of dg
categories. Over the open subset `O` it is the homotopy `SheafRep.pullbackHomotopy` of the
restriction of `h`, because the gauge of this restriction is the restriction of the gauge of `h`. -/
def restrictPullbackHomotopy :
    DGPresheaf.Homotopy (restrictPullback.{u, v} g) (restrictPullback.{u, v} f) where
  iso A :=
    let e := (gaugeIso h A).map (pullbackFunctor (restrictι S ⊤))
    ⟨e.hom, e.inv, e.d_hom, e.d_inv, e.inv_comp_hom, e.hom_comp_inv⟩
  hom O A B _ _ hn := (pullbackHomotopy (h.restrict O hb)).hom (pullback (restrictι T O) A)
    (pullback (restrictι T O) B) hn
  hom_res hO _ _ _ _ _ α := Subtype.ext (restrictLE_prism h hb hO α.1)
  comm O A B _ _ _ hl hn α := by
    refine ((pullbackHomotopy (h.restrict O hb)).comm (pullback (restrictι T O) A)
      (pullback (restrictι T O) B) hl hn α).trans (Subtype.ext ?_)
    exact congrArg₂ (fun (u : Family (SimplicialPresheaf.restrict S O) B.bundle B.bundle)
      (v : Family (SimplicialPresheaf.restrict S O) A.bundle A.bundle) =>
        (Family.conv u (α.1.pullback (restrictMap g O)) -
          Family.conv (α.1.pullback (restrictMap f O)) v :
            Family (SimplicialPresheaf.restrict S O) A.bundle B.bundle))
      (restrict_prism h hb O B.r) (restrict_prism h hb O A.r)

variable {X Y : Over (smoothSimplices I M)} {f : X ⟶ Y} {g : Y ⟶ X}

/-- A relative homotopy from `g ≫ f` to the identity of `Y` which preserves the base maps gives a
homotopy from the identity to the composition `g^* ∘ f^*`, for morphisms of presheaves of dg
categories. -/
def restrictHomotopyIdComp (h : RelativeHomotopy (g ≫ f).left (𝟙 Y : Y ⟶ Y).left)
    (hb : h.PreservesBase) : DGPresheaf.Homotopy (DGPresheaf.Hom.id (restrictPresheaf.{u, v} Y))
      ((restrictPullback f).comp (restrictPullback g)) := by
  have H := restrictPullbackHomotopy.{u, v} h hb
  rw [restrictPullback_id, restrictPullback_comp] at H
  exact H

/-- **Homotopy invariance of the presheaves of complexes of morphisms.** Let `f : X → Y` and
`g : Y → X` be morphisms over the smooth simplices of `M`, with homotopies from `g ≫ f` and from
`f ≫ g` to the identities which are relative to the constant simplices on the vertices and preserve
the base maps. Then for all representations `A` and `B` of `Y` the pull-back is a chain homotopy
equivalence from the complex of presheaves `O ↦ Hom(ι_O^* A, ι_O^* B)` on `M` to the complex of
presheaves `O ↦ Hom(ι_O^* f^* A, ι_O^* f^* B)`. So an inverse and the chain homotopies can be chosen
compatibly with the restriction to open subsets. -/
theorem homotopyEquivalences_restrictPullback
    (h : RelativeHomotopy (g ≫ f).left (𝟙 Y : Y ⟶ Y).left) (hb : h.PreservesBase)
    (h' : RelativeHomotopy (f ≫ g).left (𝟙 X : X ⟶ X).left) (hb' : h'.PreservesBase)
    (A B : SheafRep.{u, v} Y.left) :
    homotopyEquivalences (ModulePresheaf.{0, u, max u v} M ℝ) (ComplexShape.up ℤ)
      ((restrictPullback f).homMap A B) :=
  (restrictPullback f).homotopyEquivalences_homMap (restrictPullback g)
    (restrictHomotopyIdComp h hb) (restrictHomotopyIdComp h' hb') A B

end SheafRep

end GlobalResolutions
