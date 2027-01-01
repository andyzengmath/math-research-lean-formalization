module

public import GlobalResolutions.SmoothSimplices
public import Mathlib.Topology.Sets.Opens

/-!
# The restriction of a simplicial presheaf to an open subset

Let `S` be a simplicial presheaf with a morphism to the simplicial presheaf of the smooth simplices
of the manifold `M`. So each `n`-simplex `σ` of `S` over `U` has a base map `U × Δ^n → M`, which is
smooth up to the boundary of the simplex. An example is the full smooth integration `Int(E)`, with
the morphism `Kernel.CE.FieldSimplex.baseMap`. For an open subset `O` of `M` let `S|_O` consist of
the simplices `σ` such that the whole image of the base map, including the image of the interior of
the simplex, lies in `O`. This is the description of `Int(E|_O)` in Section 7.3 of the paper. We
consider `S|_O` as a simplicial presheaf over `M`, not over the manifold `O`, so that a vector
bundle on `M` can be pulled back to its vertices. The manifold `M` and the simplices of `S` are in
the same universe, because the smooth simplices of `M` are in the universe of `M`.

If `S` is the simplicial presheaf of the smooth simplices of `M`, then `S|_O` is the simplicial
presheaf of the smooth simplices of the manifold `O`. If the vertices of `S` are the smooth maps to
`M`, then the vertices of `S|_O` are the smooth maps with values in `O`.

A morphism over the smooth simplices of `M` does not change the base maps. So it restricts to
`S|_O`, and the same holds for a relative homotopy which preserves the base maps.

## Main definitions

* `SimplicialPresheaf.baseSimplex`: the base map `U × Δ^n → M` of a simplex over `U`.
* `SimplicialPresheaf.restrict`, `SimplicialPresheaf.restrictι`, `SimplicialPresheaf.restrictLE`:
  the simplicial presheaf `S|_O` and the inclusions into `S` and into `S|_O'` for `O ⊆ O'`.
* `SimplicialPresheaf.restrictMap`: the restriction of a morphism.
* `SimplicialPresheaf.RelativeHomotopy.restrict`: the restriction of a homotopy which preserves the
  base maps.
* `SimplicialPresheaf.RelativeHomotopy.refl`: the constant homotopy. It preserves the base maps, see
  `SimplicialPresheaf.RelativeHomotopy.preservesBase_refl`.

## Main results

* `SimplicialPresheaf.restrictTopIso`: for `O = M` the inclusion is an isomorphism.
* `SimplicialPresheaf.restrictVertexEquiv`: the vertices of `S|_O`.
* `SimplicialPresheaf.restrictSmoothSimplicesIso`: the restriction of the presheaf of the smooth
  simplices of `M` is the presheaf of the smooth simplices of `O`.
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace
open scoped ContDiff Manifold MonoidalCategory Simplicial

noncomputable section

namespace GlobalResolutions

open Kernel Kernel.Bar Kernel.Bar.TestOpen Kernel.Bar.MCFunctions

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]

namespace SimplicialPresheaf

section Base

variable {S T : Over (smoothSimplices I M)} {U U' : TestOpen} {n : ℕ}

/-- The base map `U × Δ^n → M` of an `n`-simplex `σ` of `S` over `U`. -/
def baseSimplex (S : Over (smoothSimplices I M)) {U : TestOpen} {n : ℕ}
    (σ : S.left.Simplex U n) : SmoothSimplex I M U n := Hom.app S.hom σ

/-- The base map of a vertex is the corresponding map to `M`. -/
theorem baseSimplex_vertex (x : S.left.Simplex U 0) (t : U.domain) :
    (baseSimplex S x).1 t center = S.left.base x t :=
  congrFun (Hom.base_app S.hom x) t

/-- The simplicial operators act on the base maps by the affine maps between the simplices. -/
theorem baseSimplex_map {m : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (σ : S.left.Simplex U n) (t : U.domain)
    (s : ordered m) :
    (baseSimplex S ((S.left.toFunctor.obj (op U)).map θ.op σ)).1 t s =
      (baseSimplex S σ).1 t ⟨SimplexMap.map (p := n) (q := m) (SSet.stdSimplex.objEquiv.symm θ) s,
          SimplexMap.mapsTo_ordered _ s.2⟩ :=
  congrFun (congrFun (congrArg Subtype.val
    (((Hom.toNatTrans S.hom).app (op U)).naturality_apply θ.op σ)) t) s

/-- The pull-back along a smooth map `U' → U` acts on the base maps by substitution. -/
theorem baseSimplex_pull (φ : U' ⟶ U) (σ : S.left.Simplex U n) (t : U'.domain) (s : ordered n) :
    (baseSimplex S (pull φ σ)).1 t s = (baseSimplex S σ).1 (φ.toFun t) s :=
  (congrFun (congrFun (congrArg Subtype.val (Hom.app_pull S.hom φ σ)) t) s).trans
    (pull_smoothSimplices_apply φ (baseSimplex S σ) t s)

/-- The morphisms over the simplicial presheaf of smooth simplices do not change the base maps. -/
theorem baseSimplex_app (f : S ⟶ T) (σ : S.left.Simplex U n) :
    baseSimplex T (Hom.app f.left σ) = baseSimplex S σ :=
  congrArg (fun g => Hom.app g σ) (Over.w f)

end Base

section Restrict

variable (S : Over (smoothSimplices I M)) (O : Opens M)

/-- The simplices of `S` over `U` whose base map `U × Δ^n → M` has its values in `O`, as a
subcomplex of the simplicial set of all simplices over `U`. -/
def restrictSubcomplex (U : TestOpen) : (S.left.toFunctor.obj (op U)).Subcomplex where
  obj n := {σ | ∀ (t : U.domain) (s : ordered n.unop.len),
    (baseSimplex S (n := n.unop.len) σ).1 t s ∈ O}
  map {m n} θ σ h t s := by
    have e := baseSimplex_map (S := S) (m := n.unop.len) (n := m.unop.len) θ.unop σ t s
    exact e ▸ h t _

/-- The simplicial presheaf `S|_O` over `M`. Its simplices over `U` are the simplices `σ` of `S`
over `U` such that the base map `U × Δ^n → M` of `σ` has all its values in `O`. For `S = Int(E)`
this is the description of `Int(E|_O)` in Section 7.3 of the paper, considered over `M`. A
comparison with the full smooth integration of the restricted `L∞`-algebroid `E|_O` is not
formalized. For the simplicial presheaf of the smooth simplices of `M` the comparison with the
smooth simplices of `O` is `restrictSmoothSimplicesIso`. -/
def restrict : SimplicialPresheaf.{u} I M where
  toFunctor :=
    { obj := fun U => (restrictSubcomplex S O U.unop).toSSet
      map := fun {U U'} φ =>
        { app := fun n => ↾fun σ => ⟨(S.left.toFunctor.map φ).app n σ.1, fun t s => by
            have e := baseSimplex_pull (S := S) (n := n.unop.len) φ.unop σ.1 t s
            exact e ▸ σ.2 _ s⟩
          naturality := fun m n θ => by
            refine ConcreteCategory.hom_ext _ _ fun σ => Subtype.ext ?_
            exact (S.left.toFunctor.map φ).naturality_apply θ σ.1 }
      map_id := fun U => by
        refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun σ => Subtype.ext ?_
        exact congrArg (fun a => a.app n σ.1) (S.left.toFunctor.map_id U)
      map_comp := fun φ ψ => by
        refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun σ => Subtype.ext ?_
        exact congrArg (fun a => a.app n σ.1) (S.left.toFunctor.map_comp φ ψ) }
  base σ := S.left.base σ.1
  contMDiff_base σ := S.left.contMDiff_base σ.1
  base_map φ σ t := S.left.base_map φ σ.1 t

/-- The inclusion `S|_O ⟶ S`. -/
def restrictι : restrict S O ⟶ S.left where
  toNatTrans := { app := fun U => (restrictSubcomplex S O U.unop).ι }
  base_app _ := rfl

variable {O} {O' O'' : Opens M}

/-- The inclusion `S|_{O'} ⟶ S|_O` for `O' ⊆ O`. -/
def restrictLE (h : O' ≤ O) : restrict S O' ⟶ restrict S O where
  toNatTrans :=
    { app := fun U => SSet.Subcomplex.homOfLE (S₁ := restrictSubcomplex S O' U.unop)
        (S₂ := restrictSubcomplex S O U.unop) fun _ _ hσ t s => h (hσ t s) }
  base_app _ := rfl

/-- The inclusions are compatible with the inclusions into `S`. -/
theorem restrictLE_ι (h : O' ≤ O) : restrictLE S h ≫ restrictι S O = restrictι S O' := rfl

/-- The inclusion for `O ⊆ O` is the identity. -/
theorem restrictLE_refl (h : O ≤ O) : restrictLE S h = 𝟙 _ := rfl

/-- The inclusions are functorial in the open subset. -/
theorem restrictLE_comp (h : O' ≤ O) (h' : O'' ≤ O') :
    restrictLE S h' ≫ restrictLE S h = restrictLE S (h'.trans h) := rfl

/-- For `O = M` the inclusion `S|_O ⟶ S` is an isomorphism. -/
def restrictTopIso : restrict S ⊤ ≅ S.left where
  hom := restrictι S ⊤
  inv :=
    { toNatTrans :=
        { app := fun _ =>
            { app := fun _ => ↾fun σ => ⟨σ, fun _ _ => trivial⟩
              naturality := fun _ _ _ => rfl }
          naturality := fun _ _ _ => rfl }
      base_app := fun _ => rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- A vertex `x` of `S` over `U` is a vertex of `S|_O` if and only if the corresponding smooth map
from `U` to `M` has its values in `O`. -/
theorem vertex_mem_restrictSubcomplex_iff {U : TestOpen} (x : S.left.Simplex U 0) :
    x ∈ (restrictSubcomplex S O U).obj (op ⦋0⦌) ↔ ∀ t, S.left.base x t ∈ O := by
  refine ⟨fun h t => baseSimplex_vertex (S := S) x t ▸ h t center, fun h t s => ?_⟩
  have e : (baseSimplex S x).1 t s = S.left.base x t :=
    (congrArg ((baseSimplex S x).1 t) (Subsingleton.elim s center)).trans (baseSimplex_vertex x t)
  exact e ▸ h t

variable (O) in
/-- Let the vertices of `S` be the smooth maps to `M`. Then the vertices of `S|_O` over `U` are the
smooth maps from `U` to `M` with values in `O`. -/
def restrictVertexEquiv (hS : S.left.HasManifoldVertices) (U : TestOpen) :
    (restrict S O).Simplex U 0 ≃
      {y : C^∞⟮𝓘(ℝ, Fin U.dim → ℝ), U.domain; I, M⟯ // ∀ t, y t ∈ O} where
  toFun x := ⟨⟨(restrict S O).base x, (restrict S O).contMDiff_base x⟩,
    (vertex_mem_restrictSubcomplex_iff S x.1).mp x.2⟩
  invFun y := ⟨(hS U y.1).choose, (vertex_mem_restrictSubcomplex_iff S _).mpr fun t =>
    congrFun (hS U y.1).choose_spec.1 t ▸ y.2 t⟩
  left_inv _ := Subtype.ext ((hS U _).unique (hS U _).choose_spec.1 rfl)
  right_inv y := Subtype.ext (DFunLike.ext' (hS U y.1).choose_spec.1)

end Restrict

section SmoothSimplices

/-- A family of maps `U × Δ^n → O` to an open submanifold `O` of `M` is smooth up to the boundary of
the simplex if and only if it is smooth up to the boundary as a family of maps to `M`. -/
theorem _root_.GlobalResolutions.Kernel.Bar.MCFunctions.joint_subtypeVal_iff {U : TestOpen} {n : ℕ}
    {O : Opens M} {σ : U.domain → ordered n → O} :
    Joint I (fun t s => (σ t s).1) ↔ Joint I σ := by
  classical
  refine ⟨fun h t s => ?_, fun h => h.comp contMDiff_subtypeVal⟩
  obtain ⟨W, g, ho, hm, hg, he⟩ := h t s
  let g' : (Fin U.dim → ℝ) × Times n → O := fun z => if hz : g z ∈ O then ⟨g z, hz⟩ else σ t s
  have hg' {z} (hz : g z ∈ O) : g' z = ⟨g z, hz⟩ := dite_eq_left hz
  have ho' : IsOpen (W ∩ g ⁻¹' O) := hg.continuousOn.isOpen_inter_preimage ho O.isOpen
  have hmem {y : U.domain} {r : ordered n} (hy : (y.1, r.1) ∈ W) : g (y.1, r.1) ∈ O :=
    he y r hy ▸ (σ y r).2
  refine ⟨W ∩ g ⁻¹' O, g', ho', ⟨hm, hmem hm⟩, fun z hz => ?_, fun y r hy => ?_⟩
  · refine (ContMDiffWithinAt.subtypeVal_comp_iff O g' _ z).mp ?_
    refine ((hg z hz.1).mono Set.inter_subset_left).congr (fun x hx => ?_) ?_
    · exact congrArg Subtype.val (hg' hx.2)
    · exact congrArg Subtype.val (hg' hz.2)
  · exact Subtype.ext ((he y r hy.1).trans (congrArg Subtype.val (hg' hy.2)).symm)

/-- Let `S` be the simplicial presheaf of the smooth simplices of `M`. Then `S|_O` is the simplicial
presheaf of the smooth simplices of the manifold `O`: the simplices of `S|_O` over `U` are the
smooth families `U × Δ^n → M` with values in `O`, and these are the smooth families
`U × Δ^n → O`. -/
def restrictSmoothSimplicesIso (O : Opens M) :
    (restrict (Over.mk (𝟙 (smoothSimplices I M))) O).toFunctor ≅
      (smoothSimplices I O).toFunctor where
  hom :=
    { app := fun U =>
        { app := fun n => ↾fun σ => (⟨fun t s => ⟨σ.1.1 t s, σ.2 t s⟩,
            joint_subtypeVal_iff.mp σ.1.2⟩ : SmoothSimplex I O U.unop n.unop.len)
          naturality := fun _ _ _ => rfl }
      naturality := fun _ _ _ => rfl }
  inv :=
    { app := fun U =>
        { app := fun n => ↾fun σ => ⟨(⟨fun t s => (σ.1 t s).1,
            joint_subtypeVal_iff.mpr σ.2⟩ : SmoothSimplex I M U.unop n.unop.len), fun t s =>
              (σ.1 t s).2⟩
          naturality := fun _ _ _ => rfl }
      naturality := fun _ _ _ => rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

end SmoothSimplices

section Morphisms

variable {S T R : Over (smoothSimplices I M)} (f g : S ⟶ T) (O : Opens M) {O' : Opens M}

/-- A morphism over the simplicial presheaf of smooth simplices maps `S|_O` to `T|_O`, because it
does not change the base maps of the simplices. -/
def restrictMap : restrict S O ⟶ restrict T O where
  toNatTrans :=
    { app := fun U =>
        { app := fun n => ↾fun σ => ⟨((Hom.toNatTrans f.left).app U).app n σ.1, fun t s => by
            have e := baseSimplex_app f (U := U.unop) (n := n.unop.len) σ.1
            exact (congrFun (congrFun (congrArg Subtype.val e) t) s) ▸ σ.2 t s⟩
          naturality := fun m n θ => by
            refine ConcreteCategory.hom_ext _ _ fun σ => Subtype.ext ?_
            exact ((Hom.toNatTrans f.left).app U).naturality_apply θ σ.1 }
      naturality := fun U U' φ => by
        refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun σ => Subtype.ext ?_
        exact congrArg (fun a => a.app n σ.1) ((Hom.toNatTrans f.left).naturality φ) }
  base_app σ := Hom.base_app f.left σ.1

variable (S) in
/-- The restriction of the identity. -/
theorem restrictMap_id : restrictMap (𝟙 S) O = 𝟙 (restrict S O) := rfl

/-- The restriction of a composition. -/
theorem restrictMap_comp (k : T ⟶ R) :
    restrictMap (f ≫ k) O = restrictMap f O ≫ restrictMap k O := rfl

/-- The restricted morphisms are compatible with the inclusions into `S` and `T`. -/
theorem restrictMap_ι : restrictMap f O ≫ restrictι T O = restrictι S O ≫ f.left := rfl

variable {O} in
/-- The restricted morphisms are compatible with the inclusions for `O' ⊆ O`. -/
theorem restrictLE_restrictMap (h : O' ≤ O) :
    restrictLE S h ≫ restrictMap f O = restrictMap f O' ≫ restrictLE T h := rfl

variable {f g}

/-- A relative homotopy which preserves the base maps restricts to `S|_O` and `T|_O`. -/
def RelativeHomotopy.restrict (h : RelativeHomotopy f.left g.left) (hb : h.PreservesBase) :
    RelativeHomotopy (restrictMap f O) (restrictMap g O) where
  homotopy U :=
    { h :=
        { app := fun n => ↾fun p => ⟨(h.homotopy U).h.app n (p.1.1, p.2), fun t s => by
            have e := hb (n := n.unop.len) p.1.1 p.2
            exact (congrFun (congrFun (congrArg Subtype.val e) t) s) ▸ p.1.2 t s⟩
          naturality := fun m n θ => by
            refine ConcreteCategory.hom_ext _ _ fun p => Subtype.ext ?_
            let q : (S.left.toFunctor.obj (op U) ⊗ Δ[1]).obj m := (p.1.1, p.2)
            exact (h.homotopy U).h.naturality_apply θ q }
      h₀ := by
        refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun σ => Subtype.ext ?_
        exact congrArg (fun a => a.app n σ.1) (h.homotopy U).h₀
      h₁ := by
        refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun σ => Subtype.ext ?_
        exact congrArg (fun a => a.app n σ.1) (h.homotopy U).h₁
      rel := SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun p => p.1.2.elim }
  natural φ n σ τ := Subtype.ext (h.natural φ σ.1 τ)
  relative x τ θ := Subtype.ext (h.relative x.1 τ θ)

/-- The restricted homotopy is compatible with the inclusions into `S` and `T`. -/
theorem RelativeHomotopy.restrictι_restrict (h : RelativeHomotopy f.left g.left)
    (hb : h.PreservesBase) {U : TestOpen} {n : ℕ}
    (σ : (SimplicialPresheaf.restrict S O).Simplex U n) (τ : Δ[1] _⦋n⦌) :
    Hom.app (restrictι T O) (((h.restrict O hb).homotopy U).h.app _ (σ, τ)) =
      (h.homotopy U).h.app _ (Hom.app (restrictι S O) σ, τ) := rfl

variable {O} in
/-- The restricted homotopies are compatible with the inclusions for `O' ⊆ O`. -/
theorem RelativeHomotopy.restrictLE_restrict (h : RelativeHomotopy f.left g.left)
    (hb : h.PreservesBase) (hO : O' ≤ O) {U : TestOpen} {n : ℕ}
    (σ : (SimplicialPresheaf.restrict S O').Simplex U n) (τ : Δ[1] _⦋n⦌) :
    Hom.app (restrictLE T hO) (((h.restrict O' hb).homotopy U).h.app _ (σ, τ)) =
      ((h.restrict O hb).homotopy U).h.app _ (Hom.app (restrictLE S hO) σ, τ) := rfl

end Morphisms

section Constant

/-- The constant homotopy `H(σ, τ) = f(σ)` from a morphism `f` to itself. -/
def RelativeHomotopy.refl {S T : SimplicialPresheaf.{u} I M} (f : S ⟶ T) :
    RelativeHomotopy f f where
  homotopy _ := SSet.RelativeMorphism.Homotopy.refl _
  natural φ _ σ _ := Hom.app_pull f φ σ
  relative {U} _ x _ θ := ((Hom.toNatTrans f).app (op U)).naturality_apply θ.op x

/-- The constant homotopy of a morphism over the smooth simplices of `M` preserves the base maps. -/
theorem RelativeHomotopy.preservesBase_refl {S T : Over (smoothSimplices I M)} (f : S ⟶ T) :
    (RelativeHomotopy.refl f.left).PreservesBase :=
  fun σ _ => baseSimplex_app f σ

end Constant

end SimplicialPresheaf

end GlobalResolutions
