module

public import GlobalResolutions.CohesiveInvariance
public import GlobalResolutions.RelativeEquivalences
public import GlobalResolutions.SimplicialIntegration
public import HolFol.StrictLocalization

/-!
# Homotopy invariance of full smooth integration

Let `M` be a manifold. This file contains the consequences of the simplicial functor of
`GlobalResolutions.SimplicialIntegration` for homotopies and weak equivalences of `L∞`-algebroids
over `M`. They are Lemma 4.4 for polynomial homotopies, the first and the last assertion of
Theorem 4.5, and Corollaries 8.4 and 8.5 of the paper.

**Lemma 4.4.** Let `X` be connective and finitely generated in each degree, and let `F` and `G` be
`L∞`-morphisms from `X` to `Y`. A homotopy from `F` to `G` with polynomial coefficients is an edge
`e` of the mapping space from `X` to `Y`. It induces the homotopy `H(σ, τ) = e ∘ (σ, T[1]λ_τ)` from
`Int(F)` to `Int(G)`, where `λ_τ(t) = ∑ τ(i) t_i` for `τ : [p] → [1]` (`integrationHomotopy`,
`integrationEquiv_integrationHomotopy`). It is natural in the test set `U`, constant on the constant
simplices, and preserves the base maps. The lemma of the paper concerns more general cylinders
`E[1] × T[1]I → E'[1]`, with arbitrary smooth coefficients, which need not be pointed and need not
preserve the base maps. In the paper they arise from finite chains of polynomial cylinders, which
are joined to a single smooth cylinder. Here this is not needed: for projective modules the mapping
spaces are Kan complexes, and so a single polynomial cylinder is enough.

**Theorem 4.5.** Let `X` and `Y` be geometric `L∞`-algebroids over `M`: they are connective, and
their parts of fixed degree are finitely generated projective modules. Let `F : X → Y` be a weak
equivalence. Then there are a weak equivalence `G : Y → X` and homotopies over `M` from
`Int(F) ∘ Int(G)` and from `Int(G) ∘ Int(F)` to the identities. In particular `Int(F)` is a homotopy
equivalence of simplicial sets over each `U`. This is the first assertion of the theorem. It is not
necessary to know that the simplicial sets `Int(X)(U)` are Kan complexes. The last assertion is the
case of two geometric resolutions of a module of derivations. The second assertion says that the
functor `I = R ∘ Int` preserves weak equivalences, where `R` is the internal Kan replacement of
simplicial sheaves. The functor `R` is not considered here.

**Corollaries 8.4 and 8.5.** So the pull-back along `Int(F)` is a quasi-equivalence of the dg
categories of representations up to homotopy, for `Rep_sm^perf` and `Rep_sh^perf` and for the full
subcategories of the regular representations. All of this applies to each `L∞`-morphism between two
geometric resolutions of a module `𝔣` of derivations, because such a morphism is a weak equivalence.
The graded vector bundles of the representations have constant rank in each degree (`GradedBundle`).
If `M` has several components, the paper also admits ranks which depend on the component.

**The homotopy category.** Full smooth integration sends homotopic `L∞`-morphisms to morphisms with
the same homotopy class over `M`. So it induces a functor from the homotopy category of the
geometric `L∞`-algebroids to the homotopy category of the simplicial presheaves over `M`. By
`HolFol.geometricHomotopyCategoryEquivalence` the source is equivalent to the full subcategory of
the geometric objects of the localization of all connective `L∞`-algebroids at the
quasi-isomorphisms.

## Main definitions

* `integrationEdge`, `integrationHomotopy`: the image of an edge, and its homotopy.
* `integrationHomotopyFunctor`: full smooth integration on the homotopy categories.

## Main results

* `hasHomotopyOver_integrationMap`: Lemma 4.4 for polynomial homotopies.
* `exists_homotopyInverse_integrationMap`, `isHomotopyEquivOver_integrationMap`,
  `isSimplicialHomotopyEquiv_integrationMap`: the first assertion of Theorem 4.5.
* `isHomotopyEquivOver_integrationMap_of_isGeometricResolution`: the last assertion of Theorem 4.5,
  on geometric resolutions.
* `isQuasiEquivalence_pullback_integrationMap`: Corollary 8.4.
* `isQuasiEquivalence_pullback_integrationMap_of_isGeometricResolution`: Corollary 8.5.
-/

@[expose] public section

open CategoryTheory CategoryTheory.SimplicialCategory HolFol HolFol.LInfAlgebroidCat Opposite
open GlobalResolutions.Kernel.Bar
open GlobalResolutions.Kernel.CE
open GlobalResolutions.SimplicialPresheaf
open scoped ContDiff Manifold Simplicial

noncomputable section

namespace GlobalResolutions

universe v

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  {X Y : LInfAlgebroidCat (Cdga.ofComm ℝ C^∞⟮I, M; ℝ⟯)}

theorem integrationMap_id : integrationMap (𝟙 X) = 𝟙 (integration X) :=
  (integrationFunctor I M).map_id X

theorem integrationMap_comp {Z : LInfAlgebroidCat (Cdga.ofComm ℝ C^∞⟮I, M; ℝ⟯)} (F : X ⟶ Y)
    (G : Y ⟶ Z) : integrationMap (F ≫ G) = integrationMap F ≫ integrationMap G :=
  (integrationFunctor I M).map_comp F G

/-! ### Homotopies -/

section Homotopy

variable (hX : X.IsConnective) (hX' : X.IsDegreewiseFinite) {F G : X ⟶ Y}

/-- The image of an edge from `F` to `G` under full smooth integration. It is an edge of the mapping
space over the smooth simplices of `M` from `Int(F)` to `Int(G)`. -/
def integrationEdge (e : SSet.Edge (homEquiv' X Y F) (homEquiv' X Y G)) :
    SSet.Edge (homEquiv' (integration X) (integration Y) (integrationMap F))
      (homEquiv' (integration X) (integration Y) (integrationMap G)) :=
  .mk (integrationSimplex hX hX' e.edge)
    ((e.map (integrationSpace hX hX' Y)).src_eq.trans (integrationSimplex_homEquiv' hX hX' F))
    ((e.map (integrationSpace hX hX' Y)).tgt_eq.trans (integrationSimplex_homEquiv' hX hX' G))

/-- **Lemma 4.4 of the paper for polynomial homotopies.** Let `X` be connective and finitely
generated in each degree, and let `Y` be arbitrary. A homotopy `e` from `F` to `G` with polynomial
coefficients, that is, an edge of the mapping space, gives the homotopy
`H(σ, τ) = e ∘ (σ, T[1]λ_τ)` from `Int(F)` to `Int(G)`. It is natural in the test set `U` and
constant on the constant simplices. The lemma of the paper allows all smooth cylinders, also those
which do not preserve the base maps. -/
def integrationHomotopy (e : SSet.Edge (homEquiv' X Y F) (homEquiv' X Y G)) :
    RelativeHomotopy (integrationMap F).left (integrationMap G).left :=
  overEdgeHomotopy (integrationEdge hX hX' e) (isRelativeOver_integrationSimplex hX hX' e.edge)

/-- The formula `H(σ, τ) = e ∘ (σ, T[1]λ_τ)` for the homotopy of an edge `e`, in terms of the
simplices of the Chevalley–Eilenberg algebras. -/
theorem integrationEquiv_integrationHomotopy (e : SSet.Edge (homEquiv' X Y F) (homEquiv' X Y G))
    {U : TestOpen} {p : ℕ} (σ : (integration X).left.Simplex U p) (τ : Δ[1] _⦋p⦌) :
    integrationEquiv Y U p (((integrationHomotopy hX hX' e).homotopy U).h.app _ (σ, τ)) =
      (integrationEquiv X U p σ).actAlong hX hX' (n := 1) e.edge (SSet.stdSimplex.objEquiv τ) := rfl

/-- The homotopy of an edge preserves the base maps: the simplex `H(σ, τ)` has the same base map
`U × Δ^p → M` as `σ`. -/
theorem preservesBase_integrationHomotopy (e : SSet.Edge (homEquiv' X Y F) (homEquiv' X Y G)) :
    (integrationHomotopy hX hX' e).PreservesBase :=
  preservesBase_overEdgeHomotopy _ _

include hX hX' in
/-- **Lemma 4.4 for polynomial homotopies, existence.** If the mapping space has an edge from `F` to
`G`, then there is a homotopy over `M` from `Int(F)` to `Int(G)`. -/
theorem hasHomotopyOver_integrationMap
    (h : Nonempty (SSet.Edge (homEquiv' X Y F) (homEquiv' X Y G))) :
    HasHomotopyOver (integrationMap F) (integrationMap G) :=
  let ⟨e⟩ := h
  ⟨integrationHomotopy hX hX' e, preservesBase_integrationHomotopy hX hX' e⟩

include hX hX' in
/-- Homotopic `L∞`-morphisms have integrations which are joined by a finite chain of homotopies over
`M`. Here two `L∞`-morphisms are homotopic if they are joined by a finite chain of edges. -/
theorem homotopyRelOver_integrationMap (h : Homotopic F G) :
    homotopyRelOver I M (integrationMap F) (integrationMap G) := by
  induction h with
  | rel F G h => exact .rel _ _ (hasHomotopyOver_integrationMap hX hX' h)
  | refl F => exact .refl _
  | symm F G _ h => exact .symm _ _ h
  | trans F G L _ _ h h' => exact .trans _ _ _ h h'

end Homotopy

/-! ### Weak equivalences -/

section WeakEquivalence

variable (hX : X.IsConnective) (hX' : X.IsDegreewiseFinite) (hY : Y.IsConnective)
  (hY' : Y.IsDegreewiseFinite) [Module.Projective C^∞⟮I, M; ℝ⟯ X.carrier]
  [Module.Projective C^∞⟮I, M; ℝ⟯ Y.carrier] {F : X ⟶ Y} (hF : IsWeakEquiv F)

include hX hX' hY hY' hF

/-- **The first assertion of Theorem 4.5 of the paper: homotopy invariance of full smooth
integration.** Let `X` and `Y` be connective `L∞`-algebroids over `M` whose parts of fixed degree
are finitely generated projective modules over `C^∞(M)`, and let `F : X → Y` be a weak equivalence.
Then there are a weak equivalence `G : Y → X` and homotopies over `M` from `Int(F) ∘ Int(G)` to the
identity of `Int(Y)` and from `Int(G) ∘ Int(F)` to the identity of `Int(X)`. The homotopies are
natural in the test set `U`, constant on the constant simplices, and preserve the base maps. -/
theorem exists_homotopyInverse_integrationMap : ∃ G : Y ⟶ X, IsWeakEquiv G ∧
    HasHomotopyOver (integrationMap G ≫ integrationMap F) (𝟙 (integration Y)) ∧
    HasHomotopyOver (integrationMap F ≫ integrationMap G) (𝟙 (integration X)) := by
  obtain ⟨G, hG, h, h'⟩ := hF.exists_homotopyInverse_edge hX hY
  refine ⟨G, hG, ?_, ?_⟩
  · rw [← integrationMap_comp, ← integrationMap_id]
    exact hasHomotopyOver_integrationMap hY hY' h
  · rw [← integrationMap_comp, ← integrationMap_id]
    exact hasHomotopyOver_integrationMap hX hX' h'

/-- **The first assertion of Theorem 4.5**: the integration of a weak equivalence between geometric
`L∞`-algebroids is a homotopy equivalence over `M`. -/
theorem isHomotopyEquivOver_integrationMap : IsHomotopyEquivOver (integrationMap F) :=
  let ⟨G, _, h⟩ := exists_homotopyInverse_integrationMap hX hX' hY hY' hF
  ⟨integrationMap G, h⟩

/-- **The first assertion of Theorem 4.5, objectwise**: for each open subset `U` of some `ℝ^d` the
map `Int(F) : Int(X)(U) → Int(Y)(U)` is a homotopy equivalence of simplicial sets. -/
theorem isSimplicialHomotopyEquiv_integrationMap (U : TestOpen) :
    IsSimplicialHomotopyEquiv ((Hom.toNatTrans (integrationMap F).left).app (op U)) :=
  (isHomotopyEquivOver_integrationMap hX hX' hY hY' hF).isSimplicialHomotopyEquiv U

/-- **Corollary 8.4 of the paper: invariance of the representations up to homotopy.** Let
`F : X → Y` be a weak equivalence between geometric `L∞`-algebroids over `M`. The pull-back along
`Int(F)` is a quasi-equivalence of dg categories

* from `Rep_sm^perf(Int(Y))` to `Rep_sm^perf(Int(X))`,
* from the regular representations in `Rep_sm^perf(Int(Y))` to those in `Rep_sm^perf(Int(X))`,
* from `Rep_sh^perf(Int(Y))` to `Rep_sh^perf(Int(X))`, and
* from the regular representations in `Rep_sh^perf(Int(Y))` to those in `Rep_sh^perf(Int(X))`.

The graded bundles have constant rank in each degree, see `GradedBundle`. -/
theorem isQuasiEquivalence_pullback_integrationMap :
    (SheafRep.pullbackFunctor.{0, v} (integrationMap F).left).IsQuasiEquivalence ∧
    ((SheafRep.pullbackFunctor.{0, v} (integrationMap F).left).restrict
      (P := SheafRep.IsRegular (integration_hasManifoldVertices hY))
      (Q := SheafRep.IsRegular (integration_hasManifoldVertices hX))
        fun _ => SheafRep.IsRegular.pullback (integrationMap F).left _ _).IsQuasiEquivalence ∧
    (RepSh.pullbackFunctor.{0, v} (integrationMap F)).IsQuasiEquivalence ∧
    ((RepSh.pullbackFunctor.{0, v} (integrationMap F)).restrict
      (P := RepSh.IsRegular (integration_hasManifoldVertices hY))
      (Q := RepSh.IsRegular (integration_hasManifoldVertices hX))
        fun _ => RepSh.IsRegular.pullback (integrationMap F) _ _).IsQuasiEquivalence :=
  have h := isHomotopyEquivOver_integrationMap hX hX' hY hY' hF
  ⟨h.isQuasiEquivalence_pullback, h.isQuasiEquivalence_pullback_regular _ _,
    h.isQuasiEquivalence_pullback_sheafified, h.isQuasiEquivalence_pullback_sheafified_regular _ _⟩

end WeakEquivalence

/-! ### Geometric resolutions -/

section Resolution

variable {𝔣 : Submodule C^∞⟮I, M; ℝ⟯ (Derivation ℝ C^∞⟮I, M; ℝ⟯ C^∞⟮I, M; ℝ⟯)}
  (hX : IsGeometricResolution 𝔣 X) (hY : IsGeometricResolution 𝔣 Y)

include hX hY

/-- **The last assertion of Theorem 4.5: geometric resolutions.** Let `X` and `Y` be geometric
resolutions of a module `𝔣` of derivations of `C^∞(M)`, of any length. Then there is an
`L∞`-morphism from `X` to `Y`, and for each `L∞`-morphism `F` from `X` to `Y` the integration
`Int(F)` is a homotopy equivalence over `M` from `Int(X)` to `Int(Y)`. So the integrations of two
geometric resolutions of `𝔣` are equivalent. -/
theorem isHomotopyEquivOver_integrationMap_of_isGeometricResolution :
    Nonempty (X ⟶ Y) ∧ ∀ F : X ⟶ Y, IsHomotopyEquivOver (integrationMap F) :=
  have := hX.1.projective
  have := hY.1.projective
  ⟨hY.1.nonempty_hom hX.1.gr_eq_bot hX.1.anchor_mem, fun F =>
    isHomotopyEquivOver_integrationMap hX.1.gr_eq_bot hX.2 hY.1.gr_eq_bot hY.2
      (isWeakEquiv_of_isResolution hX.1 hY.1 F)⟩

/-- **Corollary 8.5 of the paper: coefficients on geometric resolutions.** Let `X` and `Y` be
geometric resolutions of a module `𝔣` of derivations of `C^∞(M)`, and let `F` be any `L∞`-morphism
from `X` to `Y`. The pull-back along `Int(F)` is a quasi-equivalence of dg categories from
`Rep_sm^perf(Int(Y))` to `Rep_sm^perf(Int(X))` and from `Rep_sh^perf(Int(Y))` to
`Rep_sh^perf(Int(X))`, and it restricts to quasi-equivalences of the full subcategories of the
regular representations. The graded bundles have constant rank in each degree, see
`GradedBundle`. -/
theorem isQuasiEquivalence_pullback_integrationMap_of_isGeometricResolution (F : X ⟶ Y) :
    (SheafRep.pullbackFunctor.{0, v} (integrationMap F).left).IsQuasiEquivalence ∧
    ((SheafRep.pullbackFunctor.{0, v} (integrationMap F).left).restrict
      (P := SheafRep.IsRegular (integration_hasManifoldVertices hY.1.gr_eq_bot))
      (Q := SheafRep.IsRegular (integration_hasManifoldVertices hX.1.gr_eq_bot))
        fun _ => SheafRep.IsRegular.pullback (integrationMap F).left _ _).IsQuasiEquivalence ∧
    (RepSh.pullbackFunctor.{0, v} (integrationMap F)).IsQuasiEquivalence ∧
    ((RepSh.pullbackFunctor.{0, v} (integrationMap F)).restrict
      (P := RepSh.IsRegular (integration_hasManifoldVertices hY.1.gr_eq_bot))
      (Q := RepSh.IsRegular (integration_hasManifoldVertices hX.1.gr_eq_bot))
        fun _ => RepSh.IsRegular.pullback (integrationMap F) _ _).IsQuasiEquivalence :=
  have := hX.1.projective
  have := hY.1.projective
  isQuasiEquivalence_pullback_integrationMap hX.1.gr_eq_bot hX.2 hY.1.gr_eq_bot hY.2
    (isWeakEquiv_of_isResolution hX.1 hY.1 F)

end Resolution

/-! ### The homotopy category -/

section HomotopyCategory

variable (I M) in
/-- **Full smooth integration on the homotopy categories.** The source is the homotopy category of
the geometric `L∞`-algebroids over `M`, that is, the full subcategory of the homotopy category of
the connective `L∞`-algebroids with projective modules on the objects which are finitely generated
in each degree. The target is the homotopy category of the simplicial presheaves over the smooth
simplices of `M`. The functor sends the homotopy class of an `L∞`-morphism `F` to the homotopy class
of `Int(F)` (`integrationHomotopyFunctor_map`). -/
def integrationHomotopyFunctor :
    (geometricClasses ℝ C^∞⟮I, M; ℝ⟯).FullSubcategory ⥤ HomotopyCategoryOver I M where
  obj X := (toHomotopyCategoryOver I M).obj (integration X.obj.as.obj.obj)
  map {X Y} f := Quot.liftOn f.hom
    (fun F => (toHomotopyCategoryOver I M).map (integrationMap F.hom.hom)) fun _ _ h =>
      toHomotopyCategoryOver_map_eq_iff.mpr <| homotopyRelOver_integrationMap X.obj.as.obj.property
        X.property ((HomRel.compClosure_iff_self (homotopyRel ℝ C^∞⟮I, M; ℝ⟯) _ _).mp h)
  map_id X := congrArg (toHomotopyCategoryOver I M).map (integrationMap_id (X := X.obj.as.obj.obj))
  map_comp {X Y Z} f g := by
    obtain ⟨⟨F⟩⟩ := f
    obtain ⟨⟨G⟩⟩ := g
    exact congrArg (toHomotopyCategoryOver I M).map (integrationMap_comp F.hom.hom G.hom.hom)

/-- The functor on the homotopy categories sends the class of an `L∞`-morphism `F` between geometric
`L∞`-algebroids to the class of `Int(F)`. -/
theorem integrationHomotopyFunctor_map {X Y : GeometricAlgebroid ℝ C^∞⟮I, M; ℝ⟯} (F : X ⟶ Y) :
    (integrationHomotopyFunctor I M).map
      (X := ⟨(toHomotopyCategory ℝ C^∞⟮I, M; ℝ⟯).obj X.obj, X.property⟩)
      (Y := ⟨(toHomotopyCategory ℝ C^∞⟮I, M; ℝ⟯).obj Y.obj, Y.property⟩)
      (ObjectProperty.homMk ((toHomotopyCategory ℝ C^∞⟮I, M; ℝ⟯).map F.hom)) =
        (toHomotopyCategoryOver I M).map (integrationMap F.hom.hom.hom) := rfl

end HomotopyCategory

end GlobalResolutions
