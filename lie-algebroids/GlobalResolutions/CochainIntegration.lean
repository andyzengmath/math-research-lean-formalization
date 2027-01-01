module

public import GlobalResolutions.CochainSimplicialPresheaf
public import GlobalResolutions.SheafRepresentations
public import HolFol.CochainCdga
public import HolFol.PolynomialMappings

/-!
# Full smooth integration as a functor

Let `M` be a manifold, and let `E` be an `L∞`-algebroid over `M`. In Section 4.1 of the paper the
full smooth integration of `E` is defined by

`Int(E)_n(U) = Map_NQ(U × T[1]Δ^n, E[1])`,

for the open subsets `U` of the spaces `ℝ^d`. A simplex over `U` is a base map `σ : U × Δ^n → M`,
which is smooth up to the faces, together with a homomorphism of dg algebras from the
Chevalley–Eilenberg algebra `CE(E)` to the forms along the simplex with smooth dependence on `U`,
which extends the pull-back of functions along `σ`.

Here `E` is an object `X` of the category `HolFol.LInfAlgebroidCat` over the algebra of the smooth
functions on `M`. The elements of its module are the sections of `E[1]`, and the morphisms are the
`L∞`-morphisms. The algebra `CE(E)` is the algebra `HolFol.ceCdga X.str` of the multilinear
cochains. Its elements are the finite sums of cochains of fixed degrees. A cochain of degree `n` is
a functional on the words in the sections of `E[1]` with values in `C^∞(M)` which is linear over
`C^∞(M)` in each letter and vanishes on the words whose degree is not `-n`.

An `L∞`-morphism `F : X ⟶ Y` induces the pull-back of cochains `F^* : CE(Y) → CE(X)`
(`HolFol.cePull`), and the composition with `F^*` sends the simplices of `X` to the simplices of `Y`
with the same base map. So full smooth integration is a covariant functor to the simplicial
presheaves over `M` with a morphism to the smooth simplices of `M`.

In the paper the homogeneous parts `E_i` of `E` are vector bundles of finite rank, and they lie in
the homological degrees `i ≥ 0`, which are the degrees `-(i + 1)` of `X`. Infinitely many of these
bundles can be nonzero, and the paper requires that the maps of dg manifolds are geometric in each
degree. Under these hypotheses `CE(E)` is the free graded commutative algebra over `C^∞(M)` on the
sections of the dual bundles (`Kernel.CE.splitEquiv`). The homomorphisms of dg algebras which extend
the pull-back of functions along `σ` correspond to families of fields which satisfy the anchor
equation and the higher flatness equations. The field with the index `i` is a form of degree `i + 1`
along the simplex with values in the pull-back of `E_i` along `σ` (`integrationIso` in
`GlobalResolutions.CochainComparison`). So each such homomorphism is geometric in each degree, and
the simplices are those of the paper.

The definition and the sheaf property (Lemma 4.1) do not need these hypotheses: for other `X` the
description of the simplices by homomorphisms is taken as the definition. For the description of the
vertices the module of `X` has to lie in negative degrees.

The manifold `M` belongs to the universe `Type`, because `HolFol.LInfAlgebroidCat` uses one universe
for the field `ℝ`, the algebra and the modules.

## Main definitions

* `integration X`: full smooth integration as an object of `Over (smoothSimplices I M)`.
* `integrationFunctor I M`: full smooth integration as a functor.
* `integrationEquiv X U n`: the simplices of `integration X` are the simplices
  `CochainSimplex (ceFunctions X.str) U n`.

## Main results

* `integration_isSheaf`: full smooth integration is a simplicial sheaf (Lemma 4.1).
* `integration_hasManifoldVertices`: the vertices are the smooth maps to `M`.
* `HolFol.augmentation_ofCochain`: the augmentation of the Chevalley–Eilenberg algebra is the value
  of the cochains on the empty word.
* `eq_map_vertex_integration_iff`: the characterization of the constant simplices.
-/

@[expose] public section

open CategoryTheory HolFol Opposite Set
open GlobalResolutions.Kernel.Bar
open GlobalResolutions.Kernel.Bar.MCFunctions
open GlobalResolutions.Kernel.CE
open GlobalResolutions.SimplicialPresheaf (Hom SmoothSimplex pull smoothSimplices)
open scoped ContDiff Manifold Simplicial

noncomputable section

/-! ### The augmentation of the Chevalley–Eilenberg algebra -/

namespace HolFol

open GSym

/-- **The augmentation of the Chevalley–Eilenberg algebra.** Let the module of the `L∞`-algebroid
`s` over the commutative algebra `A` be zero in all degrees `i ≥ 0`. Then the augmentation
`CE(s) → A` sends a cochain `φ` to its value `φ 1` on the empty word. -/
theorem augmentation_ofCochain {A W : Type*} [CommRing A] [Algebra ℝ A] [AddCommGroup W]
    [Module ℝ W] [Module A W] {𝓦 : GrModule (Cdga.ofComm ℝ A) W} (s : LInfAlgebroid 𝓦)
    (neg : ∀ i, 0 ≤ i → 𝓦.gr i = ⊥) {n : ℤ} (φ : cochains 𝓦 n) :
    (isConnected_ceFunctions s neg).augmentation (CEAlg.ofCochain n φ) =
      (φ : GSym 𝓦.gr →ₗ[ℝ] A) 1 := by
  have hf := isConnected_ceFunctions s neg
  rcases eq_or_ne n 0 with rfl | hn
  · obtain ⟨a, ha⟩ := hf.exists_eq _ (ofCochain_mem_ceCdga_gr s φ)
    rw [← ha, hf.augmentation_functions]
    rw [ceFunctions_apply] at ha
    rw [← CEAlg.ofCochain_injective 0 ha]
    exact ((congrArg (· • a) counit_one).trans (one_smul ℝ a)).symm
  · rw [hf.augmentation_of_mem hn (ofCochain_mem_ceCdga_gr s φ)]
    have h := φ.2.1 (i := 0) (x := 1) SetLike.GradedOne.one_mem
    exact ((Cdga.mem_ofComm_gr.mp h).resolve_left (by omega)).symm

end HolFol

/-! ### Full smooth integration -/

namespace GlobalResolutions

universe v

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]

section Objects

variable (X : LInfAlgebroidCat (Cdga.ofComm ℝ C^∞⟮I, M; ℝ⟯))

/-- **Full smooth integration of an `L∞`-algebroid.** The `n`-simplices over `U` are the maps of dg
manifolds from `U × T[1]Δ^n` to `X`: a base map `σ : U × Δ^n → M` and a homomorphism of dg algebras
from the Chevalley–Eilenberg algebra of `X` to the forms along the simplex which extends the
pull-back of functions along `σ`. This is a simplicial presheaf over `M`, together with the morphism
to the smooth simplices of `M` which sends a simplex to its base map. -/
def integration : Over (smoothSimplices I M) := CochainSimplex.over (ceFunctions X.str)

/-- The `n`-simplices of the full smooth integration of `X` over `U` are the `n`-simplices over `U`
of the Chevalley–Eilenberg algebra of `X`. -/
def integrationEquiv (U : TestOpen) (n : ℕ) :
    (integration X).left.Simplex U n ≃ CochainSimplex (ceFunctions X.str) U.domain n :=
  CochainSimplex.simplexEquiv (ceFunctions X.str) U n

variable {X} {U V : TestOpen} {m n : ℕ}

/-- An operator `θ` acts on the simplices of the full smooth integration by the pull-back along the
affine map of simplices which belongs to `θ`. -/
theorem integrationEquiv_map (θ : ⦋m⦌ ⟶ ⦋n⦌) (σ : (integration X).left.Simplex U n) :
    integrationEquiv X U m (((integration X).left.toFunctor.obj (op U)).map θ.op σ) =
      (integrationEquiv X U n σ).pullback (SSet.stdSimplex.objEquiv.symm θ) := rfl

/-- A smooth map `h : V → U` acts on the simplices of the full smooth integration by the change of
the parameters. -/
theorem integrationEquiv_pull (h : V ⟶ U) (σ : (integration X).left.Simplex U n) :
    integrationEquiv X V n (pull h σ) = (integrationEquiv X U n σ).change h.smooth := rfl

/-- The morphism to the smooth simplices of `M` sends a simplex to its base map. -/
theorem integration_hom_app (σ : (integration X).left.Simplex U n) :
    (show SmoothSimplex I M U n from Hom.app (integration X).hom σ).1 =
      (integrationEquiv X U n σ).base := rfl

/-- The smooth map from `U` to `M` which belongs to a vertex over `U` is its base map. -/
theorem base_integration (v : (integration X).left.Simplex U 0) (x : U.domain) :
    (integration X).left.base v x = (integrationEquiv X U 0 v).base x center := rfl

variable (X) in
/-- **Full smooth integration is a simplicial sheaf** (Lemma 4.1 of the paper). For each `n` the
`n`-simplices form a sheaf on the site of the open subsets of the spaces `ℝ^d`. By
`SimplicialPresheaf.isSheaf_iff` this means that the simplices can be glued on open covers. In
particular there is exactly one `n`-simplex over the empty set
(`SimplicialPresheaf.IsSheaf.existsUnique_of_isEmpty`). -/
theorem integration_isSheaf : (integration X).left.IsSheaf :=
  CochainSimplex.isSheaf_simplicialPresheaf _

/-- **The vertices of full smooth integration are the smooth maps to `M`.** Let the module of `X`
lie in negative degrees. Then each smooth map from `U` to `M` belongs to exactly one vertex over
`U`. -/
theorem integration_hasManifoldVertices (hX : X.IsConnective) :
    (integration X).left.HasManifoldVertices :=
  CochainSimplex.hasManifoldVertices (isConnected_ceFunctions X.str hX)

/-- **The constant simplices of full smooth integration.** Let the module of `X` lie in negative
degrees. An `n`-simplex `σ` over `U` is the constant simplex at a vertex `v` if and only if its base
map is `(x, t) ↦ y x`, where `y : U → M` is the smooth map of `v`, and its homomorphism sends each
cochain `φ` to the function `(x, t) ↦ φ(1)(y x)`, where `φ(1)` is the value of `φ` on the empty
word. -/
theorem eq_map_vertex_integration_iff (hX : X.IsConnective) (θ : ⦋n⦌ ⟶ ⦋0⦌)
    (v : (integration X).left.Simplex U 0) (σ : (integration X).left.Simplex U n) :
    σ = ((integration X).left.toFunctor.obj (op U)).map θ.op v ↔
      (∀ x t, (integrationEquiv X U n σ).base x t = (integration X).left.base v x) ∧
        ∀ (i : ℤ) (φ : cochains X.dg.toGrModule i),
          (integrationEquiv X U n σ).map.toAlgHom (CEAlg.ofCochain i φ) =
            (functions (Joint.of_vertex n ⟨(integration X).left.base v,
              (integration X).left.contMDiff_base v⟩)).hom
                ((φ : GSym X.dg.gr →ₗ[ℝ] C^∞⟮I, M; ℝ⟯) 1) := by
  have hf := isConnected_ceFunctions X.str hX
  refine (CochainSimplex.eq_map_vertex_iff hf θ v σ).trans (and_congr_right fun _ => ?_)
  constructor
  · intro h i φ
    rw [← augmentation_ofCochain X.str hX φ]
    exact h _
  · intro h c
    induction c using CEAlg.induction_on with
    | zero => rw [map_zero, map_zero, map_zero]
    | ofCochain i φ =>
      rw [augmentation_ofCochain X.str hX φ]
      exact h i φ
    | add c c' hc hc' => rw [map_add, map_add, map_add, hc, hc']

end Objects

/-! ### Functoriality -/

section Functor

variable {X Y Z : LInfAlgebroidCat (Cdga.ofComm ℝ C^∞⟮I, M; ℝ⟯)}

/-- The morphism of the full smooth integrations which belongs to an `L∞`-morphism `F : X ⟶ Y`. A
simplex of `X` with the homomorphism `Φ : CE(X) → Ω` is sent to the simplex of `Y` with the
homomorphism `Φ ∘ F^*`, where `F^* : CE(Y) → CE(X)` is the pull-back of cochains. The base map of
the simplex does not change. -/
def integrationMap (F : X ⟶ Y) : integration X ⟶ integration Y :=
  CochainSimplex.overMap (cePull F) (cePull_isOver F)

/-- The action of an `L∞`-morphism `F` on the simplices is the composition with the pull-back of
cochains. -/
theorem integrationEquiv_integrationMap (F : X ⟶ Y) {U : TestOpen} {n : ℕ}
    (σ : (integration X).left.Simplex U n) :
    integrationEquiv Y U n (Hom.app (integrationMap F).left σ) =
      (integrationEquiv X U n σ).comp (cePull F) (cePull_isOver F) := rfl

variable (I M) in
/-- **Full smooth integration as a functor** from the category of the `L∞`-algebroids over the
smooth functions on `M` with the `L∞`-morphisms to the category of the simplicial presheaves over
`M` with a morphism to the smooth simplices of `M`. -/
def integrationFunctor :
    LInfAlgebroidCat (Cdga.ofComm ℝ C^∞⟮I, M; ℝ⟯) ⥤ Over (smoothSimplices I M) where
  obj := integration
  map := integrationMap
  map_id X := (CochainSimplex.overMap_congr (cePull_id X.str) _ _).trans
    (CochainSimplex.overMap_id _)
  map_comp F G := (CochainSimplex.overMap_congr (cePull_comp G F) _ _).trans
    (CochainSimplex.overMap_comp _ (cePull_isOver F) _ (cePull_isOver G))

theorem integrationFunctor_obj (X : LInfAlgebroidCat (Cdga.ofComm ℝ C^∞⟮I, M; ℝ⟯)) :
    (integrationFunctor I M).obj X = integration X := rfl

theorem integrationFunctor_map (F : X ⟶ Y) :
    (integrationFunctor I M).map F = integrationMap F := rfl

/-- If one forgets the morphism to the smooth simplices of `M`, full smooth integration is a functor
to the simplicial presheaves over `M`. So an `L∞`-morphism `F : X ⟶ Y` induces a dg functor from the
representations up to homotopy of the full smooth integration of `Y` to those of the full smooth
integration of `X`. -/
example (F : X ⟶ Y) :
    DGFunctor ℝ (SheafRep.{0, v} (integration Y).left) (SheafRep.{0, v} (integration X).left) :=
  SheafRep.pullbackFunctor ((integrationFunctor I M ⋙ Over.forget _).map F)

end Functor

end GlobalResolutions
