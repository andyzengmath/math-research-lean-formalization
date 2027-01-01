module

public import GlobalResolutions.CochainSimplicialSheaf
public import GlobalResolutions.CochainVertex
public import GlobalResolutions.SimplicialSheaves

/-!
# The simplicial presheaf of a dg algebra over the smooth functions

Let `𝓒` be a commutative dg algebra with a homomorphism `f` from the smooth functions on a manifold
`N` to the elements of degree zero, for example the Chevalley–Eilenberg algebra of an
`L∞`-algebroid over `N`. The simplicial sheaf of the simplices of `𝓒` is considered here as a
simplicial presheaf over `N` in the sense of `SimplicialPresheaf`: a vertex over `U` gives a smooth
map from `U` to `N`. The base maps of the simplices define a morphism to the simplicial presheaf of
the smooth simplices of `N`. So one obtains an object of the category `Over (smoothSimplices I N)`,
which is functorial in the dg algebra.

If the elements of `𝓒` of degree zero are the functions and there are no elements of negative
degree, then the vertices over `U` are the smooth maps from `U` to `N`. The constant simplices on
the vertices are those whose base map does not depend on the point of the simplex, and whose
homomorphism factors through the augmentation `𝓒 → C^∞(N)`.

## Main definitions

* `CochainSimplex.simplicialPresheaf`: the simplicial presheaf over `N`.
* `CochainSimplex.simplexEquiv`: its simplices over `U` are the simplices `CochainSimplex f U n`.
* `CochainSimplex.baseMap`: the base maps, as a morphism to the smooth simplices of `N`.
* `CochainSimplex.over`, `CochainSimplex.overMap`: the object of `Over (smoothSimplices I N)`, and
  the morphism which belongs to a homomorphism of dg algebras.
* `CochainSimplex.constantSimplex`: the constant simplex at a smooth map `U → N`.

## Main results

* `CochainSimplex.isSheaf_simplicialPresheaf`: the simplicial presheaf is a simplicial sheaf
  (Lemma 4.1).
* `CochainSimplex.hasManifoldVertices`: the vertices are the smooth maps to `N`.
* `CochainSimplex.map_vertex_eq_constantSimplex`, `CochainSimplex.eq_map_vertex_iff`: the constant
  simplices.
-/

@[expose] public section

open CategoryTheory HolFol Opposite Set
open GlobalResolutions.Kernel.Bar
open GlobalResolutions.Kernel.Bar.MCFunctions
open GlobalResolutions.Kernel.Bar.TestOpen
open GlobalResolutions.SimplicialPresheaf
open scoped ContDiff Manifold Simplicial

noncomputable section

namespace GlobalResolutions.Kernel.CE.CochainSimplex

universe u v

variable {F H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} {N : Type u} [TopologicalSpace N] [ChartedSpace H N]

section Presheaf

variable {C D D' : Type v} [Ring C] [Algebra ℝ C] [Ring D] [Algebra ℝ D] [Ring D'] [Algebra ℝ D']
  {𝓒 : Cdga ℝ C} {𝓓 : Cdga ℝ D} {𝓓' : Cdga ℝ D'} (f : 𝓒.Functions C^∞⟮I, N; ℝ⟯)
  {g : 𝓓.Functions C^∞⟮I, N; ℝ⟯} {g' : 𝓓'.Functions C^∞⟮I, N; ℝ⟯}

/-- **The simplicial presheaf over `N` of a dg algebra over the smooth functions on `N`.** Its
`n`-simplices over an open subset `U` of some `ℝ^d` are the simplices `CochainSimplex f U n`. A
vertex over `U` gives the smooth map from `U` to `N` which is its base map. -/
def simplicialPresheaf : SimplicialPresheaf.{max u v} I N where
  toFunctor := (simplicialSheaf f ⋙ sheafToPresheaf _ _).flip
  base {U} a t := (show CochainSimplex f U.domain 0 from a).base t center
  contMDiff_base {U} a := (show CochainSimplex f U.domain 0 from a).joint.contMDiff_center
  base_map {U _} h a t := congrArg
    (fun x => (show CochainSimplex f U.domain 0 from a).base x center)
    (Subtype.ext (ambient_apply h t.property))

/-- The simplicial presheaf `simplicialPresheaf f` is the presheaf of simplicial sets which
underlies the simplicial sheaf `simplicialSheaf f`. -/
theorem toFunctor_simplicialPresheaf : (simplicialPresheaf f).toFunctor =
    (simplicialSheaf f ⋙ sheafToPresheaf _ _).flip := rfl

/-- The `n`-simplices of the simplicial presheaf over `U` are the simplices
`CochainSimplex f U n`. -/
def simplexEquiv (U : TestOpen) (n : ℕ) :
    (simplicialPresheaf f).Simplex U n ≃ CochainSimplex f U.domain n := .refl _

variable {f} {U V : TestOpen} {m n : ℕ}

/-- An operator `θ` acts on the simplices by the pull-back along the affine map which belongs to
`θ`. -/
theorem simplexEquiv_map (θ : ⦋m⦌ ⟶ ⦋n⦌) (σ : (simplicialPresheaf f).Simplex U n) :
    simplexEquiv f U m (((simplicialPresheaf f).toFunctor.obj (op U)).map θ.op σ) =
      (simplexEquiv f U n σ).pullback (SSet.stdSimplex.objEquiv.symm θ) := rfl

/-- A smooth map `h : V → U` acts on the simplices by the change of the parameters. -/
theorem simplexEquiv_pull (h : V ⟶ U) (σ : (simplicialPresheaf f).Simplex U n) :
    simplexEquiv f V n (pull h σ) = (simplexEquiv f U n σ).change h.smooth := rfl

theorem base_simplicialPresheaf (v : (simplicialPresheaf f).Simplex U 0) (x : U.domain) :
    (simplicialPresheaf f).base v x = (simplexEquiv f U 0 v).base x center := rfl

variable (f) in
/-- **Lemma 4.1.** The simplicial presheaf of a dg algebra over the smooth functions is a simplicial
sheaf. -/
theorem isSheaf_simplicialPresheaf : (simplicialPresheaf f).IsSheaf := isSheaf f

variable (f) in
/-- The simplicial sheaf which belongs to the simplicial presheaf `simplicialPresheaf f` is
`simplicialSheaf f`. -/
theorem simplicialSheaf_isSheaf_simplicialPresheaf :
    (isSheaf_simplicialPresheaf f).simplicialSheaf = simplicialSheaf f := rfl

/-- The morphism of simplicial presheaves over `N` which belongs to a homomorphism `φ : 𝓓 → 𝓒` of dg
algebras which is the identity on the functions on `N`. It sends a simplex of `𝓒` with the
homomorphism `Φ` to the simplex of `𝓓` with the homomorphism `Φ ∘ φ` and the same base map. -/
def simplicialPresheafMap (φ : CdgaHom 𝓓 𝓒) (hφ : φ.IsOver g f) :
    simplicialPresheaf f ⟶ simplicialPresheaf g where
  toNatTrans :=
    { app := fun _ => { app := fun _ => ↾fun a => a.comp φ hφ } }
  base_app _ := rfl

theorem simplexEquiv_simplicialPresheafMap (φ : CdgaHom 𝓓 𝓒) (hφ : φ.IsOver g f)
    (σ : (simplicialPresheaf f).Simplex U n) :
    simplexEquiv g U n (Hom.app (simplicialPresheafMap φ hφ) σ) =
      (simplexEquiv f U n σ).comp φ hφ := rfl

variable (f) in
theorem simplicialPresheafMap_id :
    simplicialPresheafMap (.id 𝓒) (CdgaHom.isOver_id f) = 𝟙 (simplicialPresheaf f) := rfl

theorem simplicialPresheafMap_comp (φ : CdgaHom 𝓓 𝓒) (hφ : φ.IsOver g f) (ψ : CdgaHom 𝓓' 𝓓)
    (hψ : ψ.IsOver g' g) : simplicialPresheafMap (φ.comp ψ) (hφ.comp hψ) =
      simplicialPresheafMap φ hφ ≫ simplicialPresheafMap ψ hψ := rfl

/-! ### Vertices and constant simplices -/

variable (hf : f.IsConnected) (hg : g.IsConnected)

include hf in
/-- **The vertices are the smooth maps to `N`.** Each smooth map from `U` to `N` belongs to exactly
one vertex over `U`, if the elements of degree zero of `𝓒` are the functions and there are no
elements of negative degree. -/
theorem hasManifoldVertices : (simplicialPresheaf f).HasManifoldVertices := by
  intro U y
  refine ⟨vertexOfJoint hf (.of_vertex 0 y), rfl, fun a ha => ?_⟩
  refine vertex_ext hf (f := f) (funext fun x => funext fun t => ?_)
  rw [Subsingleton.elim t center]
  exact congrFun ha x

/-- **The constant `n`-simplex at a smooth map `y : U → N`.** Its base map is `(x, t) ↦ y x`, and
its homomorphism is the composition of the augmentation `𝓒 → C^∞(N)` with the pull-back of functions
along `y`. -/
def constantSimplex (y : C^∞⟮𝓘(ℝ, Fin U.dim → ℝ), U.domain; I, N⟯) (n : ℕ) :
    (simplicialPresheaf f).Simplex U n :=
  (simplexEquiv f U n).symm (constant hf (.of_vertex n y))

/-- The constant zero-dimensional simplex at `y` is the vertex which belongs to `y`. -/
theorem base_constantSimplex (y : C^∞⟮𝓘(ℝ, Fin U.dim → ℝ), U.domain; I, N⟯) :
    (simplicialPresheaf f).base (constantSimplex hf y 0) = y := rfl

/-- **The constant simplices on the vertices.** The operator from the vertices to the `n`-simplices
sends a vertex `v` to the constant simplex at the smooth map of `v`. -/
theorem map_vertex_eq_constantSimplex (θ : ⦋n⦌ ⟶ ⦋0⦌) (v : (simplicialPresheaf f).Simplex U 0) :
    ((simplicialPresheaf f).toFunctor.obj (op U)).map θ.op v =
      constantSimplex hf ⟨(simplicialPresheaf f).base v, (simplicialPresheaf f).contMDiff_base v⟩
        n :=
  pullback_vertex hf (simplexEquiv f U 0 v) (SSet.stdSimplex.objEquiv.symm θ)

/-- **The characterization of the constant simplices.** An `n`-simplex `σ` over `U` is the constant
simplex at a vertex `v` if and only if its base map is `(x, t) ↦ y x`, where `y : U → N` is the
smooth map of `v`, and its homomorphism is the composition of the augmentation with the pull-back of
functions along `y`. -/
theorem eq_map_vertex_iff (θ : ⦋n⦌ ⟶ ⦋0⦌) (v : (simplicialPresheaf f).Simplex U 0)
    (σ : (simplicialPresheaf f).Simplex U n) :
    σ = ((simplicialPresheaf f).toFunctor.obj (op U)).map θ.op v ↔
      (∀ x t, (simplexEquiv f U n σ).base x t = (simplicialPresheaf f).base v x) ∧
        ∀ c, (simplexEquiv f U n σ).map.toAlgHom c =
          (functions (Joint.of_vertex n ⟨(simplicialPresheaf f).base v,
            (simplicialPresheaf f).contMDiff_base v⟩)).hom (hf.augmentation c) :=
  eq_pullback_vertex_iff hf (simplexEquiv f U 0 v) (SSet.stdSimplex.objEquiv.symm θ)
    (simplexEquiv f U n σ)

/-- The morphism which belongs to a homomorphism of dg algebras sends constant simplices to constant
simplices. -/
theorem app_constantSimplex (φ : CdgaHom 𝓓 𝓒) (hφ : φ.IsOver g f)
    (y : C^∞⟮𝓘(ℝ, Fin U.dim → ℝ), U.domain; I, N⟯) (n : ℕ) :
    Hom.app (simplicialPresheafMap φ hφ) (constantSimplex hf y n) = constantSimplex hg y n :=
  comp_constant hf hg (.of_vertex n y) φ hφ

end Presheaf

/-! ### The morphism to the smooth simplices of the base -/

section Over

variable {C D D' : Type u} [Ring C] [Algebra ℝ C] [Ring D] [Algebra ℝ D] [Ring D'] [Algebra ℝ D']
  {𝓒 : Cdga ℝ C} {𝓓 : Cdga ℝ D} {𝓓' : Cdga ℝ D'} (f : 𝓒.Functions C^∞⟮I, N; ℝ⟯)
  {g : 𝓓.Functions C^∞⟮I, N; ℝ⟯} {g' : 𝓓'.Functions C^∞⟮I, N; ℝ⟯}

/-- The base maps of the simplices of a dg algebra, as a morphism to the simplicial presheaf of the
smooth simplices of `N`. Here `N` and the dg algebra are in the same universe. -/
def baseMap : simplicialPresheaf f ⟶ smoothSimplices I N where
  toNatTrans :=
    { app := fun U =>
        { app := fun n => ↾fun a : CochainSimplex f (unop U).domain (unop n).len =>
            (⟨a.base, a.joint⟩ : SmoothSimplex I N (unop U) (unop n).len) } }
  base_app _ := rfl

/-- The image of a simplex in the smooth simplices of `N` is its base map. -/
theorem baseMap_app {U : TestOpen} {n : ℕ} (σ : (simplicialPresheaf f).Simplex U n) :
    (show SmoothSimplex I N U n from Hom.app (baseMap f) σ).1 = (simplexEquiv f U n σ).base := rfl

/-- **The simplicial presheaf of a dg algebra over the smooth functions on `N`, with its morphism to
the smooth simplices of `N`.** The morphism sends a simplex to its base map. -/
def over : Over (smoothSimplices I N) := .mk (baseMap f)

theorem over_left : (over f).left = simplicialPresheaf f := rfl

theorem over_hom : (over f).hom = baseMap f := rfl

variable {f}

theorem simplicialPresheafMap_baseMap (φ : CdgaHom 𝓓 𝓒) (hφ : φ.IsOver g f) :
    simplicialPresheafMap φ hφ ≫ baseMap g = baseMap f := rfl

/-- The morphism over the smooth simplices of `N` which belongs to a homomorphism `φ : 𝓓 → 𝓒` of dg
algebras which is the identity on the functions on `N`. It does not change the base maps of the
simplices. -/
def overMap (φ : CdgaHom 𝓓 𝓒) (hφ : φ.IsOver g f) : over f ⟶ over g :=
  Over.homMk (simplicialPresheafMap φ hφ) (simplicialPresheafMap_baseMap φ hφ)

theorem overMap_left (φ : CdgaHom 𝓓 𝓒) (hφ : φ.IsOver g f) :
    (overMap φ hφ).left = simplicialPresheafMap φ hφ := rfl

theorem overMap_congr {φ ψ : CdgaHom 𝓓 𝓒} (h : φ = ψ) (hφ : φ.IsOver g f) (hψ : ψ.IsOver g f) :
    overMap φ hφ = overMap ψ hψ := by
  subst h
  rfl

variable (f) in
theorem overMap_id : overMap (.id 𝓒) (CdgaHom.isOver_id f) = 𝟙 (over f) := rfl

theorem overMap_comp (φ : CdgaHom 𝓓 𝓒) (hφ : φ.IsOver g f) (ψ : CdgaHom 𝓓' 𝓓)
    (hψ : ψ.IsOver g' g) :
    overMap (φ.comp ψ) (hφ.comp hψ) = overMap φ hφ ≫ overMap ψ hψ := rfl

end Over

end GlobalResolutions.Kernel.CE.CochainSimplex
