module

public import GlobalResolutions.IntegrationInvariance
public import GlobalResolutions.TangentIntegration
public import HolFol.StrictMorphisms
public import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations

/-!
# The zero algebroid and the failure of path lifting

This file contains the integration of the zero algebroid, which is used in the proof of
Proposition 4.6 of the paper, and the edge which has no lift. The other integration in this proof,
`Int(T M) = S_sm(M)`, is proved in `GlobalResolutions.TangentIntegration`.

**The zero algebroid.** Let the module of an `L∞`-algebroid over `C^∞(M)` be zero. Then each element
of its Chevalley–Eilenberg algebra is a function on `M`. So the differential of this algebra is
zero, and the pull-back of each smooth function along the base map of a simplex is constant along
the simplex. Because the smooth functions separate the points of `M`, each simplex is constant. This
is the formula `Int(0_M) = c(y M)`, where `y M` is the sheaf of the smooth maps to `M`, and `c` is
the constant simplicial object.

**The edge without a lift.** Let `M = ℝ`. The inclusion `0 → T ℝ` is a strict morphism between
geometric resolutions. In the connective convention the fibrations are the strict morphisms which
are surjective in the positive homological degrees. The module of the derivations lies in the
homological degree `0`, so `0 → T ℝ` has this property. By `isIso_integration_tangentAlgebroid` the
simplices of `T ℝ` are the smooth simplices of `ℝ`. The edge `γ(t) = t` of `T ℝ` over the point
starts at the image of the vertex `0` of the zero algebroid, but it is not the image of an edge,
because the edges of the zero algebroid are constant. So the map `Int(0)(pt) → Int(T ℝ)(pt)` of
simplicial sets does not have the right lifting property with respect to the inclusion of the vertex
`0` in `Δ[1]`. In particular it is not a Kan fibration. This argument uses only the vertices of `γ`.
So it remains valid after the composition with a map `j : Int(T ℝ)(pt) ⟶ Z` which is injective on
the vertices.

The set of the simplices over the point is the stalk at the point `p_0` of the paper. Proposition
4.6 is a statement about the composition `I = R ∘ Int` of full smooth integration with the internal
Kan replacement `R`. The results of this file are results about `Int`. Local fibrations and the
compositions of `Int` with functors `R` are treated in `GlobalResolutions.IntegrationFibrations`,
see `exists_isConnectiveFibration_not_isLocalFibration`.

## Main definitions

* `SimplicialPresheaf.constantSimplices I M`: the constant simplices of `M`, as an object of
  `Over (smoothSimplices I M)`.
* `integrationConstantIso X`: the isomorphism between the full smooth integration of `X` and the
  constant simplices of `M`, if the module of `X` is zero.
* `zeroAlgebroid I M`, `zeroToTangent I M`: the zero algebroid and its morphism to the tangent
  algebroid.
* `integrationZeroToTangent`: the map `Int(0) ⟶ Int(T ℝ)` of simplicial presheaves.
* `unitEdge`: the edge `γ(t) = t`.

## Main results

* `Kernel.CE.CochainSimplex.eq_constant_of_surjective`: if each element of a dg algebra is a
  function, then each of its simplices is constant.
* `exists_linearPart_zeroToTangent_eq_of_ne`: the morphism `0 → T M` is surjective in all degrees
  except the homological degree `0`.
* `vertex_app_zeroToTangent`, `vertex_unitEdge`: the vertices of a simplex which comes from the zero
  algebroid are equal, and the vertices of the edge `γ` are `0` and `1`.
* `face_unitEdge`, `app_ne_unitEdge`: the edge `γ` starts at the image of a vertex, and it is not
  the image of an edge.
* `not_hasLiftingProperty_zeroToTangent_comp`, `not_hasLiftingProperty_zeroToTangent`,
  `not_fibration_zeroToTangent`: the failure of path lifting.
* `exists_strict_not_fibration`: there is a strict morphism which is surjective in the positive
  homological degrees and whose full smooth integration is not a Kan fibration over the point.
-/

@[expose] public section

open CategoryTheory HolFol Opposite Set
open GlobalResolutions.Kernel GlobalResolutions.Kernel.CE
open GlobalResolutions.Kernel.Bar
open GlobalResolutions.Kernel.Bar.MCFunctions
open GlobalResolutions.Kernel.Bar.TestOpen
open GlobalResolutions.SimplicialPresheaf
open scoped ContDiff Manifold Simplicial

noncomputable section

universe u

/-! ### `L∞`-algebroids on the zero module -/

namespace HolFol

open GSym

/-- If the module of an `L∞`-algebroid over the commutative algebra `A` is zero, then each element
of its Chevalley–Eilenberg algebra is an element of `A`. -/
theorem surjective_ceFunctions {A W : Type*} [CommRing A] [Algebra ℝ A] [AddCommGroup W]
    [Module ℝ W] [Module A W] [Subsingleton W] {𝓦 : GrModule (Cdga.ofComm ℝ A) W}
    (s : LInfAlgebroid 𝓦) : Function.Surjective (ceFunctions s).toAlgHom := by
  have hf := isConnected_ceFunctions s fun i _ => Subsingleton.elim _ _
  intro c
  induction c using CEAlg.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | ofCochain n φ =>
    rcases eq_or_ne n 0 with rfl | hn
    · exact hf.exists_eq _ (ofCochain_mem_ceCdga_gr s φ)
    · have h₁ : (φ : GSym 𝓦.gr →ₗ[ℝ] A) 1 = 0 :=
        (Cdga.mem_ofComm_gr.mp (φ.2.1 (i := 0) (x := 1) SetLike.GradedOne.one_mem)).resolve_left
          (by omega)
      have h : φ = 0 := Subtype.ext <| GSym.hom_ext h₁ fun _ x _ _ _ => by
        rw [Subsingleton.elim x 0, map_zero, zero_mul, map_zero, map_zero]
      exact ⟨0, (map_zero _).trans ((congrArg (CEAlg.ofCochain n) h).trans (map_zero _)).symm⟩
  | add c c' hc hc' =>
    obtain ⟨a, rfl⟩ := hc
    obtain ⟨b, rfl⟩ := hc'
    exact ⟨a + b, map_add _ _ _⟩

/-- An `L∞`-morphism whose source is the zero module is strict. -/
theorem LInfAlgebroidCat.isStrict_of_subsingleton {k A : Type u} [Field k] [CharZero k] [Ring A]
    [Algebra k A] {𝓐 : Cdga k A} {X Y : LInfAlgebroidCat 𝓐} [Subsingleton X.carrier]
    (F : X ⟶ Y) : IsStrict F := by
  refine isStrict_iff.mpr fun c => ?_
  obtain ⟨r, rfl⟩ := (bijective_algebraMap (k := k) X.dg.gr).surjective c
  rw [Subsingleton.elim (GSym.letter _ _) 0, map_zero, map_zero, Algebra.algebraMap_eq_smul_one,
    map_smul, F.F_one, smul_zero]

end HolFol

namespace GlobalResolutions

/-! ### Dg algebras which consist of functions -/

section Constant

variable {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N] [T2Space N]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {P : Set X} {p : ℕ}

/-- A smooth family of simplices consists of constant simplices if the differentials along the
simplex of the pull-backs of the smooth functions vanish. -/
theorem Kernel.Bar.MCFunctions.Joint.eq_of_d_functions {σ : P → ordered p → N} (h : Joint I σ)
    (hd : ∀ b : C^∞⟮I, N; ℝ⟯, ScalarFamily.d P p ((functions h).hom b) = 0) (x : P)
    (s t : ordered p) : σ x s = σ x t := by
  refine eq_of_forall_contMDiffMap (I := I) fun b => ?_
  have hu := h.smoothFunction b
  have h₀ : ∀ r ∈ ordered p, fderivWithin ℝ (fun s => onProduct (fun x t => b (σ x t)) (x.val, s))
      (ordered p) r = 0 := fun r hr => ContinuousLinearMap.ext fun v =>
    (ScalarFamily.oneValue_d_ofFunction hu x ⟨r, hr⟩ v).symm.trans <|
      (congrArg (ScalarFamily.oneValue x ⟨r, hr⟩ v) (hd b)).trans (map_zero _)
  have h₁ : DifferentiableOn ℝ (fun s => onProduct (fun x t => b (σ x t)) (x.val, s))
      (ordered p) :=
    (hu.contDiffOn.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      fun _ hs => ⟨x.2, hs⟩).differentiableOn (by simp)
  have := (convex_ordered p).is_const_of_fderivWithin_eq_zero h₁ h₀ s.2 t.2
  rw [onProduct_apply, onProduct_apply] at this
  exact this

variable {C : Type*} [Ring C] [Algebra ℝ C] {𝓒 : Cdga ℝ C} {f : 𝓒.Functions C^∞⟮I, N; ℝ⟯}

/-- Suppose that each element of the dg algebra `𝓒` is a function. Then the base map of a simplex of
`𝓒` is constant along the simplex. -/
theorem Kernel.CE.CochainSimplex.base_eq_of_surjective (hs : Function.Surjective f.toAlgHom)
    (a : CochainSimplex f P p) (x : P) (s t : ordered p) : a.base x s = a.base x t := by
  refine a.joint.eq_of_d_functions (fun b => ?_) x s t
  have hd : 𝓒.d (f.toAlgHom b) = 0 := by
    obtain ⟨b', hb⟩ := hs (𝓒.d (f.toAlgHom b))
    by_contra h
    exact absurd (DirectSum.degree_eq_of_mem_mem 𝓒.gr (hb ▸ f.map_mem b') (𝓒.d_mem (f.map_mem b)) h)
      (by simp)
  exact (congrArg (ScalarFamily.d P p) (a.map_functions b)).symm.trans <|
    (a.map.map_d _).symm.trans ((congrArg a.map.toAlgHom hd).trans (map_zero _))

/-- Suppose that each element of the dg algebra `𝓒` is a function. Then each simplex of `𝓒` is
constant. -/
theorem Kernel.CE.CochainSimplex.eq_constant_of_surjective (hf : f.IsConnected)
    (hs : Function.Surjective f.toAlgHom) (a : CochainSimplex f P p) (t : ordered p)
    (h : Joint I fun x (_ : ordered p) => a.base x t) : a = .constant hf h := by
  refine CochainSimplex.ext (funext fun x => funext fun s => a.base_eq_of_surjective hs x s t)
    (CdgaHom.ext fun c => ?_)
  obtain ⟨b, rfl⟩ := hs c
  refine (a.map_functions b).trans (.trans ?_ ((CochainSimplex.constant hf h).map_functions b).symm)
  refine congrArg (fun Φ => Φ.hom b) (functions_unique h _ fun b x s => ?_)
  exact (point_functions a.joint b x s).trans (congrArg b (a.base_eq_of_surjective hs x s t))

end Constant

/-! ### The constant simplices of a manifold -/

namespace SimplicialPresheaf

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (M : Type u) [TopologicalSpace M] [ChartedSpace H M]

/-- The presheaf of the smooth maps to `M`. In the paper it is denoted by `y M`. -/
def smoothMaps : TestOpenᵒᵖ ⥤ Type u where
  obj U := C^∞⟮𝓘(ℝ, Fin (unop U).dim → ℝ), (unop U).domain; I, M⟯
  map φ := ↾fun y => y.comp ⟨φ.unop.toFun, φ.unop.contMDiff⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The simplicial presheaf of the constant simplices of `M`. For each `n` its `n`-simplices over
`U` are the smooth maps from `U` to `M`, and the operators act by the identity. -/
def constantPresheaf : SimplicialPresheaf.{u} I M where
  toFunctor := smoothMaps I M ⋙ SimplicialObject.const (Type u)
  base {U} y := ⇑(show C^∞⟮𝓘(ℝ, Fin U.dim → ℝ), U.domain; I, M⟯ from y)
  contMDiff_base {U} y := (show C^∞⟮𝓘(ℝ, Fin U.dim → ℝ), U.domain; I, M⟯ from y).contMDiff
  base_map _ _ _ := rfl

/-- The `n`-simplices of `constantPresheaf I M` over `U` are the smooth maps from `U` to `M`. -/
def constantPresheafEquiv (U : TestOpen) (n : ℕ) :
    (constantPresheaf I M).Simplex U n ≃ C^∞⟮𝓘(ℝ, Fin U.dim → ℝ), U.domain; I, M⟯ := .refl _

variable {I M} in
/-- The operators act on the constant simplices by the identity. -/
theorem constantPresheafEquiv_map {U : TestOpen} {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌)
    (y : (constantPresheaf I M).Simplex U n) :
    constantPresheafEquiv I M U m (((constantPresheaf I M).toFunctor.obj (op U)).map θ.op y) =
      constantPresheafEquiv I M U n y := rfl

/-- The constant simplices of `M` as an object of `Over (smoothSimplices I M)`. The base map of the
`n`-simplex `y : U → M` is the map `(x, t) ↦ y x`. In the paper this object is denoted by
`c(y M)`. -/
def constantSimplices : Over (smoothSimplices I M) := .mk (Y := constantPresheaf I M)
  { toNatTrans :=
      { app U :=
          { app n := ↾fun y => ⟨fun x _ => constantPresheafEquiv I M (unop U) (unop n).len y x,
              .of_vertex _ _⟩ }
        naturality U V φ := SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun y =>
          Subtype.ext <| funext fun x => funext fun _ =>
            congrArg (constantPresheafEquiv I M (unop U) (unop n).len y)
              (Subtype.ext (ambient_apply φ.unop x.2).symm) }
    base_app _ := rfl }

/-- The base map of a constant simplex. -/
theorem constantSimplices_hom_app {U : TestOpen} {n : ℕ}
    (y : (constantSimplices I M).left.Simplex U n) (x : U.domain)
    (t : Kernel.ordered n) :
    (show SmoothSimplex I M U n from Hom.app (constantSimplices I M).hom y).1 x t =
      constantPresheafEquiv I M U n y x := rfl

end SimplicialPresheaf

section Inclusion

variable {F H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} {N : Type u} [TopologicalSpace N] [ChartedSpace H N]
  {C : Type u} [Ring C] [Algebra ℝ C] {𝓒 : Cdga ℝ C} {f : 𝓒.Functions C^∞⟮I, N; ℝ⟯}

/-- The constant simplex depends only on the values of the map `y`. -/
theorem Kernel.CE.CochainSimplex.constant_congr (hf : f.IsConnected) {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {P : Set X} {p : ℕ} {y z : P → N} (e : y = z)
    (hy : Joint I fun x (_ : ordered p) => y x) (hz : Joint I fun x (_ : ordered p) => z x) :
    CochainSimplex.constant hf hy = CochainSimplex.constant hf hz := by
  subst e
  rfl

/-- **The inclusion of the constant simplices** in the simplicial presheaf of a dg algebra `𝓒` over
the smooth functions, if `𝓒` is connected. It sends a smooth map `y : U → N` to the constant simplex
at `y`. -/
def Kernel.CE.CochainSimplex.constantMap (hf : f.IsConnected) :
    constantSimplices I N ⟶ CochainSimplex.over f :=
  Over.homMk
    { toNatTrans :=
        { app U :=
            { app n := ↾fun y => CochainSimplex.constantSimplex hf
                (constantPresheafEquiv I N (unop U) (unop n).len y) (unop n).len
              naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun _ => .symm <|
                CochainSimplex.pullback_constant hf _ (SSet.stdSimplex.objEquiv.symm θ.unop) }
          naturality U _ φ := SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun y =>
            .trans (CochainSimplex.constant_congr hf (funext fun x => congrArg
                (constantPresheafEquiv I N (unop U) (unop n).len y)
                  (Subtype.ext (ambient_apply φ.unop x.2).symm)) _ _)
              (CochainSimplex.change_constant hf _ φ.unop.smooth).symm }
      base_app _ := rfl } rfl

/-- The image of a smooth map `y` in the simplicial presheaf of a dg algebra is the constant simplex
at `y`. -/
theorem Kernel.CE.CochainSimplex.app_constantMap (hf : f.IsConnected) {U : TestOpen} {n : ℕ}
    (y : (constantSimplices I N).left.Simplex U n) :
    Hom.app (CochainSimplex.constantMap hf).left y =
      CochainSimplex.constantSimplex hf (constantPresheafEquiv I N U n y) n := rfl

variable [FiniteDimensional ℝ F] [IsManifold I ∞ N] [T2Space N]

/-- If each element of the dg algebra `𝓒` is a function, then each simplex of `𝓒` is the constant
simplex at exactly one smooth map. -/
theorem Kernel.CE.CochainSimplex.bijective_constantMap (hf : f.IsConnected)
    (hs : Function.Surjective f.toAlgHom) (U : TestOpen) (n : ℕ) :
    Function.Bijective fun y : (constantSimplices I N).left.Simplex U n =>
      Hom.app (CochainSimplex.constantMap hf).left y := by
  have t : ordered n := ⟨0, ProjectiveFrame.origin_mem n⟩
  refine ⟨fun y z h => ContMDiffMap.ext fun x => ?_, fun σ => ?_⟩
  · exact congrFun (congrFun (congrArg CochainSimplex.base h) x) t
  · let a : CochainSimplex f U.domain n := σ
    let v := SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0)
    let y : C^∞⟮𝓘(ℝ, Fin U.dim → ℝ), U.domain; I, N⟯ :=
      ⟨_, (a.joint.simplex (q := 0) v).contMDiff_center⟩
    exact ⟨y, (a.eq_constant_of_surjective hf hs _ (.of_vertex n y)).symm⟩

/-- **Dg algebras which consist of functions.** If each element of the connected dg algebra `𝓒` is a
function, then its simplicial presheaf is isomorphic to the simplicial presheaf of the constant
simplices. -/
def Kernel.CE.CochainSimplex.constantIso (hf : f.IsConnected)
    (hs : Function.Surjective f.toAlgHom) : constantSimplices I N ≅ CochainSimplex.over f :=
  Over.isoMk (isoOfEquiv
    (fun U n => .ofBijective _ (CochainSimplex.bijective_constantMap hf hs U n))
    (fun U _ _ θ y => (Hom.toNatTrans (CochainSimplex.constantMap hf).left |>.app
      (op U)).naturality_apply θ.op y)
    (fun h _ y => Hom.app_pull (CochainSimplex.constantMap hf).left h y)
    fun _ _ => rfl) (Over.w (CochainSimplex.constantMap hf))

theorem Kernel.CE.CochainSimplex.constantIso_hom (hf : f.IsConnected)
    (hs : Function.Surjective f.toAlgHom) :
    (CochainSimplex.constantIso hf hs).hom = CochainSimplex.constantMap hf := rfl

end Inclusion

/-! ### The zero algebroid and the tangent algebroid -/

section Algebroids

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]

/-- **The full smooth integration of the zero module.** Let `M` be a Hausdorff manifold of finite
dimension, and let the module of the `L∞`-algebroid `X` over `C^∞(M)` be zero. Then the full smooth
integration of `X` is isomorphic to the constant simplices of `M`. The inverse of the isomorphism
sends a smooth map `y : U → M` to the constant simplex at `y`. This is the formula
`Int(0_M) = c(y M)` of the paper. -/
def integrationConstantIso [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]
    (X : LInfAlgebroidCat (Cdga.ofComm ℝ C^∞⟮I, M; ℝ⟯)) [Subsingleton X.carrier] :
    integration X ≅ constantSimplices I M :=
  (CochainSimplex.constantIso (isConnected_ceFunctions X.str fun _ _ => Subsingleton.elim _ _)
    (surjective_ceFunctions X.str)).symm

/-- The inverse of `integrationConstantIso` sends a smooth map `y` to the constant simplex at
`y`. -/
theorem integrationConstantIso_inv [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]
    (X : LInfAlgebroidCat (Cdga.ofComm ℝ C^∞⟮I, M; ℝ⟯)) [Subsingleton X.carrier] :
    (integrationConstantIso X).inv = CochainSimplex.constantMap
      (isConnected_ceFunctions X.str fun _ _ => Subsingleton.elim _ _) := rfl

/-- The map from `U` to `M` which belongs to the vertex `j` of a simplex is the restriction of its
base map to the vertex `j` of the standard simplex. -/
theorem vertex_integration {X : LInfAlgebroidCat (Cdga.ofComm ℝ C^∞⟮I, M; ℝ⟯)} {U : TestOpen}
    {n : ℕ} (j : Fin (n + 1)) (σ : (integration X).left.Simplex U n) (x : U.domain) :
    (integration X).left.vertex j σ x =
      (integrationEquiv X U n σ).base x ⟨vertex j, vertex_mem_ordered j⟩ := by
  refine congrArg ((integrationEquiv X U n σ).base x) (Subtype.ext ?_)
  have h : (center : ordered 0).val = vertex 0 := funext fun i => i.elim0
  exact (congrArg (SimplexMap.map _) h).trans (SimplexMap.map_vertex _ 0)

variable (I M) in
/-- **The zero algebroid** over `C^∞(M)`: the `L∞`-algebroid of the zero module of derivations. In
the paper it is denoted by `0_M`. -/
abbrev zeroAlgebroid : LInfAlgebroidCat (Cdga.ofComm ℝ C^∞⟮I, M; ℝ⟯) :=
  .ofDerivations ⊥ fun _ hX Y _ => (Submodule.mem_bot _).mpr <|
    (congrArg (⁅·, Y⁆) ((Submodule.mem_bot _).mp hX)).trans (zero_lie Y)

variable (I M) in
/-- The morphism `0 → T M` from the zero algebroid to the tangent algebroid. It is the only
morphism, because the tangent algebroid is a terminal object. -/
abbrev zeroToTangent : zeroAlgebroid I M ⟶ tangentAlgebroid I M :=
  (zeroAlgebroid I M).toDerivations

instance : Subsingleton (zeroAlgebroid I M).carrier :=
  inferInstanceAs (Subsingleton (⊥ : Submodule C^∞⟮I, M; ℝ⟯ _))

/-- The case of the zero algebroid: `Int(0_M) = c(y M)`. -/
example [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] :
    integration (zeroAlgebroid I M) ≅ constantSimplices I M := integrationConstantIso _

/-- The zero algebroid is a geometric resolution of the zero module. -/
theorem isGeometricResolution_zeroAlgebroid : IsGeometricResolution ⊥ (zeroAlgebroid I M) :=
  isGeometricResolution_ofDerivations _ _

/-- The morphism `0 → T M` is strict. -/
theorem isStrict_zeroToTangent : LInfAlgebroidCat.IsStrict (zeroToTangent I M) :=
  LInfAlgebroidCat.isStrict_of_subsingleton _

/-- **The morphism `0 → T M` is surjective in all degrees except the homological degree `0`**, which
is the degree `-1`. In the other degrees the module of the derivations is zero. -/
theorem exists_linearPart_zeroToTangent_eq_of_ne {i : ℤ} (hi : i ≠ -1)
    {y : (tangentAlgebroid I M).carrier} (hy : y ∈ (tangentAlgebroid I M).dg.gr i) :
    ∃ x ∈ (zeroAlgebroid I M).dg.gr i, LInfHom.linearPart (zeroToTangent I M) x = y :=
  ⟨0, zero_mem _, (map_zero _).trans
    ((DGModule.mem_ofDerivations_gr.mp hy).resolve_left hi).symm⟩

/-- **The morphism `0 → T M` is surjective in the positive homological degrees.** The homological
degree `j` of the paper is the degree `-(j + 1)`. So the positive homological degrees are the
degrees `i < -1`. -/
theorem exists_linearPart_zeroToTangent_eq {i : ℤ} (hi : i < -1)
    {y : (tangentAlgebroid I M).carrier} (hy : y ∈ (tangentAlgebroid I M).dg.gr i) :
    ∃ x ∈ (zeroAlgebroid I M).dg.gr i, LInfHom.linearPart (zeroToTangent I M) x = y :=
  exists_linearPart_zeroToTangent_eq_of_ne hi.ne hy

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] {U : TestOpen} {n : ℕ}

/-- The base map of a simplex of the tangent algebroid which comes from the zero algebroid is
constant along the simplex, because the simplices of the zero algebroid are constant. -/
theorem base_app_zeroToTangent (σ : (integration (zeroAlgebroid I M)).left.Simplex U n)
    (x : U.domain) (s t : ordered n) :
    (integrationEquiv (tangentAlgebroid I M) U n
        (Hom.app (integrationMap (zeroToTangent I M)).left σ)).base x s =
      (integrationEquiv (tangentAlgebroid I M) U n
        (Hom.app (integrationMap (zeroToTangent I M)).left σ)).base x t :=
  (integrationEquiv _ U n σ).base_eq_of_surjective (surjective_ceFunctions _) x s t

/-- The vertices of a simplex of the tangent algebroid which comes from the zero algebroid are
equal. -/
theorem vertex_app_zeroToTangent (j j' : Fin (n + 1))
    (σ : (integration (zeroAlgebroid I M)).left.Simplex U n) :
    (integration (tangentAlgebroid I M)).left.vertex j
        (Hom.app (integrationMap (zeroToTangent I M)).left σ) =
      (integration (tangentAlgebroid I M)).left.vertex j'
        (Hom.app (integrationMap (zeroToTangent I M)).left σ) := by
  funext x
  rw [vertex_integration, vertex_integration]
  exact base_app_zeroToTangent σ x _ _

end Algebroids

/-! ### Lifting of edges -/

section Lifting

variable {X Y : SSet.{u}} (f : X ⟶ Y)

/-- Let `f : X ⟶ Y` be a map of simplicial sets which has the right lifting property with respect to
the inclusion of the vertex `0` in `Δ[1]`. Then each edge of `Y` which starts at the image of a
vertex `v` of `X` is the image of an edge of `X` which starts at `v`. -/
theorem exists_edge_of_hasLiftingProperty [HasLiftingProperty (Λ[1, 0] : Δ[1].Subcomplex).ι f]
    (v : X _⦋0⦌) (γ : Y _⦋1⦌) (h : Y.δ 1 γ = f.app _ v) :
    ∃ e : X _⦋1⦌, X.δ 1 e = v ∧ f.app _ e = γ := by
  have sq : CommSq (SSet.const v) (Λ[1, 0] : Δ[1].Subcomplex).ι f (SSet.yonedaEquiv.symm γ) := by
    refine ⟨SSet.horn.hom_ext _ _ fun j hj => ?_⟩
    obtain rfl : j = 1 := Fin.eq_one_of_ne_zero j hj
    have e : SSet.horn.ι 0 1 hj ≫ SSet.const v ≫ f =
        SSet.horn.ι 0 1 hj ≫ (Λ[1, 0] : Δ[1].Subcomplex).ι ≫ SSet.yonedaEquiv.symm γ := by
      rw [SSet.horn.ι_ι_assoc, SSet.const_comp, SSet.comp_const, ← h]
      exact (SSet.yonedaEquiv_symm_zero _).symm.trans (SSet.yonedaEquiv_symm_map _ γ)
    exact congrArg SSet.yonedaEquiv e
  refine ⟨SSet.yonedaEquiv sq.lift, ?_, ?_⟩
  · have e : SSet.stdSimplex.δ 1 ≫ sq.lift = SSet.const v := by
      rw [← SSet.horn.ι_ι 0 1 one_ne_zero, Category.assoc, sq.fac_left, SSet.comp_const]
    refine SSet.yonedaEquiv.symm.injective ((SSet.yonedaEquiv_symm_map _ _).trans ?_)
    rw [Equiv.symm_apply_apply, SSet.yonedaEquiv_symm_zero]
    exact e
  · exact (congrArg SSet.yonedaEquiv sq.fac_right).trans (Equiv.apply_symm_apply _ _)

end Lifting

/-! ### The edge without a lift -/

section Edge

/-- The map `Int(0) ⟶ Int(T ℝ)` of simplicial presheaves on the open subsets of the spaces `ℝ^d`
which belongs to the morphism `0 → T ℝ`. -/
abbrev integrationZeroToTangent :
    (integration (zeroAlgebroid 𝓘(ℝ, ℝ) ℝ)).left.toFunctor ⟶
      (integration (tangentAlgebroid 𝓘(ℝ, ℝ) ℝ)).left.toFunctor :=
  Hom.toNatTrans (integrationMap (zeroToTangent 𝓘(ℝ, ℝ) ℝ)).left

/-- The inclusion of the interval `[0, 1]` in `ℝ` is smooth up to the boundary. -/
theorem joint_unitPath : Joint 𝓘(ℝ, ℝ) fun (_ : point.domain) (t : ordered 1) => t.1 0 :=
  fun _ _ => ⟨univ, fun z => z.2 0, isOpen_univ, trivial,
    (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).contDiff.comp
      contDiff_snd).contMDiff).contMDiffOn, fun _ _ _ => rfl⟩

/-- **The edge `γ(t) = t`** of the full smooth integration of the tangent algebroid of `ℝ` over the
point. It is the only edge whose base map is the inclusion of the interval `[0, 1]` in `ℝ`. -/
def unitEdge : (integration (tangentAlgebroid 𝓘(ℝ, ℝ) ℝ)).left.Simplex point 1 :=
  Hom.app (integrationTangentIso 𝓘(ℝ, ℝ) ℝ).inv.left
    (⟨fun _ t => t.1 0, joint_unitPath⟩ : SmoothSimplex 𝓘(ℝ, ℝ) ℝ point 1)

/-- The base map of the edge `unitEdge` is `γ(t) = t`. -/
theorem base_unitEdge (x : point.domain) (t : ordered 1) :
    (integrationEquiv _ point 1 unitEdge).base x t = t.1 0 := by
  have h := congrArg (fun F => Hom.app F
    (⟨fun _ t => t.1 0, joint_unitPath⟩ : SmoothSimplex 𝓘(ℝ, ℝ) ℝ point 1))
    (congrArg CommaMorphism.left (integrationTangentIso 𝓘(ℝ, ℝ) ℝ).inv_hom_id)
  exact congrFun (congrFun (congrArg Subtype.val h) x) t

/-- The initial vertex of the edge `γ(t) = t` is the point `0`, and its final vertex is the point
`1`. -/
theorem vertex_unitEdge (j : Fin 2) (x : point.domain) :
    (integration (tangentAlgebroid 𝓘(ℝ, ℝ) ℝ)).left.vertex j unitEdge x = (j : ℕ) := by
  rw [vertex_integration, base_unitEdge]
  fin_cases j <;> simp [Kernel.Bar.vertex]

/-- The vertex `0` of the full smooth integration of the zero algebroid of `ℝ` over the point. -/
def zeroVertex : (integration (zeroAlgebroid 𝓘(ℝ, ℝ) ℝ)).left.Simplex point 0 :=
  CochainSimplex.constantSimplex (isConnected_ceFunctions _ (isConnective_ofDerivations _ _))
    (.const 0) 0

/-- The point of `ℝ` which belongs to the vertex `zeroVertex` is `0`. -/
theorem base_zeroVertex (x : point.domain) :
    (integration (zeroAlgebroid 𝓘(ℝ, ℝ) ℝ)).left.base zeroVertex x = 0 := rfl

/-- **The edge `γ` starts at the image of the vertex `0`.** The initial vertex of an edge is its
face with the number `1`. -/
theorem face_unitEdge :
    ((integration (tangentAlgebroid 𝓘(ℝ, ℝ) ℝ)).left.toFunctor.obj (op point)).δ 1 unitEdge =
      Hom.app (integrationMap (zeroToTangent 𝓘(ℝ, ℝ) ℝ)).left zeroVertex := by
  refine (bijective_integration_tangentAlgebroid point 0).injective
    (Subtype.ext (funext fun x => funext fun t => ?_))
  refine (base_unitEdge x _).trans ?_
  have h : t.val = Bar.vertex 0 := funext fun i => i.elim0
  refine (congrFun ((congrArg (SimplexMap.map _) h).trans (SimplexMap.map_vertex _ 0)) 0).trans ?_
  exact ite_eq_right (show ¬(0 : Fin 2) < 0 from lt_irrefl 0)

/-- **The edge `γ` is not the image of an edge of the zero algebroid**, because its two vertices are
different. -/
theorem app_ne_unitEdge (e : (integration (zeroAlgebroid 𝓘(ℝ, ℝ) ℝ)).left.Simplex point 1) :
    Hom.app (integrationMap (zeroToTangent 𝓘(ℝ, ℝ) ℝ)).left e ≠ unitEdge := by
  intro he
  have h := congrFun (vertex_app_zeroToTangent 0 1 e) origin
  rw [he, vertex_unitEdge, vertex_unitEdge] at h
  norm_num at h

/-- **The failure of path lifting over the point.** Let `j : Int(T ℝ)(pt) ⟶ Z` be a map of
simplicial sets which is injective on the vertices. Then the composition of
`Int(0)(pt) ⟶ Int(T ℝ)(pt)` with `j` does not have the right lifting property with respect to the
inclusion of the vertex `0` in `Δ[1]`. The image of the edge `γ(t) = t` in `Z` still has two
different vertices. But the two vertices of the image of an edge of `Int(0)` are equal. -/
theorem not_hasLiftingProperty_zeroToTangent_comp {Z : SSet.{0}}
    (j : (integration (tangentAlgebroid 𝓘(ℝ, ℝ) ℝ)).left.toFunctor.obj (op point) ⟶ Z)
    (hj : Function.Injective (j.app (op ⦋0⦌))) :
    ¬ HasLiftingProperty (Λ[1, 0] : (Δ[1] : SSet.{0}).Subcomplex).ι
      (integrationZeroToTangent.app (op point) ≫ j) := by
  intro h
  obtain ⟨e, -, he⟩ := exists_edge_of_hasLiftingProperty
    (integrationZeroToTangent.app (op point) ≫ j) zeroVertex (j.app (op ⦋1⦌) unitEdge)
    ((j.naturality_apply (SimplexCategory.δ 1).op unitEdge).symm.trans
      (congrArg (j.app (op ⦋0⦌)) face_unitEdge))
  have hv (k : Fin 2) : (integration (tangentAlgebroid 𝓘(ℝ, ℝ) ℝ)).left.vertex k
      (Hom.app (integrationMap (zeroToTangent 𝓘(ℝ, ℝ) ℝ)).left e) =
        (integration (tangentAlgebroid 𝓘(ℝ, ℝ) ℝ)).left.vertex k unitEdge := by
    refine congrArg (integration (tangentAlgebroid 𝓘(ℝ, ℝ) ℝ)).left.base (hj ?_)
    refine (j.naturality_apply (SimplexCategory.const ⦋0⦌ ⦋1⦌ k).op _).trans (.trans ?_
      (j.naturality_apply (SimplexCategory.const ⦋0⦌ ⦋1⦌ k).op _).symm)
    exact congrArg (Z.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ k).op) he
  have h₀₁ := congrFun ((hv 0).symm.trans ((vertex_app_zeroToTangent 0 1 e).trans (hv 1))) origin
  rw [vertex_unitEdge, vertex_unitEdge] at h₀₁
  norm_num at h₀₁

/-- **The failure of path lifting.** The map `Int(0)(pt) → Int(T ℝ)(pt)` of simplicial sets does not
have the right lifting property with respect to the inclusion of the vertex `0` in `Δ[1]`, which is
the horn `Λ[1, 0]`. This is a statement about full smooth integration. For its compositions with
maps which are injective on the vertices see `not_hasLiftingProperty_zeroToTangent_comp`. -/
theorem not_hasLiftingProperty_zeroToTangent :
    ¬ HasLiftingProperty (Λ[1, 0] : Δ[1].Subcomplex).ι
      ((Hom.toNatTrans (integrationMap (zeroToTangent 𝓘(ℝ, ℝ) ℝ)).left).app (op point)) := by
  have h := not_hasLiftingProperty_zeroToTangent_comp (𝟙 _) fun _ _ h => h
  rwa [Category.comp_id] at h

open HomotopicalAlgebra SSet.modelCategoryQuillen in
/-- The map `Int(0)(pt) → Int(T ℝ)(pt)` is not a Kan fibration. -/
theorem not_fibration_zeroToTangent :
    ¬ Fibration
      ((Hom.toNatTrans (integrationMap (zeroToTangent 𝓘(ℝ, ℝ) ℝ)).left).app (op point)) := by
  intro h
  exact not_hasLiftingProperty_zeroToTangent inferInstance

open HomotopicalAlgebra SSet.modelCategoryQuillen in
/-- **Full smooth integration does not preserve the fibrations of the connective convention.** There
is a strict morphism `F : X ⟶ Y` between geometric resolutions over `C^∞(ℝ)` which is surjective in
the positive homological degrees, which are the degrees `i < -1`, such that the map
`Int(X)(pt) → Int(Y)(pt)` is not a Kan fibration. This is the first part of the proof of Proposition
4.6 of the paper. The proposition itself is a statement about the composition of full smooth
integration with the internal Kan replacement, see
`exists_isConnectiveFibration_not_isLocalFibration` in `GlobalResolutions.IntegrationFibrations`. -/
theorem exists_strict_not_fibration :
    ∃ (X Y : LInfAlgebroidCat (Cdga.ofComm ℝ C^∞⟮𝓘(ℝ, ℝ), ℝ; ℝ⟯)) (F : X ⟶ Y),
      IsGeometricResolution ⊥ X ∧ IsGeometricResolution ⊤ Y ∧ LInfAlgebroidCat.IsStrict F ∧
        (∀ i < -1, ∀ y ∈ Y.dg.gr i, ∃ x ∈ X.dg.gr i, LInfHom.linearPart F x = y) ∧
          ¬ Fibration ((Hom.toNatTrans (integrationMap F).left).app (op point)) :=
  ⟨_, _, zeroToTangent 𝓘(ℝ, ℝ) ℝ, isGeometricResolution_zeroAlgebroid,
    isGeometricResolution_tangentAlgebroid, isStrict_zeroToTangent,
    fun _ hi _ hy => exists_linearPart_zeroToTangent_eq hi hy, not_fibration_zeroToTangent⟩

end Edge

end GlobalResolutions
