module

public import GlobalResolutions.FiberComplex
public import GlobalResolutions.SmoothBundleMaps
public import GlobalResolutions.TestOpen

/-!
# Smooth simplicial sets from simplicial presheaves

The test category has the open subsets `U` of the spaces `ℝ^d` as objects and the smooth maps
between them as morphisms. Let `S` be a presheaf of simplicial sets on it, together with a map from
the presheaf of vertices to the presheaf of smooth maps to `M`. So each vertex over `U` gives a
smooth map from `U` to `M`, naturally in `U`. The gluing condition is not used, so `S` can be a
simplicial sheaf over `M`. An example is the simplicial sheaf of full smooth integration, see
`Kernel.CE.FieldSimplex.simplicialPresheaf`; its vertices are the smooth maps to `M`. The test
category is the site of Section 4.2 of the paper, without its topology.

The simplices over the point, which is the open subset `ℝ^0` of itself, form a simplicial set with a
map from its vertices to `M`. A simplex `σ` over `U` has a value `t^* σ` at each `t ∈ U`, which is a
simplex over the point. With the maps `t ↦ t^* σ` as smooth families one obtains a smooth simplicial
set.

A cochain on `S` with values in the linear maps from `V` to `W`, in the sense of sheaves, assigns to
each `n`-simplex `σ` over `U` a smooth map of vector bundles over `U`, from the pull-back of `V`
along the last vertex `U → M` of `σ` to the pull-back of `W` along the first vertex. It has to be
natural in `U`. Such a cochain is determined by its values on the simplices over the point, and
these values form a smooth cochain on the smooth simplicial set. We show that this gives a bijection
between the cochains in the sense of sheaves and the smooth cochains. A morphism of simplicial
presheaves gives a morphism of the smooth simplicial sets, and a homotopy relative to the constant
simplices gives a pointed homotopy. So Theorem 8.3 holds for morphisms of simplicial presheaves and
the representations up to homotopy of their smooth simplicial sets.

## Main definitions

* `Kernel.Bar.TestOpen.pointAt`: the elements of `U` as morphisms from the point to `U`.
* `SimplicialPresheaf`: presheaves of simplicial sets over `M`.
* `SimplicialPresheaf.toSmoothSimplicialSet`, `SimplicialPresheaf.toSmooth`: the smooth simplicial
  set of a simplicial presheaf, on objects and as a functor.
* `SimplicialPresheaf.Family`, `SimplicialPresheaf.Family.IsSmooth`,
  `SimplicialPresheaf.Family.IsNatural`: families of linear maps on the simplices, and the two
  conditions on cochains.
* `SimplicialPresheaf.cochains`: cochains in the sense of sheaves.
* `SimplicialPresheaf.cochainEquiv`: the correspondence with the smooth cochains.
* `SimplicialPresheaf.RelativeHomotopy`: homotopies relative to the constant simplices.
* `SimplicialPresheaf.HasManifoldVertices`: the condition that the vertices are the smooth maps to
  `M`.

## Main results

* `SimplicialPresheaf.Family.isSmooth_iff_contMDiff`: the smoothness condition in terms of the
  smooth vector bundles of linear maps.
* `SimplicialPresheaf.isQuasiEquivalence_pullback`: Theorem 8.3 for the representations of the
  smooth simplicial sets of simplicial presheaves.
* `SimplicialPresheaf.isQuasiEquivalence_pullback_restrict`,
  `SimplicialPresheaf.isQuasiEquivalence_pullback_regular`: the theorem for full subcategories and
  for the regular representations, if the vertices are the smooth maps to `M`.
-/

@[expose] public section

open Bundle CategoryTheory Opposite
open scoped ContDiff Manifold Simplicial

noncomputable section

namespace GlobalResolutions

open Raw (OpenChart)
open Kernel.Bar (TestOpen SmoothParameter)

universe u v

namespace Kernel.Bar.TestOpen

variable {U V X : TestOpen}

/-- An open subset of `ℝ^d`, considered as the domain of a chart. -/
abbrev toChart (U : TestOpen) : OpenChart := ⟨U.dim, U.domain, U.isOpen⟩

/-- The domain of a chart, considered as an object of the category of open subsets of the spaces
`ℝ^d`. -/
abbrev ofChart (U : OpenChart) : TestOpen := ⟨U.dim, U.domain, U.isOpen⟩

/-- An open subset of `ℝ^d` is a manifold. -/
instance (U : TestOpen) : ChartedSpace (Fin U.dim → ℝ) U.domain :=
  inferInstanceAs (ChartedSpace (Fin U.dim → ℝ) U.toChart.opens)

/-- The morphisms of the category of open subsets of the spaces `ℝ^d` are smooth maps between
manifolds. -/
theorem Hom.contMDiff (φ : U ⟶ V) :
    ContMDiff 𝓘(ℝ, Fin U.dim → ℝ) 𝓘(ℝ, Fin V.dim → ℝ) ∞ φ.toFun := by
  refine (ContMDiff.subtypeVal_comp_iff V.toChart.opens φ.toFun).mp fun t => ?_
  have h : ContMDiffAt 𝓘(ℝ, Fin U.dim → ℝ) 𝓘(ℝ, Fin V.dim → ℝ) ∞ φ.ambient t.1 :=
    contMDiffAt_iff_contDiffAt.mpr (φ.smooth.contDiffOn.contDiffAt (U.isOpen.mem_nhds t.2))
  refine (contMDiffAt_subtype_iff (U := U.toChart.opens) (x := t) |>.mpr h).congr_of_eventuallyEq
    (.of_forall fun s => ?_)
  exact (ambient_apply φ s.2).symm

/-- A smooth map between open subsets of the spaces `ℝ^d`, considered as a morphism. -/
def ofContMDiff (φ : U.domain → V.domain)
    (hφ : ContMDiff 𝓘(ℝ, Fin U.dim → ℝ) 𝓘(ℝ, Fin V.dim → ℝ) ∞ φ) : U ⟶ V where
  toFun := φ
  smooth' := by
    refine SmoothParameter.of_contDiffOn (fun t ht => ?_) U.isOpen fun t ht => ?_
    · rw [extend_apply φ ht]
      exact (φ ⟨t, ht⟩).2
    · refine ContDiffAt.contDiffWithinAt (contMDiffAt_iff_contDiffAt.mp
        (contMDiffAt_subtype_iff (U := U.toChart.opens) (x := ⟨t, ht⟩) |>.mp ?_))
      refine ((ContMDiff.subtypeVal_comp_iff V.toChart.opens φ).mpr hφ
        ⟨t, ht⟩).congr_of_eventuallyEq (.of_forall fun s => ?_)
      exact extend_apply φ s.2

/-- The point, as the open subset `ℝ^0` of itself. -/
def point : TestOpen := ⟨0, Set.univ, isOpen_univ⟩

/-- The only element of the point. -/
def origin : point.domain := ⟨0, trivial⟩

instance : Subsingleton point.domain :=
  ⟨fun _ _ => Subtype.ext (funext fun i : Fin 0 => i.elim0)⟩

/-- The element `t` of `U` as a morphism from the point to `U`. -/
def pointAt (t : U.domain) : point ⟶ U := ofContMDiff (fun _ => t) contMDiff_const

theorem pointAt_comp (t : U.domain) (φ : U ⟶ V) : pointAt t ≫ φ = pointAt (φ.toFun t) := rfl

theorem pointAt_point (t : point.domain) : pointAt t = 𝟙 point :=
  hom_ext fun s hs => (ambient_apply _ hs).trans <|
    (congrArg Subtype.val (Subsingleton.elim t ⟨s, hs⟩)).trans (ambient_apply (𝟙 point) hs).symm

end Kernel.Bar.TestOpen

open Kernel.Bar.TestOpen

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A presheaf of simplicial sets over the manifold `M`, on the category of the open subsets `U` of
the spaces `ℝ^d` and of the smooth maps between them. -/
structure SimplicialPresheaf (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] where
  /-- The presheaf of simplicial sets. Its simplices over `U` are considered as smooth families of
  simplices with parameters in `U`. -/
  toFunctor : TestOpenᵒᵖ ⥤ SSet.{u}
  /-- The map from the vertices to `M`. A vertex over `U` gives a map from `U` to `M`. -/
  base : ∀ {U : TestOpen}, (toFunctor.obj (op U)) _⦋0⦌ → U.domain → M
  /-- The maps from `U` to `M` which belong to vertices over `U` are smooth. -/
  contMDiff_base : ∀ {U : TestOpen} (x : (toFunctor.obj (op U)) _⦋0⦌),
    ContMDiff 𝓘(ℝ, Fin U.dim → ℝ) I ∞ (base x)
  /-- The map from the vertices to the presheaf of the smooth maps to `M` is natural in `U`. -/
  base_map : ∀ {U U' : TestOpen} (φ : U' ⟶ U) (x : (toFunctor.obj (op U)) _⦋0⦌) (t : U'.domain),
    base ((toFunctor.map φ.op).app _ x) t = base x (φ.toFun t)

namespace SimplicialPresheaf

variable (S : SimplicialPresheaf.{u} I M) {U U' : TestOpen} {n : ℕ}

/-- The `n`-simplices over `U`. -/
abbrev Simplex (U : TestOpen) (n : ℕ) : Type u := (S.toFunctor.obj (op U)) _⦋n⦌

variable {S}

/-- The pull-back `φ^* σ` of a simplex `σ` over `U` along a smooth map `φ : U' → U`. -/
def pull (φ : U' ⟶ U) (σ : S.Simplex U n) : S.Simplex U' n := (S.toFunctor.map φ.op).app _ σ

theorem pull_id (σ : S.Simplex U n) : pull (𝟙 U) σ = σ := by
  rw [pull, op_id, CategoryTheory.Functor.map_id]
  rfl

theorem pull_comp {U'' : TestOpen} (ψ : U'' ⟶ U') (φ : U' ⟶ U) (σ : S.Simplex U n) :
    pull (ψ ≫ φ) σ = pull ψ (pull φ σ) := by
  rw [pull, op_comp, CategoryTheory.Functor.map_comp]
  rfl

/-- The pull-back commutes with the simplicial operators. -/
theorem pull_map (φ : U' ⟶ U) {m : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (σ : S.Simplex U n) :
    pull φ ((S.toFunctor.obj (op U)).map θ.op σ) =
      (S.toFunctor.obj (op U')).map θ.op (pull φ σ) :=
  (S.toFunctor.map φ.op).naturality_apply θ.op σ

/-- The map `v_j σ : U → M` which belongs to the vertex `j` of a simplex `σ` over `U`. -/
def vertex (j : Fin (n + 1)) (σ : S.Simplex U n) : U.domain → M :=
  S.base ((S.toFunctor.obj (op U)).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ j).op σ)

/-- The vertex `j` of a simplex over `U`, as a smooth map from `U` to `M`. -/
def vertexMap (j : Fin (n + 1)) (σ : S.Simplex U n) : C^∞⟮𝓘(ℝ, Fin U.dim → ℝ), U.domain; I, M⟯ :=
  ⟨vertex j σ, S.contMDiff_base _⟩

theorem vertex_pull (φ : U' ⟶ U) (j : Fin (n + 1)) (σ : S.Simplex U n) (t : U'.domain) :
    vertex j (pull φ σ) t = vertex j σ (φ.toFun t) := by
  unfold vertex
  rw [← pull_map]
  exact S.base_map φ _ t

/-- The value `t^* σ` of a simplex `σ` over `U` at a parameter `t`. This is a simplex over the
point. -/
def eval (t : U.domain) (σ : S.Simplex U n) : S.Simplex point n := pull (pointAt t) σ

theorem eval_pull (φ : U' ⟶ U) (t : U'.domain) (σ : S.Simplex U n) :
    eval t (pull φ σ) = eval (φ.toFun t) σ :=
  (pull_comp (pointAt t) φ σ).symm

theorem eval_point (t : point.domain) (σ : S.Simplex point n) : eval t σ = σ := by
  rw [eval, pointAt_point, pull_id]

variable (S) in
/-- The smooth simplicial set of a simplicial presheaf over `M`. Its simplices are the simplices
over the point. A family of simplices with parameters in `U` is smooth if it consists of the values
of a simplex over `U`. -/
def toSmoothSimplicialSet : SmoothSimplicialSet.{u} I M where
  space := S.toFunctor.obj (op point)
  base x := S.base x origin
  IsSmooth {U n} x := ∃ σ : S.Simplex (ofChart U) n, ∀ t, x t = eval t σ
  smooth_map := by
    rintro U n x ⟨σ, hσ⟩ m θ
    exact ⟨(S.toFunctor.obj (op (ofChart U))).map θ.op σ, fun t =>
      (congrArg _ (hσ t)).trans (pull_map (pointAt (U := ofChart U) t) θ σ).symm⟩
  smooth_comp := by
    rintro U n x ⟨σ, hσ⟩ U' φ hφ
    exact ⟨pull (ofContMDiff (U := ofChart U') (V := ofChart U) φ hφ) σ, fun t =>
      (hσ _).trans (eval_pull (ofContMDiff (U := ofChart U') (V := ofChart U) φ hφ) t σ).symm⟩
  smooth_base := by
    rintro U x ⟨σ, hσ⟩
    refine (S.contMDiff_base σ).congr fun t => ?_
    rw [hσ]
    exact S.base_map (pointAt (U := ofChart U) t) σ origin

/-- The vertices of the value of a simplex `σ` over `U` at `t` are the values at `t` of the vertices
of `σ`. -/
theorem vertex_eval (j : Fin (n + 1)) (σ : S.Simplex U n) (t : U.domain) :
    S.toSmoothSimplicialSet.vertex j (eval t σ) = vertex j σ t :=
  vertex_pull (pointAt t) j σ origin

open GradedBundle

section Cochains

variable (S) (V W : GradedBundle.{v} I M)

/-- The families of linear maps on the simplices of `S`. Such a family `α` assigns to each simplex
`σ` over an open subset `U` of some `ℝ^d`, and to each parameter `t ∈ U`, a linear map `α(σ)_t` from
the fibre of `V` at the last vertex of `σ` to the fibre of `W` at the first vertex of `σ`, at the
parameter `t`. -/
abbrev Family : Type (max u v) := ∀ (U : TestOpen) (n : ℕ) (σ : S.Simplex U n) (t : U.domain),
  V.Hom W (vertex (Fin.last n) σ t) (vertex 0 σ t)

variable {S V W}

/-- The linear maps `α(σ)_t` form a smooth map of vector bundles over `U`, for each simplex `σ` over
`U`. -/
def Family.IsSmooth (α : Family S V W) : Prop :=
  ∀ (U : TestOpen) (n : ℕ) (σ : S.Simplex U n), IsSmoothFamily (U := U.toChart) (α U n σ)

/-- A family is smooth if and only if for each simplex `σ` over `U` the components of `α(σ)` are
smooth sections of the vector bundles over `U` whose fibre at `t` consists of the linear maps from
the fibre at `t` of the pull-back of `V_i` along the last vertex to that of the pull-back of `W_j`
along the first vertex. -/
theorem Family.isSmooth_iff_contMDiff {α : Family S V W} : α.IsSmooth ↔
    ∀ (U : TestOpen) (n : ℕ) (σ : S.Simplex U n) (j : W.Index) (i : V.Index),
      ContMDiff 𝓘(ℝ, Fin U.dim → ℝ)
        (𝓘(ℝ, Fin U.dim → ℝ).prod 𝓘(ℝ, V.Model i →L[ℝ] W.Model j)) ∞
        fun t => TotalSpace.mk' (V.Model i →L[ℝ] W.Model j)
          (E := fun t => (vertexMap (Fin.last n) σ *ᵖ (V.Fiber i)) t →L[ℝ]
            (vertexMap 0 σ *ᵖ (W.Fiber j)) t) t (α U n σ t j i) :=
  forall_congr' fun U => forall_congr' fun _ => forall_congr' fun σ =>
    isSmoothFamily_iff_contMDiff (U := U.toChart) (vertexMap _ σ) (vertexMap _ σ) _

/-- The family is natural in `U`: for a smooth map `φ : U' → U` the map of vector bundles `α(φ^* σ)`
is the pull-back of `α(σ)`, that is `α(φ^* σ)_t = α(σ)_{φ(t)}`. -/
def Family.IsNatural (α : Family S V W) : Prop :=
  ∀ ⦃U U' : TestOpen⦄ (φ : U' ⟶ U) ⦃n : ℕ⦄ (σ : S.Simplex U n) (t : U'.domain),
    α U' n (pull φ σ) t =
      (α U n σ (φ.toFun t)).read (vertex_pull φ _ σ t).symm (vertex_pull φ _ σ t).symm

variable (S V W) in
/-- The cochains on `S` with values in the linear maps from `V` to `W`, in the sense of sheaves.
They assign to each simplex `σ` over `U` a smooth map of vector bundles over `U`, from the pull-back
of `V` along the last vertex `U → M` of `σ` to the pull-back of `W` along the first vertex,
naturally in `U`. -/
def cochains : Submodule ℝ (Family S V W) where
  carrier := {α | α.IsSmooth ∧ α.IsNatural}
  zero_mem' := ⟨fun _ _ _ => isSmoothFamily_zero, fun _ _ _ _ _ _ => (Hom.read_zero _ _).symm⟩
  add_mem' ha hb := ⟨fun U n σ => (ha.1 U n σ).add (hb.1 U n σ), fun _ _ φ _ σ t =>
    (congrArg₂ (· + ·) (ha.2 φ σ t) (hb.2 φ σ t)).trans (Hom.read_add _ _ _ _).symm⟩
  smul_mem' c _ ha := ⟨fun U n σ => (ha.1 U n σ).smul c, fun _ _ φ _ σ t =>
    (congrArg (c • ·) (ha.2 φ σ t)).trans (Hom.read_smul _ _ _ c).symm⟩

/-- The values of a family on the simplices over the point. -/
def Family.pointValues (α : Family S V W) : BundleCochain S.toSmoothSimplicialSet V W :=
  ⟨fun n σ => α point n σ origin⟩

/-- The family `α(σ)_t = β(t^* σ)` which belongs to a cochain `β` on the smooth simplicial set of
`S`. -/
def Family.ofValues (β : BundleCochain S.toSmoothSimplicialSet V W) : Family S V W :=
  fun _ n σ t => (β.val n (eval t σ)).read (vertex_eval _ σ t) (vertex_eval _ σ t)

/-- The value of a natural family at the parameter `t` is the value on the simplex `t^* σ` over the
point. -/
theorem Family.IsNatural.pointValues_eval {α : Family S V W} (h : α.IsNatural)
    (σ : S.Simplex U n) (t : U.domain) : α.pointValues.val n (eval t σ) =
      (α U n σ t).read (vertex_eval _ σ t).symm (vertex_eval _ σ t).symm :=
  h (pointAt t) σ origin

theorem Family.IsSmooth.pointValues {α : Family S V W} (h : α.IsSmooth) (h' : α.IsNatural) :
    α.pointValues.IsSmooth := by
  rintro U n x ⟨σ, hσ⟩
  obtain rfl : x = fun t => eval (U := ofChart U) t σ := funext hσ
  have h := (h (ofChart U) n σ).read (fun t => (vertex_eval _ σ t).symm)
    fun t => (vertex_eval _ σ t).symm
  simp only [← h'.pointValues_eval] at h
  exact h

theorem _root_.GlobalResolutions.BundleCochain.IsSmooth.ofValues
    {β : BundleCochain S.toSmoothSimplicialSet V W} (h : β.IsSmooth) :
    (Family.ofValues β).IsSmooth := fun U _ σ =>
  (BundleCochain.isSmooth_iff_isSmoothFamily.mp h
    (U := U.toChart) (x := fun t => eval t σ) ⟨σ, fun _ => rfl⟩).read _ _

theorem Family.isNatural_ofValues (β : BundleCochain S.toSmoothSimplicialSet V W) :
    (Family.ofValues β).IsNatural := fun _ _ φ _ σ t =>
  (β.app_congr (eval_pull φ t σ) _ _).trans (Hom.read_read _ _ _ _ _).symm

theorem Family.pointValues_ofValues (β : BundleCochain S.toSmoothSimplicialSet V W) :
    (Family.ofValues β).pointValues = β :=
  BundleCochain.ext (funext fun _ => funext fun σ => β.app_congr (eval_point origin σ) _ _)

theorem Family.IsNatural.ofValues_pointValues {α : Family S V W} (h : α.IsNatural) :
    Family.ofValues α.pointValues = α := by
  funext U n σ t
  exact (congrArg (fun a => Hom.read _ _ a) (h.pointValues_eval σ t)).trans
    (Hom.read_read _ _ _ _ _)

variable (S V W) in
/-- The comparison with sheaves. The cochains on `S` in the sense of sheaves correspond to the
smooth cochains on the smooth simplicial set of `S`. The correspondence assigns to a cochain in the
sense of sheaves its values on the simplices over the point. The inverse assigns to `β` the cochain
`σ ↦ (t ↦ β(t^* σ))`. -/
def cochainEquiv :
    cochains S V W ≃ₗ[ℝ] BundleCochain.smooth S.toSmoothSimplicialSet V W where
  toFun α := ⟨α.1.pointValues, α.2.1.pointValues α.2.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun β := ⟨Family.ofValues β.1, β.2.ofValues, Family.isNatural_ofValues β.1⟩
  left_inv α := Subtype.ext α.2.2.ofValues_pointValues
  right_inv β := Subtype.ext (Family.pointValues_ofValues β.1)

end Cochains

section Morphisms

/-- A morphism of simplicial presheaves over `M`: a map of simplicial sets for each `U`, which is
natural in `U` and which does not change the maps `U → M` of the vertices. -/
@[ext] structure Hom (S T : SimplicialPresheaf.{u} I M) where
  /-- The natural transformation of presheaves of simplicial sets. -/
  toNatTrans : S.toFunctor ⟶ T.toFunctor
  /-- The maps to `M` are not changed. -/
  base_app : ∀ {U : TestOpen} (x : S.Simplex U 0),
    T.base ((toNatTrans.app (op U)).app _ x) = S.base x

instance : Category (SimplicialPresheaf.{u} I M) where
  Hom := Hom
  id S := ⟨𝟙 S.toFunctor, fun _ => rfl⟩
  comp f g := ⟨f.toNatTrans ≫ g.toNatTrans, fun x => (g.base_app _).trans (f.base_app x)⟩

variable {T : SimplicialPresheaf.{u} I M}

/-- The image of a simplex over `U` under a morphism. -/
def Hom.app (f : S ⟶ T) (σ : S.Simplex U n) : T.Simplex U n :=
  (Hom.toNatTrans f |>.app (op U)).app _ σ

theorem Hom.app_pull (f : S ⟶ T) (φ : U' ⟶ U) (σ : S.Simplex U n) :
    Hom.app f (pull φ σ) = pull φ (Hom.app f σ) :=
  congrArg (fun a => a.app (op ⦋n⦌) σ) ((Hom.toNatTrans f).naturality φ.op)

/-- The passage from simplicial presheaves over `M` to smooth simplicial sets over `M`, as a
functor. -/
def toSmooth : SimplicialPresheaf.{u} I M ⥤ SmoothSimplicialSet.{u} I M where
  obj S := S.toSmoothSimplicialSet
  map f :=
    { map := (Hom.toNatTrans f).app (op point)
      base_map := fun x => congrFun (Hom.base_app f x) origin
      smooth := by
        rintro U n x ⟨σ, hσ⟩
        exact ⟨Hom.app f σ, fun t =>
          (congrArg (Hom.app f) (hσ t)).trans (Hom.app_pull f (pointAt (U := ofChart U) t) σ)⟩ }

/-- A homotopy from `f` to `g`, for two morphisms `f`, `g : S → T` of simplicial presheaves over
`M`, relative to the constant simplices on the vertices. It is a map `S × Δ[1] → T` of presheaves of
simplicial sets, so the simplices of `Δ[1]` do not depend on the parameters in `U`. In the paper the
product is taken in simplicial sheaves. There an `n`-simplex of the product over `U` is a pair of an
`n`-simplex of `S` over `U` and a locally constant map from `U` to the `n`-simplices of `Δ[1]`. If
`T` is a sheaf, this gives the same homotopies, because a map to a sheaf extends uniquely to the
sheafification. If the vertices of `S` are the smooth maps to `M`, then the condition `relative`
says that the homotopy is constant in the direction of `Δ[1]` on the subsheaf of the constant
simplices of Section 8. -/
structure RelativeHomotopy (f g : S ⟶ T) where
  /-- The homotopy `H : S(U) × Δ[1] → T(U)` with `H(-, 0) = f` and `H(-, 1) = g`, for each `U`. -/
  homotopy : ∀ U : TestOpen,
    SSet.Homotopy ((Hom.toNatTrans f).app (op U)) ((Hom.toNatTrans g).app (op U))
  /-- The homotopies are natural in `U`. -/
  natural : ∀ {U U' : TestOpen} (φ : U' ⟶ U) {n : ℕ} (σ : S.Simplex U n) (τ : Δ[1] _⦋n⦌),
    (homotopy U').h.app _ (pull φ σ, τ) = pull φ ((homotopy U).h.app _ (σ, τ))
  /-- The homotopy is constant on the constant simplices: `H(θ^* x, τ) = θ^* f(x)` for each vertex
  `x` over `U`, the operator `θ` from the vertices to the `n`-simplices, and each `n`-simplex `τ` of
  `Δ[1]`. -/
  relative : ∀ {U : TestOpen} {n : ℕ} (x : S.Simplex U 0) (τ : Δ[1] _⦋n⦌) (θ : ⦋n⦌ ⟶ ⦋0⦌),
    (homotopy U).h.app _ ((S.toFunctor.obj (op U)).map θ.op x, τ) =
      (T.toFunctor.obj (op U)).map θ.op (Hom.app f x)

/-- If there is a relative homotopy from `f` to `g`, then `f` and `g` agree on the vertices. -/
theorem RelativeHomotopy.app_vertex {f g : S ⟶ T} (h : RelativeHomotopy f g) (x : S.Simplex U 0) :
    Hom.app f x = Hom.app g x := by
  have h₁ := congrArg (fun φ : S.toFunctor.obj (op U) ⟶ T.toFunctor.obj (op U) => φ.app _ x)
    (h.homotopy U).h₁
  have h₂ := h.relative x (SSet.stdSimplex.obj₀Equiv.symm 1) (𝟙 ⦋0⦌)
  rw [op_id, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id] at h₂
  exact h₂.symm.trans h₁

/-- A relative homotopy between morphisms of simplicial presheaves gives a smooth homotopy relative
to the vertices between the morphisms of smooth simplicial sets. -/
def RelativeHomotopy.toPointedHomotopy {f g : S ⟶ T} (h : RelativeHomotopy f g) :
    SmoothSimplicialSet.PointedHomotopy (toSmooth.map f) (toSmooth.map g) where
  toHomotopy := h.homotopy point
  smooth := by
    rintro U n x ⟨σ, hσ⟩ τ
    refine ⟨(h.homotopy (ofChart U)).h.app _ (σ, τ), fun t => ?_⟩
    exact (congrArg (fun y => (h.homotopy point).h.app _ (y, τ)) (hσ t)).trans
      (h.natural (pointAt (U := ofChart U) t) σ τ)
  pointed := (Raw.pointed_iff_constant _).mpr fun _ x τ θ => h.relative x τ θ

end Morphisms

section Invariance

variable {X Y : SimplicialPresheaf.{u} I M} {f : X ⟶ Y} {g : Y ⟶ X}

/-- Theorem 8.3 for the smooth simplicial sets of simplicial presheaves. Let `f : X → Y` and
`g : Y → X` be morphisms of simplicial presheaves over `M`, with homotopies from `g ≫ f` and from
`f ≫ g` to the identities, relative to the constant simplices on the vertices. Then the pull-back
along `f` is a quasi-equivalence from the dg category of representations up to homotopy of the
smooth simplicial set of `Y` to that of `X`. For the representations in the sense of sheaves see
`SheafRep.isQuasiEquivalence_pullback`. -/
theorem isQuasiEquivalence_pullback (h : RelativeHomotopy (g ≫ f) (𝟙 Y))
    (h' : RelativeHomotopy (f ≫ g) (𝟙 X)) :
    (Rep.pullbackFunctor (toSmooth.map f) : DGFunctor ℝ (Rep.{u, v} Y.toSmoothSimplicialSet)
      (Rep.{u, v} X.toSmoothSimplicialSet)).IsQuasiEquivalence :=
  Rep.isQuasiEquivalence_pullback (g := toSmooth.map g) h.toPointedHomotopy h'.toPointedHomotopy

variable (S) in
/-- The vertices of `S` are the points of `M`: each smooth map from `U` to `M` belongs to exactly
one vertex over `U`. So the presheaf of vertices is the sheaf of the smooth maps to `M`. In Sections
7 and 8 of the paper this is assumed for all simplicial sheaves. Here it is a hypothesis only in the
theorems on full subcategories, where the internal differential has to be a family over `M`. -/
def HasManifoldVertices : Prop :=
  ∀ (U : TestOpen) (y : C^∞⟮𝓘(ℝ, Fin U.dim → ℝ), U.domain; I, M⟯),
    ∃! x : S.Simplex U 0, S.base x = y

theorem HasManifoldVertices.bijective_base (h : S.HasManifoldVertices) :
    Function.Bijective S.toSmoothSimplicialSet.base := by
  constructor
  · intro x x' e
    refine (h point ⟨S.base x', S.contMDiff_base x'⟩).unique (funext fun t => ?_) rfl
    rw [Subsingleton.elim t origin]
    exact e
  · intro y
    obtain ⟨x, hx, -⟩ := h point (ContMDiffMap.const y)
    exact ⟨x, congrFun hx origin⟩

/-- Let `f : X → Y` and `g : Y → X` be morphisms with a relative homotopy from `f ≫ g` to the
identity. If the vertices of `Y` are the smooth maps to `M`, then so are the vertices of `X`. -/
theorem HasManifoldVertices.of_relativeHomotopy (h' : RelativeHomotopy (f ≫ g) (𝟙 X))
    (hY : Y.HasManifoldVertices) : X.HasManifoldVertices := by
  intro U y
  obtain ⟨x, hx, unique⟩ := hY U y
  refine ⟨Hom.app g x, (Hom.base_app g x).trans hx, fun x' hx' => ?_⟩
  have e : Hom.app f x' = x := unique _ ((Hom.base_app f x').trans hx')
  exact (h'.app_vertex x').symm.trans (congrArg (Hom.app g) e)

/-- Theorem 8.3 for full subcategories. Let `f`, `g` and the homotopies be as in
`isQuasiEquivalence_pullback`, and let the vertices of `X` and of `Y` be the smooth maps to `M`.
Then the internal differential of a representation of the smooth simplicial set of `X` or of `Y` is
a family of endomorphisms of the fibres of its graded bundle over `M`. For each property `C` of
graded bundles with a family of endomorphisms of the fibres, the pull-back along `f` restricts to a
quasi-equivalence between the full subcategories of the representations with this property. The
condition on `X` follows from the condition on `Y`, see `HasManifoldVertices.of_relativeHomotopy`.
-/
theorem isQuasiEquivalence_pullback_restrict (h : RelativeHomotopy (g ≫ f) (𝟙 Y))
    (h' : RelativeHomotopy (f ≫ g) (𝟙 X))
    (C : ∀ V : GradedBundle.{v} I M, (∀ y, V.Hom V y y) → Prop)
    (hX : X.HasManifoldVertices) (hY : Y.HasManifoldVertices) :
    ((Rep.pullbackFunctor (toSmooth.map f)).restrict
      (P := Rep.HasProperty.{u, v} C hY.bijective_base)
      (Q := Rep.HasProperty.{u, v} C hX.bijective_base)
      fun _ => Rep.HasProperty.pullback _ hX.bijective_base hY.bijective_base).IsQuasiEquivalence :=
  Rep.isQuasiEquivalence_pullback_restrict (g := toSmooth.map g) h.toPointedHomotopy
    h'.toPointedHomotopy C hX.bijective_base hY.bijective_base

/-- Theorem 8.3 for the regular representations. Let `f`, `g` and the homotopies be as in
`isQuasiEquivalence_pullback`, and let the vertices of `X` and of `Y` be the smooth maps to `M`.
Then the pull-back along `f` restricts to a quasi-equivalence between the full subcategories of the
regular representations of the smooth simplicial sets of `Y` and of `X`. -/
theorem isQuasiEquivalence_pullback_regular (h : RelativeHomotopy (g ≫ f) (𝟙 Y))
    (h' : RelativeHomotopy (f ≫ g) (𝟙 X)) (hX : X.HasManifoldVertices)
    (hY : Y.HasManifoldVertices) :
    ((Rep.pullbackFunctor (toSmooth.map f)).restrict (P := Rep.IsRegular.{u, v} hY.bijective_base)
      (Q := Rep.IsRegular.{u, v} hX.bijective_base)
      fun _ => Rep.IsRegular.pullback _ hX.bijective_base hY.bijective_base).IsQuasiEquivalence :=
  Rep.isQuasiEquivalence_pullback_regular (g := toSmooth.map g) h.toPointedHomotopy
    h'.toPointedHomotopy hX.bijective_base hY.bijective_base

end Invariance

end SimplicialPresheaf

end GlobalResolutions
