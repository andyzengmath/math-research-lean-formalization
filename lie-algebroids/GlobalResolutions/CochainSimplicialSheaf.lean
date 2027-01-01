module

public import GlobalResolutions.CochainSimplexGluing
public import GlobalResolutions.TestSiteGluing
public import Mathlib.AlgebraicTopology.SimplicialObject.Basic

/-!
# The simplicial sheaf of a dg algebra over the smooth functions

Let `𝓒` be a commutative dg algebra with a homomorphism `f` from the smooth functions on a manifold
`N` to the elements of degree zero. The simplices `CochainSimplex f U p`, for the open subsets `U`
of the spaces `ℝ^d`, form a sheaf on the site of these open subsets and of all smooth maps between
them, for each `p`. The operators of the simplex category act on these sheaves by the affine maps
between the simplices. So one obtains a simplicial sheaf. If `𝓒` is the Chevalley–Eilenberg algebra
of an `L∞`-algebroid `E` over `N`, this is the full smooth integration of `E` in Section 4.1 of the
paper, and the sheaf property is Lemma 4.1.

A homomorphism `φ : 𝓓 → 𝓒` of dg algebras which is the identity on the functions on `N` induces a
morphism of simplicial sheaves from the simplices of `𝓒` to those of `𝓓`.

## Main definitions

* `CochainSimplex.presheaf`, `CochainSimplex.sheaf`: the sheaf of the `p`-simplices.
* `CochainSimplex.simplicialSheaf`: the simplicial sheaf.
* `CochainSimplex.simplicialSheafMap`: the morphism of simplicial sheaves of a homomorphism of dg
  algebras.

## Main results

* `CochainSimplex.isSheaf`: the `p`-simplices form a sheaf (Lemma 4.1).
* `CochainSimplex.simplicialSheafMap_id`, `CochainSimplex.simplicialSheafMap_comp`: the
  functoriality in the dg algebra.
-/

@[expose] public section

open CategoryTheory HolFol Opposite Set
open GlobalResolutions.Kernel.Bar
open GlobalResolutions.Kernel.Bar.TestOpen
open scoped ContDiff Manifold Simplicial

noncomputable section

namespace GlobalResolutions.Kernel.CE.CochainSimplex

universe u v

variable {F H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} {N : Type u} [TopologicalSpace N] [ChartedSpace H N]
  {C D D' : Type v} [Ring C] [Algebra ℝ C] [Ring D] [Algebra ℝ D] [Ring D'] [Algebra ℝ D']
  {𝓒 : Cdga ℝ C} {𝓓 : Cdga ℝ D} {𝓓' : Cdga ℝ D'}

/-! ### The sheaf of the simplices of a fixed dimension -/

section Sheaf

variable (f : 𝓒.Functions C^∞⟮I, N; ℝ⟯) (p : ℕ)

/-- The presheaf of the `p`-simplices of `𝓒` on the category of the open subsets `U` of the spaces
`ℝ^d`. A smooth map `U' → U` acts by the change of the parameters. -/
def presheaf : TestOpenᵒᵖ ⥤ Type (max u v) where
  obj U := CochainSimplex f (unop U).domain p
  map h := ↾fun a => a.change h.unop.smooth
  map_id U := ConcreteCategory.hom_ext _ _ fun a =>
    (a.change_congr _ (.id _) (ambient_id (unop U))).trans a.change_id
  map_comp h k := ConcreteCategory.hom_ext _ _ fun a =>
    (a.change_congr _ (h.unop.smooth.comp k.unop.smooth) (ambient_comp k.unop h.unop)).trans
      (a.change_comp _ _)

theorem presheaf_map {V U : TestOpen} (h : V ⟶ U) (a : CochainSimplex f U.domain p) :
    (presheaf f p).map h.op a = a.change h.smooth := rfl

/-- The restriction to an open subset in the presheaf is the restriction of simplices. -/
theorem presheaf_map_incl (U : TestOpen) (W : Set (Fin U.dim → ℝ)) (ho : IsOpen W)
    (a : CochainSimplex f U.domain p) :
    (presheaf f p).map (U.incl W ho).op a = a.restrict (inter_subset_left (t := W)) :=
  a.change_congr (U.incl W ho).smooth (.restrict inter_subset_left) (ambient_incl U W ho)

/-- **Lemma 4.1.** The `p`-simplices of a dg algebra over the smooth functions form a sheaf on the
site of the open subsets of the spaces `ℝ^d`. -/
theorem isSheaf : Presheaf.IsSheaf testTopology (presheaf f p) := by
  refine (isSheaf_iff_gluing _).mpr fun U ι W ho hc s hs => ?_
  change ∀ i, CochainSimplex f (U.domain ∩ W i) p at s
  have he (i j : ι) :
      (s i).restrict (inter_subset_inter_right U.domain (inter_subset_left (t := W j))) =
        (s j).restrict (inter_subset_inter_right U.domain (inter_subset_right (s := W i))) :=
    ((s i).change_congr (U.interLeft _ _ (ho i) (ho j)).smooth
      (.restrict (inter_subset_inter_right U.domain inter_subset_left))
      (ambient_interLeft U _ _ (ho i) (ho j))).symm.trans
      ((compatible_on_inter W ho hs i j).trans
        ((s j).change_congr (U.interRight _ _ (ho i) (ho j)).smooth
          (.restrict (inter_subset_inter_right U.domain inter_subset_right))
          (ambient_interRight U _ _ (ho i) (ho j))))
  refine (existsUnique_congr fun a => forall_congr' fun i => ?_).mpr (gluing W ho hc s he)
  exact iff_of_eq (congrArg (· = s i) (presheaf_map_incl f p U (W i) (ho i) a))

/-- The sheaf of the `p`-simplices of `𝓒`. -/
def sheaf : Sheaf testTopology (Type (max u v)) := ⟨presheaf f p, isSheaf f p⟩

end Sheaf

/-! ### The simplicial sheaf -/

section Simplicial

variable (f : 𝓒.Functions C^∞⟮I, N; ℝ⟯) {p q r : ℕ}

/-- The morphism of sheaves which is the pull-back along a map of simplices. -/
def sheafPullback (τ : SimplexMap p q) : sheaf f p ⟶ sheaf f q :=
  ObjectProperty.homMk
    { app := fun _ => ↾fun a => a.pullback τ
      naturality := fun _ _ h => ConcreteCategory.hom_ext _ _ fun a =>
        (a.change_pullback h.unop.smooth τ).symm }

theorem sheafPullback_top (p : ℕ) : sheafPullback f (Face.top p) = 𝟙 (sheaf f p) :=
  Sheaf.hom_ext (NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun a =>
    a.pullback_top))

theorem sheafPullback_comp (τ : SimplexMap p q) (κ : SimplexMap q r) :
    sheafPullback f (τ.comp κ) = sheafPullback f τ ≫ sheafPullback f κ :=
  Sheaf.hom_ext (NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun a =>
    a.pullback_comp τ κ))

/-- **The simplicial sheaf of a dg algebra over the smooth functions.** Its `p`-simplices over `U`
are the simplices `CochainSimplex f U p`. For the Chevalley–Eilenberg algebra of an `L∞`-algebroid
this is the full smooth integration. -/
def simplicialSheaf : SimplicialObject (Sheaf testTopology (Type (max u v))) where
  obj n := sheaf f (unop n).len
  map θ := sheafPullback f (SSet.stdSimplex.objEquiv.symm θ.unop)
  map_id n := sheafPullback_top f (unop n).len
  map_comp θ κ := sheafPullback_comp f (SSet.stdSimplex.objEquiv.symm θ.unop)
    (SSet.stdSimplex.objEquiv.symm κ.unop)

/-- The sections of the simplicial sheaf over `U` are the simplices over `U`. -/
theorem sections (p : ℕ) (U : TestOpen) :
    ((simplicialSheaf f).obj (op ⦋p⦌)).obj.obj (op U) = CochainSimplex f U.domain p := rfl

/-- A smooth map `h : V → U` acts on the simplicial sheaf by the change of the parameters. -/
theorem parameter_apply (p : ℕ) {V U : TestOpen} (h : V ⟶ U) (a : CochainSimplex f U.domain p) :
    ((simplicialSheaf f).obj (op ⦋p⦌)).obj.map h.op a = a.change h.smooth := rfl

/-- An operator `θ` acts on the simplicial sheaf by the pull-back along the affine map of simplices
which belongs to `θ`. -/
theorem simplex_apply (θ : ⦋q⦌ ⟶ ⦋p⦌) (U : TestOpen) (a : CochainSimplex f U.domain p) :
    (((simplicialSheaf f).map θ.op).hom.app (op U)) a =
      a.pullback (SSet.stdSimplex.objEquiv.symm θ) := rfl

end Simplicial

/-! ### The functoriality in the dg algebra -/

section Functoriality

variable {f : 𝓒.Functions C^∞⟮I, N; ℝ⟯} {g : 𝓓.Functions C^∞⟮I, N; ℝ⟯}
  {g' : 𝓓'.Functions C^∞⟮I, N; ℝ⟯}

/-- The morphism of simplicial sheaves which belongs to a homomorphism `φ : 𝓓 → 𝓒` of dg algebras
which is the identity on the functions on `N`. It sends a simplex of `𝓒` with the homomorphism `Φ`
to the simplex of `𝓓` with the homomorphism `Φ ∘ φ` and the same base map. -/
def simplicialSheafMap (φ : CdgaHom 𝓓 𝓒) (hφ : φ.IsOver g f) :
    simplicialSheaf f ⟶ simplicialSheaf g where
  app _ := ObjectProperty.homMk { app := fun _ => ↾fun a => a.comp φ hφ }

theorem simplicialSheafMap_apply (φ : CdgaHom 𝓓 𝓒) (hφ : φ.IsOver g f) (p : ℕ) (U : TestOpen)
    (a : CochainSimplex f U.domain p) :
    (((simplicialSheafMap φ hφ).app (op ⦋p⦌)).hom.app (op U)) a = a.comp φ hφ := rfl

theorem simplicialSheafMap_id (f : 𝓒.Functions C^∞⟮I, N; ℝ⟯) :
    simplicialSheafMap (.id 𝓒) (CdgaHom.isOver_id f) = 𝟙 (simplicialSheaf f) := rfl

theorem simplicialSheafMap_comp (φ : CdgaHom 𝓓 𝓒) (hφ : φ.IsOver g f) (ψ : CdgaHom 𝓓' 𝓓)
    (hψ : ψ.IsOver g' g) :
    simplicialSheafMap (φ.comp ψ) (hφ.comp hψ) =
      simplicialSheafMap φ hφ ≫ simplicialSheafMap ψ hψ := rfl

end Functoriality

end GlobalResolutions.Kernel.CE.CochainSimplex
