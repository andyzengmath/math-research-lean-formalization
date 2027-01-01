module

public import GlobalResolutions.SimplicialStalks
public import Mathlib.AlgebraicTopology.SimplicialSet.Presentable
public import Mathlib.CategoryTheory.Functor.KanExtension.DenseAtYoneda

/-!
# Matching objects of simplicial sheaves

Let `K` be a simplicial set and let `X` be a simplicial sheaf on the site of Euclidean open sets.
The matching object `M_K X` is the sheaf of sets

`U ↦ Hom(K, X(U))`,

where `X(U)` is the simplicial set of the sections of `X` over `U`. For the standard simplex it is
the sheaf `X_n`, by the Yoneda lemma. In general it is the limit of the sheaves `X_n` over the
category of the simplices `Δ[n] → K` of `K`, which is the usual definition of a matching object. If
`K` has dimension at most `N`, then the simplices of the dimensions `n ≤ N` are sufficient for this
limit. So `M_K X` is a finite limit of the sheaves `X_n` for each finite simplicial set `K`, as in
the paper. The functor `K ↦ M_K X` sends all colimits of simplicial sets to limits of sheaves. For
`K = Λ[n, k]` the sections of `M_K X` over `U` are the horns in `X(U)`.

Composition with the maps `X(U) → X_d` sends the germ of a map `K → X(U)` to a map from `K` to the
stalk `X_d`. We show that this gives a bijection

`(M_K X)_d ≅ Hom(K, X_d)`

for each finite simplicial set `K`. The reason is that `X_d` is the colimit of a sequence and that
`Hom(K, -)` commutes with filtered colimits. The bijection is natural in `K` and `X`. In the paper
it is derived from the description of `M_K X` as a finite limit, because the stalk functors preserve
finite limits.

## Main definitions

* `SimplicialSheaf.matching`: the matching object `M_K X` as a functor of `K` and `X`.
* `SimplicialSheaf.matchingCone`: the morphisms `M_K X → X_n` of the simplices `Δ[n] → K`.
* `SimplicialSheaf.simplicesLE`: the simplices `Δ[n] → K` of the dimensions `n ≤ N`.
* `SimplicialSheaf.matchingFiber`: the natural map `(M_K X)_d → Hom(K, X_d)`.

## Main results

* `SimplicialSheaf.matchingStdSimplexIso`: `M_{Δ[n]} X ≅ X_n`, naturally in `n` and `X`.
* `SimplicialSheaf.isLimitMatchingCone`: `M_K X` is the limit of the sheaves `X_n` over the
  simplices of `K`.
* `SimplicialSheaf.isLimitMatchingConeLE`: if the dimension of `K` is at most `N`, then `M_K X` is
  the limit of the sheaves `X_n` over the simplices of `K` of the dimensions `n ≤ N`.
* `SimplicialSheaf.exists_finCategory_matching_iso_lim`: if `K` is finite, then `M_K X` is a finite
  limit of the sheaves `X_n`, naturally in `X`.
* `SimplicialSheaf.preservesLimitsOfShape_matching_flip_obj`,
  `SimplicialSheaf.preservesLimitsOfShape_matching_obj`: `M_K X` sends colimits in `K` and limits in
  `X` to limits.
* `SimplicialSheaf.bijective_matchingFiber`: the map `(M_K X)_d → Hom(K, X_d)` is bijective if `K`
  is finite.
-/

@[expose] public section

open CategoryTheory Limits Opposite
open scoped Simplicial

noncomputable section

namespace GlobalResolutions.SimplicialSheaf

open Kernel.Bar Kernel.Bar.TestOpen

universe u

/-- The matching object `M_K X` of a simplicial set `K` and a simplicial sheaf `X`. This is the
sheaf of sets `U ↦ Hom(K, X(U))`. It is contravariant in `K` and covariant in `X`. -/
def matching : SSet.{u}ᵒᵖ ⥤ SimplicialSheaf.{u} ⥤ SmoothSheaf.{u} where
  obj K :=
    { obj := fun X => ⟨sections.obj X ⋙ coyoneda.obj K,
        (isSheaf_iff_isSheaf_of_type _ _).mpr (isSheaf_sections X K.unop)⟩
      map := fun f => ObjectProperty.homMk (Functor.whiskerRight (sections.map f) (coyoneda.obj K))
      map_id := fun X => Sheaf.hom_ext
        ((congrArg (fun φ => Functor.whiskerRight φ (coyoneda.obj K)) (sections.map_id X)).trans
          (Functor.whiskerRight_id _))
      map_comp := fun f g => Sheaf.hom_ext
        ((congrArg (fun φ => Functor.whiskerRight φ (coyoneda.obj K)) (sections.map_comp f g)).trans
          (Functor.whiskerRight_comp _ _ _)) }
  map k :=
    { app := fun X => ObjectProperty.homMk (Functor.whiskerLeft (sections.obj X) (coyoneda.map k))
      naturality := fun X Y f => by
        ext U φ
        exact (Category.assoc _ _ _).symm }
  map_id K := by
    ext X U φ
    exact Category.id_comp _
  map_comp k l := by
    ext X U φ
    exact Category.assoc _ _ _

section Sections

variable {K L : SSet.{u}} {X Y : SimplicialSheaf.{u}} {U V : TestOpen}

/-- The sections of `M_K X` over `U` are the maps from `K` to `X(U)`. -/
theorem matching_obj_obj_obj (K : SSet.{u}) (X : SimplicialSheaf.{u}) (U : TestOpen) :
    ((matching.obj (op K)).obj X).obj.obj (op U) = (K ⟶ (sections.obj X).obj (op U)) := rfl

/-- The restriction of a section `K → X(U)` of `M_K X` is its composition with the restriction map
of `X`. -/
theorem matching_obj_obj_map (f : V ⟶ U) (φ : K ⟶ (sections.obj X).obj (op U)) :
    ((matching.obj (op K)).obj X).obj.map f.op φ = φ ≫ (sections.obj X).map f.op := rfl

/-- The morphism `M_K X → M_K Y` of `f : X → Y` is the composition of maps `K → X(U)` with `f`. -/
theorem matching_obj_map_app (f : X ⟶ Y) (φ : K ⟶ (sections.obj X).obj (op U)) :
    ((matching.obj (op K)).map f).hom.app (op U) φ = φ ≫ (sections.map f).app (op U) := rfl

/-- The morphism `M_L X → M_K X` of `i : K → L` is the restriction of maps `L → X(U)` along `i`. -/
theorem matching_map_app_app (i : K ⟶ L) (φ : L ⟶ (sections.obj X).obj (op U)) :
    ((matching.map i.op).app X).hom.app (op U) φ = i ≫ φ := rfl

end Sections

/-- The matching object of the standard simplex `Δ[n]` is the sheaf of the `n`-simplices:
`M_{Δ[n]} X ≅ X_n`, naturally in `n` and `X`. A section of `M_{Δ[n]} X` over `U` is a map
`Δ[n] → X(U)`, and it corresponds to an `n`-simplex of `X(U)` by the Yoneda lemma. -/
def matchingStdSimplexIso :
    SSet.stdSimplex.{u}.op ⋙ matching.{u} ≅ evaluation SimplexCategoryᵒᵖ SmoothSheaf.{u} :=
  NatIso.ofComponents
    (fun n => NatIso.ofComponents
      (fun X => ObjectProperty.isoMk _ (NatIso.ofComponents
        (fun U => (SSet.yonedaEquiv (X := (sections.obj X).obj U) (n := n.unop)).toIso)
        fun f => by
          ext φ
          rfl))
      fun f => by
        ext U φ
        rfl)
    fun θ => by
      ext X U φ
      exact (SSet.yonedaEquiv_naturality _ _).symm

theorem matchingStdSimplexIso_hom_apply (n : SimplexCategory) (X : SimplicialSheaf.{u})
    {U : TestOpen} (φ : SSet.stdSimplex.obj n ⟶ (sections.obj X).obj (op U)) :
    ((matchingStdSimplexIso.{u}.hom.app (op n)).app X).hom.app (op U) φ = SSet.yonedaEquiv φ := rfl

theorem matchingStdSimplexIso_inv_apply (n : SimplexCategory) (X : SimplicialSheaf.{u})
    {U : TestOpen} (σ : ((sections.obj X).obj (op U)).obj (op n)) :
    ((matchingStdSimplexIso.{u}.inv.app (op n)).app X).hom.app (op U) σ =
      SSet.yonedaEquiv.symm σ := rfl

/-! ### Matching objects as limits -/

/-- The functor `X ↦ M_K X` preserves limits. -/
instance preservesLimitsOfShape_matching_obj (K : SSet.{u}ᵒᵖ) {J : Type*} [Category* J]
    [HasLimitsOfShape J (Type u)] : PreservesLimitsOfShape J (matching.{u}.obj K) := by
  have : PreservesLimitsOfShape J (matching.{u}.obj K ⋙ sheafToPresheaf _ _) :=
    preservesLimitsOfShape_of_evaluation _ _ fun U => inferInstanceAs
      (PreservesLimitsOfShape J (sections ⋙ (evaluation _ _).obj U ⋙ coyoneda.obj K))
  exact preservesLimitsOfShape_of_reflects_of_preserves _ (sheafToPresheaf testTopology (Type u))

/-- The functor `K ↦ M_K X` sends colimits of simplicial sets to limits of sheaves. For example the
matching object of a disjoint union is a product, and for the empty simplicial set it is the
terminal sheaf. -/
instance preservesLimitsOfShape_matching_flip_obj (X : SimplicialSheaf.{u}) {J : Type*}
    [Category* J] [HasLimitsOfShape J (Type u)] :
    PreservesLimitsOfShape J (matching.{u}.flip.obj X) := by
  have : PreservesLimitsOfShape J (matching.{u}.flip.obj X ⋙ sheafToPresheaf _ _) :=
    preservesLimitsOfShape_of_evaluation _ _ fun U => inferInstanceAs
      (PreservesLimitsOfShape J (yoneda.obj ((sections.obj X).obj U)))
  exact preservesLimitsOfShape_of_reflects_of_preserves _ (sheafToPresheaf testTopology (Type u))

section Limit

variable (K : SSet.{u}) (X : SimplicialSheaf.{u})

/-- Each simplex `σ : Δ[n] → K` gives the morphism of sheaves `M_K X → M_{Δ[n]} X ≅ X_n`. It sends a
map `φ : K → X(U)` to the `n`-simplex `φ(σ)` of `X(U)`. These morphisms are a cone over the functor
`(σ : Δ[n] → K) ↦ X_n` on the category of the simplices of `K`. -/
def matchingCone : Cone ((CostructuredArrow.proj SSet.stdSimplex.{u} K).op ⋙ X) where
  pt := (matching.obj (op K)).obj X
  π :=
    { app := fun σ => (matching.map σ.unop.hom.op).app X ≫
        (matchingStdSimplexIso.hom.app (op σ.unop.left)).app X
      naturality := fun σ τ f => by
        have h := NatTrans.congr_app (matchingStdSimplexIso.{u}.hom.naturality f.unop.left.op) X
        have w : (matching.map τ.unop.hom.op).app X = (matching.map σ.unop.hom.op).app X ≫
            (matching.map (SSet.stdSimplex.map f.unop.left).op).app X := by
          rw [← CostructuredArrow.w f.unop, op_comp, matching.map_comp]
          rfl
        refine (Category.id_comp _).trans ?_
        rw [w]
        exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h).trans
          (Category.assoc _ _ _).symm) }

/-- The morphism `M_K X → X_n` of a simplex `σ : Δ[n] → K` sends `φ : K → X(U)` to the `n`-simplex
`φ ∘ σ` of `X(U)`. -/
theorem matchingCone_π_app_apply (σ : CostructuredArrow SSet.stdSimplex.{u} K) {U : TestOpen}
    (φ : K ⟶ (sections.obj X).obj (op U)) :
    ((matchingCone K X).π.app (op σ)).hom.app (op U) φ = SSet.yonedaEquiv (σ.hom ≫ φ) := rfl

/-- The matching object `M_K X` is the limit of the sheaves `X_n` over the category of the simplices
`Δ[n] → K` of `K`. -/
def isLimitMatchingCone : IsLimit (matchingCone K X) :=
  let e : SSet.stdSimplex.{u}.op ⋙ matching.{u}.flip.obj X ≅ X :=
    NatIso.ofComponents (fun n => (matchingStdSimplexIso.app n).app X)
      fun f => NatTrans.congr_app (matchingStdSimplexIso.{u}.hom.naturality f) X
  IsLimit.equivOfNatIsoOfIso
    (Functor.isoWhiskerLeft (CostructuredArrow.proj SSet.stdSimplex.{u} K).op e) _
    (matchingCone K X) (Cone.ext (Iso.refl _) fun σ => by
      refine Eq.trans ?_ (Category.id_comp _).symm
      change (matching.map (𝟙 _ ≫ σ.unop.hom).op).app X ≫ _ = _
      rw [Category.id_comp]
      rfl)
    (isLimitOfPreserves (matching.flip.obj X) (IsColimit.op (denseAtUliftYoneda K)))

/-- The morphism `M_K X → X_n` of a simplex `σ : Δ[n] → K` is natural in `X`. -/
theorem matching_map_matchingCone_π {X Y : SimplicialSheaf.{u}} (f : X ⟶ Y)
    (σ : (CostructuredArrow SSet.stdSimplex.{u} K)ᵒᵖ) :
    (matching.obj (op K)).map f ≫ (matchingCone K Y).π.app σ =
      (matchingCone K X).π.app σ ≫ f.app (op σ.unop.left) := by
  ext U φ
  rfl

end Limit

section FiniteLimit

variable (K : SSet.{u}) (N : ℕ)

/-- The simplices `Δ[n] → K` of the dimensions `n ≤ N`. They are the objects of a full subcategory
of the category of the simplices of `K`. -/
def simplicesLE : ObjectProperty (CostructuredArrow SSet.stdSimplex.{u} K) :=
  fun σ => σ.left.len ≤ N

/-- Let `K` be a simplicial set of dimension at most `N`. Then the inclusion of the category of the
simplices of `K` of the dimensions `n ≤ N` in the category of all simplices of `K` is a final
functor. The reason is that each simplex of `K` is of the form `θ^* y` for a unique nondegenerate
simplex `y` and a unique surjection `θ`, and that the dimensions of the nondegenerate simplices are
at most `N`. -/
instance final_simplicesLE [K.HasDimensionLE N] : (simplicesLE K N).ι.Final where
  out σ := by
    obtain ⟨m, f, hf, y, hy⟩ := K.exists_nonDegenerate (SSet.yonedaEquiv σ.hom)
    let Y₀ : (simplicesLE K N).FullSubcategory :=
      ⟨CostructuredArrow.mk (SSet.yonedaEquiv.symm y.1), K.dim_le_of_nonDegenerate y N⟩
    let a₀ : σ ⟶ Y₀.obj := CostructuredArrow.homMk f
      ((SSet.yonedaEquiv_symm_map _ _).symm.trans ((Equiv.symm_apply_eq _).mpr hy.symm))
    let A₀ : StructuredArrow σ (simplicesLE K N).ι := StructuredArrow.mk (Y := Y₀) a₀
    have : Nonempty (StructuredArrow σ (simplicesLE K N).ι) := ⟨A₀⟩
    suffices h : ∀ A : StructuredArrow σ (simplicesLE K N).ι, Zigzag A A₀ from
      zigzag_isConnected fun A B => (h A).trans (h B).symm
    intro A
    let g : σ.left ⟶ A.right.obj.left := A.hom.left
    have hg : SSet.stdSimplex.map g ≫ A.right.obj.hom = σ.hom := CostructuredArrow.w A.hom
    let z := K.map (image.ι g).op (SSet.yonedaEquiv A.right.obj.hom)
    have hz : SSet.yonedaEquiv.symm z = SSet.stdSimplex.map (image.ι g) ≫ A.right.obj.hom :=
      (SSet.yonedaEquiv_symm_map _ _).trans (congrArg _ (Equiv.symm_apply_apply _ _))
    obtain ⟨j, h, hh, y', hy'⟩ := K.exists_nonDegenerate (n := (image g).len) z
    have hx : SSet.stdSimplex.map (factorThruImage g) ≫ SSet.yonedaEquiv.symm z = σ.hom := by
      rw [hz, ← Category.assoc, ← Functor.map_comp, image.fac, hg]
    have hx' : SSet.yonedaEquiv σ.hom = K.map (factorThruImage g ≫ h).op y' := by
      rw [← hx, ← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply, hy', op_comp,
        Functor.map_comp_apply]
    have : Epi (factorThruImage g ≫ h) := epi_comp _ _
    obtain rfl := K.unique_nonDegenerate_dim _ f y hy (factorThruImage g ≫ h) y' hx'
    obtain rfl := K.unique_nonDegenerate_simplex _ f y hy (factorThruImage g ≫ h) y' hx'
    have e := K.unique_nonDegenerate_map _ f y hy (factorThruImage g ≫ h) y hx'
    have hl : (image g).len ≤ N := (SimplexCategory.len_le_of_mono (image.ι g)).trans A.right.2
    let Y₁ : (simplicesLE K N).FullSubcategory :=
      ⟨CostructuredArrow.mk (SSet.yonedaEquiv.symm z), hl⟩
    let a₁ : σ ⟶ Y₁.obj := CostructuredArrow.homMk (factorThruImage g) hx
    let A₁ : StructuredArrow σ (simplicesLE K N).ι := StructuredArrow.mk (Y := Y₁) a₁
    let b : Y₁ ⟶ A.right := ObjectProperty.homMk (CostructuredArrow.homMk (image.ι g) hz.symm)
    let c : Y₁ ⟶ Y₀ := ObjectProperty.homMk (CostructuredArrow.homMk h
      ((SSet.yonedaEquiv_symm_map _ _).symm.trans (congrArg _ hy'.symm)))
    exact Zigzag.of_inv_hom (j₂ := A₁)
      (StructuredArrow.homMk b (CostructuredArrow.hom_ext _ _ (image.fac g)))
      (StructuredArrow.homMk c (CostructuredArrow.hom_ext _ _ e.symm))

/-- A finite simplicial set has only finitely many simplices of the dimensions `n ≤ N`. -/
instance finite_simplicesLE [K.Finite] : Finite (simplicesLE K N).FullSubcategory := by
  refine Finite.of_surjective (α := Σ n : Fin (N + 1), K _⦋n⦌)
    (fun x => ⟨CostructuredArrow.mk (SSet.yonedaEquiv.symm x.2), Nat.le_of_lt_succ x.1.2⟩)
    fun σ => ⟨⟨⟨σ.obj.left.len, Nat.lt_succ_of_le σ.property⟩, SSet.yonedaEquiv σ.obj.hom⟩, ?_⟩
  refine ObjectProperty.FullSubcategory.ext ?_
  exact (congrArg CostructuredArrow.mk (Equiv.symm_apply_apply _ _)).trans
    (CostructuredArrow.eq_mk _).symm

instance finite_hom_simplicesLE (σ τ : (simplicesLE K N).FullSubcategory) : Finite (σ ⟶ τ) :=
  Finite.of_injective (fun f => f.hom.left) fun _ _ h =>
    ObjectProperty.hom_ext _ (CostructuredArrow.hom_ext _ _ h)

/-- Let `K` be a simplicial set of dimension at most `N`. Then the matching object `M_K X` is the
limit of the sheaves `X_n` over the category of the simplices `Δ[n] → K` of the dimensions
`n ≤ N`. -/
def isLimitMatchingConeLE [K.HasDimensionLE N] (X : SimplicialSheaf.{u}) :
    IsLimit ((matchingCone K X).whisker (simplicesLE K N).ι.op) :=
  (Functor.Initial.isLimitWhiskerEquiv _ _).symm (isLimitMatchingCone K X)

/-- For a finite simplicial set `K` the matching object `M_K X` is a finite limit of the sheaves
`X_n`. More precisely, there are a finite category `J` and a functor `D` from `J` to the opposite of
the simplex category, which depend only on `K`, such that `M_K X` is the limit of the sheaves
`X_{D(j)}` over `J`, naturally in `X`. -/
theorem exists_finCategory_matching_iso_lim [K.Finite] :
    ∃ (J : Type) (_ : SmallCategory J) (_ : FinCategory J) (D : J ⥤ SimplexCategoryᵒᵖ),
      Nonempty (matching.{u}.obj (op K) ≅ (Functor.whiskeringLeft J _ _).obj D ⋙ lim) := by
  obtain ⟨N, hN⟩ := K.hasDimensionLT_of_finite
  have : K.HasDimensionLE N := K.hasDimensionLT_of_le N (N + 1)
  let C := (simplicesLE K N).FullSubcategory
  let e : Shrink.{0} C ≌ C := (Shrink.equivalence.{0} C).symm
  have : Finite (Shrink.{0} C) := Finite.of_equiv C (equivShrink.{0} C)
  have (a b : Shrink.{0} C) : Finite (a ⟶ b) := Finite.of_injective e.functor.map
    e.functor.map_injective
  have : FinCategory (Shrink.{0} C) :=
    { fintypeObj := Fintype.ofFinite _, fintypeHom := fun _ _ => Fintype.ofFinite _ }
  let D : (Shrink.{0} C)ᵒᵖ ⥤ SimplexCategoryᵒᵖ :=
    (e.functor ⋙ (simplicesLE K N).ι ⋙ CostructuredArrow.proj SSet.stdSimplex.{u} K).op
  let c (X : SimplicialSheaf.{u}) : Cone (D ⋙ X) :=
    ((matchingCone K X).whisker (simplicesLE K N).ι.op).whisker e.functor.op
  have hc (X : SimplicialSheaf.{u}) : IsLimit (c X) :=
    (Functor.Initial.isLimitWhiskerEquiv _ _).symm (isLimitMatchingConeLE K N X)
  refine ⟨(Shrink.{0} C)ᵒᵖ, inferInstance, inferInstance, D,
    ⟨NatIso.ofComponents (fun X => (hc X).conePointUniqueUpToIso (limit.isLimit (D ⋙ X)))
      fun {X Y} f => limit.hom_ext fun j => ?_⟩⟩
  have h₁ := (hc Y).conePointUniqueUpToIso_hom_comp (limit.isLimit (D ⋙ Y)) j
  have h₂ := (hc X).conePointUniqueUpToIso_hom_comp (limit.isLimit (D ⋙ X)) j
  have h₃ : lim.map (Functor.whiskerLeft D f) ≫ limit.π (D ⋙ Y) j =
      limit.π (D ⋙ X) j ≫ f.app (D.obj j) := limMap_π _ _
  exact (Category.assoc _ _ _).trans <| (congrArg (_ ≫ ·) h₁).trans <|
    (matching_map_matchingCone_π K f _).trans <| (congrArg (· ≫ _) h₂).symm.trans <|
    (Category.assoc _ _ _).trans <| (congrArg (_ ≫ ·) h₃).symm.trans (Category.assoc _ _ _).symm

end FiniteLimit

/-! ### Stalks of matching objects -/

/-- The natural map `(M_K X)_d → Hom(K, X_d)`. It sends the germ of a map `K → X(U)` to its
composition with the map `X(U) → X_d` which sends a simplex to its germ. -/
def matchingFiber (d : ℕ) :
    matching.{u} ⋙ (Functor.whiskeringRight _ _ _).obj (germPoint.{u} d).sheafFiber ⟶
      coyoneda ⋙ (Functor.whiskeringLeft _ _ _).obj (stalk.{u} d) where
  app K :=
    { app := fun X => (fiberComparison d (coyoneda.obj K)).app (sections.obj X)
      naturality := fun _ _ f => (fiberComparison d (coyoneda.obj K)).naturality (sections.map f) }
  naturality _ _ k := NatTrans.ext (funext fun X =>
    fiberComparison_naturality (sections.obj X) (coyoneda.map k))

/-- The formula for the map `(M_K X)_d → Hom(K, X_d)`: the germ of `φ : K → X(U)` is sent to the
composition of `φ` with the map `X(U) → X_d` of the germs. -/
theorem matchingFiber_toPresheafFiber (d : ℕ) (K : SSet.{u}) (X : SimplicialSheaf.{u})
    {U : TestOpen} (x : (germPoint.{u} d).fiber.obj U) (φ : K ⟶ (sections.obj X).obj (op U)) :
    ((matchingFiber d).app (op K)).app X
        ((germPoint.{u} d).toPresheafFiber U x ((matching.obj (op K)).obj X).obj φ) =
      φ ≫ toStalk (sections.obj X) x :=
  ConcreteCategory.congr_hom
    (toPresheafFiber_fiberComparison (sections.obj X) (coyoneda.obj (op K)) x) φ

/-- For a finite simplicial set `K` the functor `Hom(K, -)` preserves colimits of sequences. -/
instance preservesColimitsOfShape_nat_coyoneda (K : SSet.{u}) [K.Finite] :
    PreservesColimitsOfShape ℕ (coyoneda.obj (op K)) :=
  have : IsCardinalFiltered ℕ Cardinal.aleph0.{u} :=
    (isCardinalFiltered_aleph0_iff ℕ).mpr inferInstance
  preservesColimitsOfShape_of_isCardinalPresentable_of_essentiallySmall.{u} K Cardinal.aleph0 ℕ

section Finite

variable (d : ℕ) (K : SSet.{u}) [K.Finite]

instance isIso_matchingFiber_app_app (X : SimplicialSheaf.{u}) :
    IsIso (((matchingFiber d).app (op K)).app X) :=
  isIso_fiberComparison_app (sections.obj X) (coyoneda.obj (op K))

/-- For a finite simplicial set `K` the map `(M_K X)_d → Hom(K, X_d)` is bijective. -/
theorem bijective_matchingFiber (X : SimplicialSheaf.{u}) :
    Function.Bijective (((matchingFiber d).app (op K)).app X) :=
  (isIso_iff_bijective _).mp inferInstance

/-- The isomorphism `(M_K X)_d ≅ Hom(K, X_d)` for a finite simplicial set `K`, naturally in `X`. -/
def matchingFiberIso :
    matching.obj (op K) ⋙ (germPoint.{u} d).sheafFiber ≅ stalk d ⋙ coyoneda.obj (op K) :=
  have : IsIso ((matchingFiber d).app (op K)) := NatIso.isIso_of_isIso_app _
  asIso ((matchingFiber d).app (op K))

end Finite

end GlobalResolutions.SimplicialSheaf
