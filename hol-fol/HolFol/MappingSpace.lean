module

public import HolFol.Vertices
public import Mathlib.AlgebraicTopology.SimplicialCategory.Basic

/-!
# The simplicial category of `L∞`-algebroids

The `n`-simplices of the mapping space `HolFol.mapSSet` from `s` to `s'` are the `L∞`-morphisms
`Ω (Δ ^ n) ⊗ s → Ω (Δ ^ n) ⊗ s'` over `Ω (Δ ^ n) ⊗ 𝓐`, where `Ω (Δ ^ n)` is the algebra of
polynomial forms on the simplex. The change of parameters commutes with compositions and with the
identities. So the `L∞`-algebroids over a graded-commutative dg algebra `𝓐`, the objects of
`HolFol.LInfAlgebroidCat 𝓐`, form a simplicial category. The vertices of its mapping spaces are the
`L∞`-morphisms from `s` to `s'`.

Let `𝓑` be an algebra of parameters. Every `L∞`-morphism `F` from `s` to `s'` gives the constant
family `HolFol.LInfHom.tensor`, which is an `L∞`-morphism from `𝓑 ⊗ s` to `𝓑 ⊗ s'`. The constant
families are compatible with compositions, with the identities and with the change of parameters.
-/

@[expose] public section

universe u

namespace HolFol

open CategoryTheory DirectSum GSym MonoidalCategory TensorProduct Simplicial Opposite

section Parameters

variable {k A B B' : Type*} [CommRing k] [Algebra ℚ k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  [Ring B'] [Algebra k B']
variable {𝓐 : Cdga k A} {𝓑 : Cdga k B} {𝓑' : Cdga k B'}
variable {W : Type*} [AddCommGroup W] [Module k W] [Module A W] [IsScalarTower k A W]
variable {W' : Type*} [AddCommGroup W'] [Module k W'] [Module A W'] [IsScalarTower k A W']
variable {W'' : Type*} [AddCommGroup W''] [Module k W''] [Module A W''] [IsScalarTower k A W'']
variable {𝓦 : DGModule 𝓐 W} {𝓦' : DGModule 𝓐 W'} {𝓦'' : DGModule 𝓐 W''}
  {s : LInfAlgebroid 𝓦.toGrModule} {hs : ∀ x, s.q (ι 𝓦.gr x) = 𝓦.d x}
  {s' : LInfAlgebroid 𝓦'.toGrModule} {hs' : ∀ x, s'.q (ι 𝓦'.gr x) = 𝓦'.d x}
  {s'' : LInfAlgebroid 𝓦''.toGrModule} {hs'' : ∀ x, s''.q (ι 𝓦''.gr x) = 𝓦''.d x}

namespace LInfHom

/-- The change of parameters is compatible with compositions. -/
theorem comp_map (φ : CdgaHom 𝓑 𝓑')
    (G : LInfHom (s'.tensor 𝓑 hs').toPreLInfAlgebroid (s''.tensor 𝓑 hs'').toPreLInfAlgebroid)
    (F : LInfHom (s.tensor 𝓑 hs).toPreLInfAlgebroid (s'.tensor 𝓑 hs').toPreLInfAlgebroid) :
    (G.comp F).map φ = (G.map φ).comp (F.map φ) :=
  map_eq fun z ↦ by
    rw [comp_F, comp_F, expo_bmapS F.isHomog_F F.F_one (F.map_spec φ), map_spec]

/-- The change of parameters is compatible with the identities. -/
theorem id_map (φ : CdgaHom 𝓑 𝓑') :
    (LInfHom.id (s.tensor 𝓑 hs).toPreLInfAlgebroid).map φ = .id _ :=
  map_eq fun z ↦ letter_map (bmap_mem φ) z

section Constant

variable (𝓑 hs hs' hs'')

/-- **The constant family of an `L∞`-morphism.** This is the scalar extension of an `L∞`-morphism
`F` from `s` to `s'` to the parameters `𝓑`. It is the only `L∞`-morphism from `𝓑 ⊗ s` to `𝓑 ⊗ s'`
with the value `1 ⊗ F c` on the words `c` of `𝓦` (`HolFol.LInfHom.tensor_incS`,
`HolFol.LInfHom.eq_tensor`). -/
noncomputable def tensor (F : LInfHom s.toPreLInfAlgebroid s'.toPreLInfAlgebroid) :
    LInfHom (s.tensor 𝓑 hs).toPreLInfAlgebroid (s'.tensor 𝓑 hs').toPreLInfAlgebroid :=
  (exists_of_base F).choose

/-- The value of the constant family of `F` on the words `c` of `𝓦` is `1 ⊗ F c`. -/
theorem tensor_incS (F : LInfHom s.toPreLInfAlgebroid s'.toPreLInfAlgebroid) (c : GSym 𝓦.gr) :
    (F.tensor 𝓑 hs hs').F (incS 𝓑 𝓦.toGrModule c) = tmk 𝓑 𝓦'.toGrModule 1 (F.F c) :=
  (exists_of_base F).choose_spec c

variable {𝓑 hs hs'} in
/-- An `L∞`-morphism with the parameters `𝓑` is the constant family of `F` if its value on the words
`c` of `𝓦` is `1 ⊗ F c`. -/
theorem eq_tensor {F : LInfHom s.toPreLInfAlgebroid s'.toPreLInfAlgebroid}
    {K : LInfHom (s.tensor 𝓑 hs).toPreLInfAlgebroid (s'.tensor 𝓑 hs').toPreLInfAlgebroid}
    (h : ∀ c, K.F (incS 𝓑 𝓦.toGrModule c) = tmk 𝓑 𝓦'.toGrModule 1 (F.F c)) :
    K = F.tensor 𝓑 hs hs' :=
  ext_incS fun c ↦ (h c).trans (tensor_incS 𝓑 hs hs' F c).symm

/-- The constant family of the identity is the identity. -/
theorem tensor_id :
    (LInfHom.id s.toPreLInfAlgebroid).tensor 𝓑 hs hs = .id (s.tensor 𝓑 hs).toPreLInfAlgebroid :=
  (eq_tensor fun c ↦ ParamExt.incS_letter c).symm

/-- The constant family of a composition is the composition of the constant families. -/
theorem tensor_comp (G : LInfHom s'.toPreLInfAlgebroid s''.toPreLInfAlgebroid)
    (F : LInfHom s.toPreLInfAlgebroid s'.toPreLInfAlgebroid) :
    (G.comp F).tensor 𝓑 hs hs'' = (G.tensor 𝓑 hs' hs'').comp (F.tensor 𝓑 hs hs') :=
  (eq_tensor fun c ↦ by
    rw [comp_F, comp_F, expo_incS F.isHomog_F F.F_one (tensor_incS 𝓑 hs hs' F), tensor_incS]).symm

/-- The change of parameters sends the constant family of `F` to the constant family of `F`. -/
theorem tensor_map (F : LInfHom s.toPreLInfAlgebroid s'.toPreLInfAlgebroid) (ψ : CdgaHom 𝓑 𝓑') :
    (F.tensor 𝓑 hs hs').map ψ = F.tensor 𝓑' hs hs' :=
  eq_tensor fun c ↦ by
    rw [← bmapS_incS ψ, map_spec, tensor_incS, bmap_tmk, map_one ψ.toAlgHom]

end Constant

variable (hs hs') in
/-- If `k → 𝓑` is bijective, then the `L∞`-morphisms between the scalar extensions are the
`L∞`-morphisms from `s` to `s'`. -/
noncomputable def baseEquiv (hB : Function.Bijective (algebraMap k B)) :
    LInfHom s.toPreLInfAlgebroid s'.toPreLInfAlgebroid ≃
      LInfHom (s.tensor 𝓑 hs).toPreLInfAlgebroid (s'.tensor 𝓑 hs').toPreLInfAlgebroid :=
  (exists_equiv hs hs' hB).choose

theorem baseEquiv_incS (hB : Function.Bijective (algebraMap k B))
    (F : LInfHom s.toPreLInfAlgebroid s'.toPreLInfAlgebroid) (c : GSym 𝓦.gr) :
    (baseEquiv (𝓑 := 𝓑) hs hs' hB F).F (incS 𝓑 𝓦.toGrModule c) = tmk 𝓑 𝓦'.toGrModule 1 (F.F c) :=
  (exists_equiv hs hs' hB).choose_spec F c

/-- If `k → 𝓑` is bijective, then the `L∞`-morphism with the parameters `𝓑` which belongs to `F` is
the constant family of `F`. -/
theorem baseEquiv_eq_tensor (hB : Function.Bijective (algebraMap k B))
    (F : LInfHom s.toPreLInfAlgebroid s'.toPreLInfAlgebroid) :
    baseEquiv (𝓑 := 𝓑) hs hs' hB F = F.tensor 𝓑 hs hs' :=
  eq_tensor (baseEquiv_incS hB F)

variable (hs) in
theorem baseEquiv_id (hB : Function.Bijective (algebraMap k B)) :
    baseEquiv (𝓑 := 𝓑) hs hs hB (.id s.toPreLInfAlgebroid) = .id _ := by
  rw [baseEquiv_eq_tensor, tensor_id]

variable (hs hs' hs'') in
theorem baseEquiv_comp (hB : Function.Bijective (algebraMap k B))
    (G : LInfHom s'.toPreLInfAlgebroid s''.toPreLInfAlgebroid)
    (F : LInfHom s.toPreLInfAlgebroid s'.toPreLInfAlgebroid) :
    baseEquiv (𝓑 := 𝓑) hs hs'' hB (G.comp F) =
      (baseEquiv hs' hs'' hB G).comp (baseEquiv hs hs' hB F) := by
  rw [baseEquiv_eq_tensor, baseEquiv_eq_tensor, baseEquiv_eq_tensor, tensor_comp]

end LInfHom

end Parameters

section Space

variable {k A W W' : Type u} [Field k] [CharZero k] [Ring A] [Algebra k A] {𝓐 : Cdga k A}
variable [AddCommGroup W] [Module k W] [Module A W] [IsScalarTower k A W]
variable [AddCommGroup W'] [Module k W'] [Module A W'] [IsScalarTower k A W']

/-- The mapping space of two `L∞`-algebroids. Its `n`-simplices are the `L∞`-morphisms between the
scalar extensions to the polynomial forms on the `n`-simplex. -/
noncomputable def mapSSet {𝓦 : DGModule 𝓐 W} {𝓦' : DGModule 𝓐 W'}
    {s : LInfAlgebroid 𝓦.toGrModule} (hs : ∀ x, s.q (ι 𝓦.gr x) = 𝓦.d x)
    {s' : LInfAlgebroid 𝓦'.toGrModule} (hs' : ∀ x, s'.q (ι 𝓦'.gr x) = 𝓦'.d x) : SSet.{u} where
  obj a := LInfHom (s.tensor (formCdga k a.unop.len) hs).toPreLInfAlgebroid
    (s'.tensor (formCdga k a.unop.len) hs').toPreLInfAlgebroid
  map f := ↾fun F ↦ F.map (formPullback k f.unop)
  map_id a := ConcreteCategory.hom_ext _ _ fun F ↦
    (congrArg F.map (formPullback_id k a.unop)).trans F.map_id
  map_comp f g := ConcreteCategory.hom_ext _ _ fun F ↦
    (congrArg F.map (formPullback_comp k g.unop f.unop)).trans (F.map_comp _ _)

end Space

variable {k A : Type u} [Field k] [CharZero k] [Ring A] [Algebra k A]

/-- The objects of the category of `L∞`-algebroids over `𝓐`: a dg module with an `L∞`-algebroid
whose unary bracket is the differential. -/
structure LInfAlgebroidCat (𝓐 : Cdga k A) where
  /-- The type of the elements of the dg module. -/
  carrier : Type u
  [addCommGroup : AddCommGroup carrier]
  [baseModule : Module k carrier]
  [module : Module A carrier]
  [isScalarTower : IsScalarTower k A carrier]
  /-- The dg module. -/
  dg : DGModule 𝓐 carrier
  /-- The brackets and the anchors. -/
  str : LInfAlgebroid dg.toGrModule
  str_ι : ∀ x, str.q (ι dg.gr x) = dg.d x

namespace LInfAlgebroidCat

attribute [instance] addCommGroup baseModule module isScalarTower

variable {𝓐 : Cdga k A}

/-- The category of `L∞`-algebroids over `𝓐`. The morphisms are the `L∞`-morphisms. -/
noncomputable instance : Category (LInfAlgebroidCat 𝓐) where
  Hom X Y := LInfHom X.str.toPreLInfAlgebroid Y.str.toPreLInfAlgebroid
  id _ := .id _
  comp F G := LInfHom.comp G F
  id_comp F := LInfHom.comp_id F
  comp_id F := LInfHom.id_comp F
  assoc F G H := (LInfHom.comp_assoc H G F).symm

/-- The mapping spaces, with the composition of `L∞`-morphisms over the forms on a simplex. -/
noncomputable instance : EnrichedCategory SSet.{u} (LInfAlgebroidCat 𝓐) where
  Hom X Y := mapSSet X.str_ι Y.str_ι
  id X :=
    { app _ := ↾fun _ ↦ LInfHom.id _
      naturality _ _ f := ConcreteCategory.hom_ext _ _ fun _ ↦
        (LInfHom.id_map (hs := X.str_ι) (formPullback k f.unop)).symm }
  comp X Y Z :=
    { app _ := ↾fun z ↦ LInfHom.comp z.2 z.1
      naturality _ _ f := ConcreteCategory.hom_ext _ _ fun z ↦
        (LInfHom.comp_map (hs := X.str_ι) (hs' := Y.str_ι) (hs'' := Z.str_ι)
          (formPullback k f.unop) z.2 z.1).symm }
  id_comp _ _ := SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun F ↦ LInfHom.comp_id F
  comp_id _ _ := SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun F ↦ LInfHom.id_comp F
  assoc _ _ _ _ := SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun z ↦
    (LInfHom.comp_assoc z.2.2 z.2.1 z.1).symm

/-- The vertex of the composition is the composition of the vertices. -/
private theorem unitHomEquiv_comp {X Y Z : LInfAlgebroidCat 𝓐} (f : 𝟙_ SSet.{u} ⟶ (X ⟶[SSet.{u}] Y))
    (g : 𝟙_ SSet.{u} ⟶ (Y ⟶[SSet.{u}] Z)) :
    SSet.unitHomEquiv _ ((λ_ _).inv ≫ (f ⊗ₘ g) ≫ eComp SSet.{u} X Y Z) =
      (eComp SSet.{u} X Y Z).app _ (SSet.unitHomEquiv _ f, SSet.unitHomEquiv _ g) := rfl

/-- **The simplicial category of `L∞`-algebroids over `𝓐`.** The vertex of an `L∞`-morphism is its
scalar extension to the forms on a point. -/
noncomputable instance : SimplicialCategory (LInfAlgebroidCat 𝓐) where
  homEquiv {X Y} := (LInfHom.baseEquiv X.str_ι Y.str_ι (bijective_algebraMap_form_zero k)).trans
    (SSet.unitHomEquiv (mapSSet X.str_ι Y.str_ι)).symm
  homEquiv_id X := (SSet.unitHomEquiv _).injective <|
    ((SSet.unitHomEquiv _).apply_symm_apply _).trans (LInfHom.baseEquiv_id _ _)
  homEquiv_comp {X Y Z} F G := (SSet.unitHomEquiv _).injective <| by
    refine ((SSet.unitHomEquiv _).apply_symm_apply _).trans
      ((LInfHom.baseEquiv_comp X.str_ι Y.str_ι Z.str_ι _ G F).trans ?_)
    refine Eq.trans ?_ (unitHomEquiv_comp _ _).symm
    exact (congrArg₂ LInfHom.comp
      ((SSet.unitHomEquiv (mapSSet Y.str_ι Z.str_ι)).apply_symm_apply _)
      ((SSet.unitHomEquiv (mapSSet X.str_ι Y.str_ι)).apply_symm_apply _)).symm

end LInfAlgebroidCat

end HolFol
