module

public import GlobalResolutions.GermPoints
public import Mathlib.AlgebraicTopology.SimplicialSet.Basic
public import Mathlib.CategoryTheory.Adjunction.Whiskering

/-!
# Stalks of simplicial sheaves

Let `𝓔` be the category of the sheaves of sets on the site of Euclidean open sets, and let `s𝓔` be
the category of the simplicial objects of `𝓔`, the simplicial sheaves. For a simplicial sheaf `X`
and an open set `U` the sections over `U` form a simplicial set `X(U)`, with `X(U)_n = X_n(U)`. So
`X` is the same as a presheaf of simplicial sets which satisfies the sheaf condition in each degree.

The stalk of `X` at the germ point `p_d` is the simplicial set `X_d = p_d^* X` with the
`n`-simplices `(X_d)_n = (X_n)_d`. It is the colimit of the simplicial sets `X(D_n)` over the balls
`D_n` in `ℝ^d`. The functor `X ↦ X_d` preserves finite limits and all colimits, and the functors for
all `d ≥ 0` together detect isomorphisms, monomorphisms and epimorphisms.

Let `G` be a functor on the category of simplicial sets. For a presheaf `P` of simplicial sets there
is a natural map from the stalk of the presheaf `U ↦ G(P(U))` to `G(P_d)`. It is an isomorphism if
`G` preserves colimits of sequences. The computations of stalks in the following files use this
comparison map, for example those for matching objects, for cotensors and for the functor `Ex`.

## Main definitions

* `SmoothSheaf`, `SimplicialSheaf`: the categories `𝓔` and `s𝓔`.
* `SimplicialSheaf.sections`: the presheaf of simplicial sets `U ↦ X(U)`, as a functor of `X`. This
  functor is fully faithful, see `SimplicialSheaf.fullyFaithfulSections`.
* `SimplicialSheaf.ofSections`: the simplicial sheaf of a presheaf of simplicial sets which is a
  sheaf in each degree.
* `SimplicialSheaf.stalk`: the functor `X ↦ X_d`.
* `SimplicialSheaf.presheafStalk`: the same functor for presheaves of simplicial sets.
* `SimplicialSheaf.fiberComparison`, `SimplicialSheaf.stalkComparison`: the comparison maps for a
  functor `G` from simplicial sets to another category, respectively to simplicial sets.

## Main results

* `SimplicialSheaf.isColimitStalkCocone`: the simplicial set `P_d` is the colimit of the sequence of
  the simplicial sets `P(D_n)`.
* `SimplicialSheaf.preservesFiniteLimits_stalk`, `SimplicialSheaf.preservesColimits_stalk`: the
  functor `X ↦ X_d` preserves finite limits and all colimits.
* `SimplicialSheaf.jointlyReflectIsomorphisms_stalk`, `SimplicialSheaf.isIso_iff_stalk`,
  `SimplicialSheaf.mono_iff_stalk`, `SimplicialSheaf.epi_iff_stalk`: the stalks detect isomorphisms,
  monomorphisms and epimorphisms.
* `SimplicialSheaf.isIso_fiberComparison_app`, `SimplicialSheaf.isIso_stalkComparison_app`: the
  comparison maps are isomorphisms if `G` preserves colimits of sequences.
* `SimplicialSheaf.constStalkIso`: the stalks of a constant simplicial sheaf are constant simplicial
  sets.
* `SimplicialSheaf.stalkOriginIso`: the stalk at `p_0` is the simplicial set of the sections over
  the one-point space.
-/

@[expose] public section

open CategoryTheory Limits Opposite
open scoped Simplicial

noncomputable section

namespace GlobalResolutions

open Kernel.Bar Kernel.Bar.TestOpen

universe u v w

/-- The category `𝓔` of the sheaves of sets on the site of Euclidean open sets. -/
abbrev SmoothSheaf := Sheaf testTopology (Type u)

/-- The category `s𝓔` of the simplicial sheaves on the site of Euclidean open sets, which are the
simplicial objects in the category of sheaves of sets. -/
abbrev SimplicialSheaf := SimplicialObject SmoothSheaf.{u}

namespace SimplicialSheaf

instance isEquivalence_flipFunctor {C : Type*} [Category* C] {D : Type*} [Category* D] {E : Type*}
    [Category* E] : (flipFunctor C D E).IsEquivalence :=
  Functor.flipping.isEquivalence_functor

/-! ### Sections -/

/-- The sections of a simplicial sheaf `X` over the open sets `U` form simplicial sets `X(U)`. This
is the functor which sends `X` to the presheaf of simplicial sets `U ↦ X(U)`, with
`X(U)_n = X_n(U)`. -/
def sections : SimplicialSheaf.{u} ⥤ TestOpenᵒᵖ ⥤ SSet.{u} :=
  (Functor.whiskeringRight _ _ _).obj (sheafToPresheaf testTopology (Type u)) ⋙ flipFunctor _ _ _

/-- A family of maps of simplicial sets `X(U) → Y(U)` which is natural in `U` gives a morphism of
simplicial sheaves. -/
def homOfSections {X Y : SimplicialSheaf.{u}} (φ : sections.obj X ⟶ sections.obj Y) : X ⟶ Y where
  app n := ObjectProperty.homMk (((flipFunctor _ _ _).map φ).app n)
  naturality _ _ θ := Sheaf.hom_ext (((flipFunctor _ _ _).map φ).naturality θ)

/-- The morphisms of simplicial sheaves `X → Y` are the same as the families of maps of simplicial
sets `X(U) → Y(U)` which are natural in `U`. -/
def fullyFaithfulSections : sections.{u}.FullyFaithful where
  preimage := homOfSections

theorem sections_map_homOfSections {X Y : SimplicialSheaf.{u}}
    (φ : sections.obj X ⟶ sections.obj Y) : sections.map (homOfSections φ) = φ := rfl

instance full_sections : sections.{u}.Full := fullyFaithfulSections.full

instance faithful_sections : sections.{u}.Faithful := fullyFaithfulSections.faithful

/-- The sections of a limit of simplicial sheaves are the limits of the simplicial sets of
sections. -/
instance preservesLimitsOfShape_sections {J : Type*} [Category* J] [HasLimitsOfShape J (Type u)] :
    PreservesLimitsOfShape J sections.{u} := by
  have : PreservesLimitsOfShape J ((Functor.whiskeringRight SimplexCategoryᵒᵖ SmoothSheaf.{u}
      (TestOpenᵒᵖ ⥤ Type u)).obj (sheafToPresheaf testTopology (Type u))) :=
    whiskeringRight_preservesLimitsOfShape _
  exact comp_preservesLimitsOfShape _ (flipFunctor _ _ _)

/-- A presheaf of simplicial sets is a sheaf if and only if the `n`-simplices form a sheaf of sets
for each `n`. -/
theorem isSheaf_iff_isSheaf_flip (P : TestOpenᵒᵖ ⥤ SSet.{u}) :
    Presheaf.IsSheaf testTopology P ↔
      ∀ n : SimplexCategoryᵒᵖ, Presheaf.IsSheaf testTopology (P.flip.obj n) := by
  refine ⟨fun h n => ?_, fun h => ?_⟩
  · have : PreservesLimitsOfSize.{0, 0} ((evaluation SimplexCategoryᵒᵖ (Type u)).obj n) :=
      ⟨fun {_} _ => inferInstance⟩
    exact Presheaf.isSheaf_comp_of_isSheaf testTopology P
      ((evaluation SimplexCategoryᵒᵖ (Type u)).obj n) h
  refine (Presheaf.isSheaf_iff_isLimit testTopology P).mpr fun U S hS => ⟨?_⟩
  exact evaluationJointlyReflectsLimits _ fun n =>
    ((Presheaf.isSheaf_iff_isLimit testTopology (P.flip.obj n)).mp (h n) S hS).some

/-- The presheaf of simplicial sets of a simplicial sheaf is a sheaf of simplicial sets. -/
theorem isSheaf_sections (X : SimplicialSheaf.{u}) :
    Presheaf.IsSheaf testTopology (sections.obj X) :=
  (isSheaf_iff_isSheaf_flip _).mpr fun n => (X.obj n).property

/-- A sheaf `P` of simplicial sets as a simplicial sheaf. Its simplicial sets of sections are the
simplicial sets `P(U)`. -/
def ofSections (P : TestOpenᵒᵖ ⥤ SSet.{u}) (hP : Presheaf.IsSheaf testTopology P) :
    SimplicialSheaf.{u} where
  obj n := ⟨P.flip.obj n, (isSheaf_iff_isSheaf_flip P).mp hP n⟩
  map θ := ObjectProperty.homMk (P.flip.map θ)
  map_id n := Sheaf.hom_ext (P.flip.map_id n)
  map_comp θ θ' := Sheaf.hom_ext (P.flip.map_comp θ θ')

/-- The simplicial sets of sections of the simplicial sheaf of `P` are the simplicial sets
`P(U)`. -/
theorem sections_ofSections (P : TestOpenᵒᵖ ⥤ SSet.{u}) (hP : Presheaf.IsSheaf testTopology P) :
    sections.obj (ofSections P hP) = P := rfl

/-- A simplicial sheaf is determined by its simplicial sets of sections. -/
theorem ofSections_sections (X : SimplicialSheaf.{u}) :
    ofSections (sections.obj X) (isSheaf_sections X) = X := rfl

/-! ### Stalks -/

/-- The stalk `X_d = p_d^* X` of a simplicial sheaf `X` at the germ point `p_d`, as a functor of
`X`. This is the simplicial set with `(X_d)_n = (X_n)_d`. -/
def stalk (d : ℕ) : SimplicialSheaf.{u} ⥤ SSet.{u} :=
  (Functor.whiskeringRight _ _ _).obj (germPoint.{u} d).sheafFiber

/-- The stalk `P_d` of a presheaf `P` of simplicial sets at the germ point `p_d`, as a functor of
`P`. The `n`-simplices of `P_d` are the stalk of the presheaf of the `n`-simplices of `P`. -/
def presheafStalk (d : ℕ) : (TestOpenᵒᵖ ⥤ SSet.{u}) ⥤ SSet.{u} :=
  flipFunctor _ _ _ ⋙ (Functor.whiskeringRight _ _ _).obj (germPoint.{u} d).presheafFiber

/-- The stalk of a simplicial sheaf is the stalk of the presheaf of its simplicial sets of
sections. -/
theorem sections_comp_presheafStalk (d : ℕ) :
    sections.{u} ⋙ presheafStalk.{u} d = stalk.{u} d := rfl

/-- The functor `X ↦ X_d` preserves finite limits. -/
instance preservesFiniteLimits_stalk (d : ℕ) : PreservesFiniteLimits (stalk.{u} d) :=
  ⟨fun _ _ _ => whiskeringRight_preservesLimitsOfShape _⟩

/-- The functor `X ↦ X_d` preserves all colimits. It is a left adjoint: the right adjoint is the
skyscraper sheaf in each degree. -/
instance preservesColimits_stalk (d : ℕ) : PreservesColimitsOfSize.{v, w} (stalk.{u} d) :=
  ((germPoint.{u} d).skyscraperSheafAdjunction.whiskerRight
    SimplexCategoryᵒᵖ).leftAdjoint_preservesColimits

/-- The functor `P ↦ P_d` preserves finite limits. -/
instance preservesFiniteLimits_presheafStalk (d : ℕ) :
    PreservesFiniteLimits (presheafStalk.{u} d) := by
  have : PreservesFiniteLimits ((Functor.whiskeringRight SimplexCategoryᵒᵖ
      (TestOpenᵒᵖ ⥤ Type u) (Type u)).obj (germPoint.{u} d).presheafFiber) :=
    ⟨fun _ _ _ => whiskeringRight_preservesLimitsOfShape _⟩
  exact comp_preservesFiniteLimits (flipFunctor _ _ _) _

/-- The functor `P ↦ P_d` preserves all colimits. It is a left adjoint: the right adjoint is the
skyscraper presheaf in each degree. -/
instance preservesColimits_presheafStalk (d : ℕ) :
    PreservesColimitsOfSize.{v, w} (presheafStalk.{u} d) :=
  ((Functor.flipping (C := TestOpenᵒᵖ) (D := SimplexCategoryᵒᵖ) (E := Type u)).toAdjunction.comp
    ((germPoint.{u} d).skyscraperPresheafAdjunction.whiskerRight
      SimplexCategoryᵒᵖ)).leftAdjoint_preservesColimits

/-- The stalks at the germ points `p_d`, `d ≥ 0`, jointly reflect isomorphisms of simplicial
sheaves. -/
theorem jointlyReflectIsomorphisms_stalk :
    JointlyReflectIsomorphisms (fun d : ℕ => stalk.{u} d) where
  isIso {X Y} f h := by
    have (n : SimplexCategoryᵒᵖ) : IsIso (f.app n) :=
      (jointlyReflectIsomorphisms_germPoint.{u}.isIso_iff _).mpr
        fun d => NatIso.isIso_app_of_isIso ((stalk.{u} d).map f) n
    exact NatIso.isIso_of_isIso_app f

section Detection

variable {X Y : SimplicialSheaf.{u}} (f : X ⟶ Y)

/-- A morphism of simplicial sheaves is an isomorphism if and only if all maps of the stalks are
isomorphisms of simplicial sets. -/
theorem isIso_iff_stalk : IsIso f ↔ ∀ d : ℕ, IsIso ((stalk d).map f) :=
  jointlyReflectIsomorphisms_stalk.{u}.isIso_iff f

/-- A morphism of simplicial sheaves is a monomorphism if and only if all maps of the stalks are
monomorphisms of simplicial sets. -/
theorem mono_iff_stalk : Mono f ↔ ∀ d : ℕ, Mono ((stalk d).map f) :=
  jointlyReflectIsomorphisms_stalk.{u}.jointlyReflectMonomorphisms.mono_iff f

/-- A morphism of simplicial sheaves is an epimorphism if and only if all maps of the stalks are
epimorphisms of simplicial sets. -/
theorem epi_iff_stalk : Epi f ↔ ∀ d : ℕ, Epi ((stalk d).map f) :=
  jointlyReflectIsomorphisms_stalk.{u}.jointlyReflectEpimorphisms.epi_iff f

end Detection

/-- The stalks of the constant simplicial sheaf of a sheaf `F` are the constant simplicial sets of
the stalks of `F`, naturally in `F`. -/
def constStalkIso (d : ℕ) :
    SimplicialObject.const SmoothSheaf.{u} ⋙ stalk.{u} d ≅
      (germPoint.{u} d).sheafFiber ⋙ SimplicialObject.const (Type u) :=
  NatIso.ofComponents
    (fun F => NatIso.ofComponents (fun _ => Iso.refl ((germPoint.{u} d).sheafFiber.obj F))
      fun _ => by
        refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
        exact (germPoint.{u} d).sheafFiber.map_id F)
    fun _ => NatTrans.ext (funext fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)

/-! ### Germs of simplices -/

section Germs

variable {d : ℕ} (P : TestOpenᵒᵖ ⥤ SSet.{u})

/-- An element `x` of the fibre of the germ point `p_d` at `U` is the germ at `0` of a smooth map
from `ℝ^d` to `U`. The pull-back of simplices of `P` along `x` is a map `P(U) → P_d`. For
`U ⊆ ℝ^d` and the element `fiberPoint U x` at a point `x` of `U` it sends a simplex over `U` to its
germ at `x`. -/
def toStalk {U : TestOpen} (x : (germPoint.{u} d).fiber.obj U) :
    P.obj (op U) ⟶ (presheafStalk d).obj P where
  app n := (germPoint.{u} d).toPresheafFiber U x (P.flip.obj n)
  naturality _ _ θ := ((germPoint.{u} d).toPresheafFiber_naturality (P.flip.map θ) U x).symm

/-- The maps to the stalk are compatible with the restrictions: for a smooth map `f : U → V` the
pull-back of simplices along the image of `x` under `f` is the pull-back along `f` followed by the
pull-back along `x`. -/
@[reassoc]
theorem map_toStalk {U V : TestOpen} (f : U ⟶ V) (x : (germPoint.{u} d).fiber.obj U) :
    P.map f.op ≫ toStalk P x = toStalk P ((germPoint.{u} d).fiber.map f x) :=
  NatTrans.ext (funext fun n => (germPoint.{u} d).toPresheafFiber_w f x (P.flip.obj n))

variable {P} in
/-- The maps `P(U) → P_d` are natural in the presheaf `P`. -/
@[reassoc]
theorem toStalk_naturality {Q : TestOpenᵒᵖ ⥤ SSet.{u}} (φ : P ⟶ Q) {U : TestOpen}
    (x : (germPoint.{u} d).fiber.obj U) :
    toStalk P x ≫ (presheafStalk d).map φ = φ.app (op U) ≫ toStalk Q x :=
  NatTrans.ext (funext fun n =>
    (germPoint.{u} d).toPresheafFiber_naturality (((flipFunctor _ _ _).map φ).app n) U x)

/-- At the point of the one-point space `ℝ^0` the map `P(ℝ^0) → P_0`, which sends a simplex to its
germ, is an isomorphism of simplicial sets. -/
instance isIso_toStalk_origin : IsIso (toStalk (d := 0) P (fiberPoint.{u} point origin)) :=
  have (n : SimplexCategoryᵒᵖ) :
      IsIso ((toStalk (d := 0) P (fiberPoint.{u} point origin)).app n) :=
    (isIso_iff_bijective _).mpr (bijective_germ_origin (P.flip.obj n))
  NatIso.isIso_of_isIso_app _

/-- The stalk of a presheaf `P` of simplicial sets at the germ point `p_0` is the simplicial set
`P(ℝ^0)` over the one-point space, naturally in `P`. -/
def presheafStalkOriginIso :
    (evaluation TestOpenᵒᵖ SSet.{u}).obj (op point) ≅ presheafStalk.{u} 0 :=
  NatIso.ofComponents (fun P => asIso (toStalk (d := 0) P (fiberPoint.{u} point origin)))
    fun φ => (toStalk_naturality φ _).symm

/-- The stalk of a simplicial sheaf `X` at the germ point `p_0` is the simplicial set `X(ℝ^0)` of
the sections over the one-point space, naturally in `X`. -/
def stalkOriginIso :
    sections.{u} ⋙ (evaluation TestOpenᵒᵖ SSet.{u}).obj (op point) ≅ stalk.{u} 0 :=
  Functor.isoWhiskerLeft sections presheafStalkOriginIso

variable {P} in
/-- Two maps from the stalk `P_d` to a simplicial set are equal if they agree on all germs. -/
theorem presheafStalk_hom_ext {T : SSet.{u}} {f g : (presheafStalk d).obj P ⟶ T}
    (h : ∀ (U : TestOpen) (x : (germPoint.{u} d).fiber.obj U), toStalk P x ≫ f = toStalk P x ≫ g) :
    f = g :=
  NatTrans.ext (funext fun n => (germPoint.{u} d).presheafFiber_hom_ext fun U x =>
    NatTrans.congr_app (h U x) n)

variable (d) in
/-- The cocone of the maps `P(D_n) → P_d` over the sequence of simplicial sets
`P(D_0) → P(D_1) → P(D_2) → …`. -/
def stalkCocone : Cocone ((ballSystem d).rightOp ⋙ P) where
  pt := (presheafStalk d).obj P
  ι :=
    { app := fun n => toStalk P (fiberPoint (ball d n) ⟨0, zero_mem_ball d n⟩)
      naturality := fun _ _ h => NatTrans.ext (funext fun k =>
        (germCocone.{u} (P.flip.obj k) d).ι.naturality h) }

variable (d) in
/-- The stalk `P_d` of a presheaf `P` of simplicial sets is the colimit of the sequence of the
simplicial sets `P(D_n)` in the category of simplicial sets. -/
def isColimitStalkCocone : IsColimit (stalkCocone d P) :=
  evaluationJointlyReflectsColimits _ fun n => isColimitGermCocone.{u} (P.flip.obj n) d

/-! ### Functors on the category of simplicial sets and stalks -/

section Comparison

variable {B : Type v} [Category.{w} B]

theorem comp_map_toStalk (G : SSet.{u} ⥤ B) {U V : TestOpen} (f : U ⟶ V)
    (x : (germPoint.{u} d).fiber.obj U) :
    (P ⋙ G).map f.op ≫ G.map (toStalk P x) =
      G.map (toStalk P ((germPoint.{u} d).fiber.map f x)) :=
  (G.map_comp _ _).symm.trans (congrArg G.map (map_toStalk P f x))

variable [HasColimitsOfSize.{u, u} B]

variable (d) in
/-- Let `G` be a functor from simplicial sets to a category with colimits, and let `P` be a presheaf
of simplicial sets. The maps `G(P(U)) → G(P_d)` induce a map from the stalk of the presheaf
`U ↦ G(P(U))` to `G(P_d)`, which is natural in `P`. -/
def fiberComparison (G : SSet.{u} ⥤ B) :
    (Functor.whiskeringRight TestOpenᵒᵖ _ _).obj G ⋙ (germPoint.{u} d).presheafFiber ⟶
      presheafStalk d ⋙ G where
  app P := (germPoint.{u} d).presheafFiberDesc (P := P ⋙ G) (fun _ x => G.map (toStalk P x))
    fun _ _ => comp_map_toStalk P G
  naturality P Q φ := by
    refine (germPoint.{u} d).presheafFiber_hom_ext fun U x => ?_
    refine ((germPoint.{u} d).toPresheafFiber_naturality_assoc (Functor.whiskerRight φ G) U x
      _).trans ?_
    refine (congrArg _ ((germPoint.{u} d).toPresheafFiber_presheafFiberDesc _ _ U x)).trans ?_
    refine Eq.trans ?_ ((germPoint.{u} d).toPresheafFiber_presheafFiberDesc_assoc _ _ U x _).symm
    exact (G.map_comp _ _).symm.trans ((congrArg G.map (toStalk_naturality φ x).symm).trans
      (G.map_comp _ _))

/-- The comparison map sends the germ of a section of `U ↦ G(P(U))` to its image under the map
`G(P(U)) → G(P_d)`. -/
@[reassoc]
theorem toPresheafFiber_fiberComparison (G : SSet.{u} ⥤ B) {U : TestOpen}
    (x : (germPoint.{u} d).fiber.obj U) :
    (germPoint.{u} d).toPresheafFiber U x (P ⋙ G) ≫ (fiberComparison d G).app P =
      G.map (toStalk P x) :=
  (germPoint.{u} d).toPresheafFiber_presheafFiberDesc (P := P ⋙ G)
    (fun _ x => G.map (toStalk P x)) (fun _ _ => comp_map_toStalk P G) U x

/-- The comparison map is natural in the functor `G`. -/
theorem fiberComparison_naturality {G G' : SSet.{u} ⥤ B} (τ : G ⟶ G') :
    (germPoint.{u} d).presheafFiber.map (Functor.whiskerLeft P τ) ≫
        (fiberComparison d G').app P =
      (fiberComparison d G).app P ≫ τ.app ((presheafStalk d).obj P) := by
  refine (germPoint.{u} d).presheafFiber_hom_ext fun U x => ?_
  refine ((germPoint.{u} d).toPresheafFiber_naturality_assoc (Functor.whiskerLeft P τ) U x
    _).trans ?_
  refine (congrArg _ (toPresheafFiber_fiberComparison P G' x)).trans ?_
  refine Eq.trans ?_ (toPresheafFiber_fiberComparison_assoc P G x _).symm
  exact (τ.naturality (toStalk P x)).symm

/-- If `G` preserves colimits of sequences, then the stalk of `U ↦ G(P(U))` is `G(P_d)`. -/
instance isIso_fiberComparison_app (G : SSet.{u} ⥤ B) [PreservesColimitsOfShape ℕ G] :
    IsIso ((fiberComparison d G).app P) := by
  let h₁ := isColimitGermCocone.{u} (P ⋙ G) d
  let h₂ := isColimitOfPreserves G (isColimitStalkCocone d P)
  have h : (fiberComparison d G).app P = (h₁.coconePointUniqueUpToIso h₂).hom :=
    h₁.hom_ext fun n => (toPresheafFiber_fiberComparison P G _).trans
      (h₁.comp_coconePointUniqueUpToIso_hom h₂ n).symm
  rw [h]
  exact (h₁.coconePointUniqueUpToIso h₂).isIso_hom

end Comparison

variable (d) in
/-- Let `G` be a functor from simplicial sets to simplicial sets, and let `P` be a presheaf of
simplicial sets. The maps `G(P(U)) → G(P_d)` induce a map of simplicial sets from the stalk of the
presheaf `U ↦ G(P(U))` to `G(P_d)`, which is natural in `P`. -/
def stalkComparison (G : SSet.{u} ⥤ SSet.{u}) :
    (Functor.whiskeringRight TestOpenᵒᵖ _ _).obj G ⋙ presheafStalk d ⟶ presheafStalk d ⋙ G where
  app P :=
    { app := fun n => (fiberComparison d (G ⋙ (evaluation _ _).obj n)).app P
      naturality := fun _ _ θ => fiberComparison_naturality P
        (Functor.whiskerLeft G ((evaluation SimplexCategoryᵒᵖ (Type u)).map θ)) }
  naturality _ _ φ := NatTrans.ext (funext fun n =>
    (fiberComparison d (G ⋙ (evaluation _ _).obj n)).naturality φ)

/-- The comparison map sends the germ of a simplex of `U ↦ G(P(U))` to its image under the map
`G(P(U)) → G(P_d)`. -/
@[reassoc]
theorem toStalk_stalkComparison (G : SSet.{u} ⥤ SSet.{u}) {U : TestOpen}
    (x : (germPoint.{u} d).fiber.obj U) :
    toStalk (P ⋙ G) x ≫ (stalkComparison d G).app P = G.map (toStalk P x) :=
  NatTrans.ext (funext fun n =>
    toPresheafFiber_fiberComparison P (G ⋙ (evaluation _ _).obj n) x)

/-- The comparison map is natural in the functor `G`. -/
theorem stalkComparison_naturality {G G' : SSet.{u} ⥤ SSet.{u}} (τ : G ⟶ G') :
    (presheafStalk d).map (Functor.whiskerLeft P τ) ≫ (stalkComparison d G').app P =
      (stalkComparison d G).app P ≫ τ.app ((presheafStalk d).obj P) :=
  NatTrans.ext (funext fun n => fiberComparison_naturality P
    (Functor.whiskerRight τ ((evaluation SimplexCategoryᵒᵖ (Type u)).obj n)))

/-- For the identity functor the comparison map is the identity. -/
theorem stalkComparison_id_app : (stalkComparison d (𝟭 SSet.{u})).app P = 𝟙 _ :=
  presheafStalk_hom_ext fun _ x =>
    (toStalk_stalkComparison P (𝟭 SSet.{u}) x).trans (Category.comp_id _).symm

/-- The comparison map for a composition `G' ∘ G` is the comparison map for `G'` and the presheaf
`U ↦ G(P(U))` followed by the image of the comparison map for `G` under `G'`. -/
theorem stalkComparison_comp_app (G G' : SSet.{u} ⥤ SSet.{u}) :
    (stalkComparison d (G ⋙ G')).app P =
      (stalkComparison d G').app (P ⋙ G) ≫ G'.map ((stalkComparison d G).app P) := by
  refine presheafStalk_hom_ext fun U x => (toStalk_stalkComparison P (G ⋙ G') x).trans ?_
  refine Eq.trans ?_ (toStalk_stalkComparison_assoc (P ⋙ G) G' x _).symm
  exact (congrArg G'.map (toStalk_stalkComparison P G x).symm).trans (G'.map_comp _ _)

/-- If the functor `G` preserves colimits of sequences, then the stalk of `U ↦ G(P(U))` is
`G(P_d)`. -/
instance isIso_stalkComparison_app (G : SSet.{u} ⥤ SSet.{u}) [PreservesColimitsOfShape ℕ G] :
    IsIso ((stalkComparison d G).app P) :=
  have (n : SimplexCategoryᵒᵖ) : IsIso (((stalkComparison d G).app P).app n) :=
    isIso_fiberComparison_app P (G ⋙ (evaluation _ _).obj n)
  NatIso.isIso_of_isIso_app _

end Germs

end SimplicialSheaf

end GlobalResolutions
