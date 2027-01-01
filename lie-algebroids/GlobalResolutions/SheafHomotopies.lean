module

public import GlobalResolutions.SheafCotensors
public import GlobalResolutions.SimplicialSheaves
public import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
public import Mathlib.CategoryTheory.Monoidal.Closed.Braided

/-!
# Homotopies of simplicial sheaves and their stalks

Let `f`, `g : X → Y` be morphisms of simplicial sheaves on the site of Euclidean open sets. A
*natural homotopy* from `f` to `g` consists of simplicial homotopies `X(U) × Δ[1] → Y(U)` from `f`
to `g` on the sections over `U`, for all open sets `U`, which are natural in `U`. We show that it
gives a simplicial homotopy `X_d × Δ[1] → Y_d` between the maps of the stalks at each germ point
`p_d`. So if `f : X → Y` has an inverse up to natural homotopies, then all maps of stalks
`X_d → Y_d` are simplicial homotopy equivalences.

The notion makes sense for presheaves of simplicial sets, and the results on stalks hold in this
generality. The homotopies of simplicial presheaves over a manifold `M` in
`SimplicialPresheaf.RelativeHomotopy` are natural homotopies with further properties. So the results
apply to them.

The natural homotopies from `f` to `g` are also the same as the morphisms `X → Y^{Δ[1]}` to the path
object of `Y` with the end points `f` and `g`.

## Main definitions

* `SimplicialSheaf.PresheafHomotopy`: natural homotopies between maps of presheaves of simplicial
  sets.
* `SimplicialSheaf.NaturalHomotopy`: natural homotopies between morphisms of simplicial sheaves.
* `SimplicialSheaf.PresheafHomotopy.stalk`, `SimplicialSheaf.NaturalHomotopy.stalk`: the simplicial
  homotopy between the maps of stalks.
* `SimplicialPresheaf.RelativeHomotopy.toPresheafHomotopy`: the natural homotopy of a relative
  homotopy of simplicial presheaves over `M`.
* `SimplicialPresheaf.IsSheaf.simplicialSheafMap`: the morphism of simplicial sheaves of a morphism
  of simplicial presheaves over `M` with the sheaf condition.

## Main results

* `SimplicialSheaf.PresheafHomotopy.stalk_h_app_toStalk`: the formula `H_d(σ_x, τ) = H(σ, τ)_x` for
  the homotopy on the stalks, where `σ_x` is the germ of the simplex `σ` at `x`.
* `SimplicialSheaf.nonempty_homotopy_stalk`, `SimplicialSheaf.exists_homotopyInverse_stalk`: an
  inverse `g` of `f` up to natural homotopies gives simplicial homotopy equivalences on all stalks,
  and `g_d` is an inverse of `f_d` up to homotopy.
* `SimplicialPresheaf.nonempty_homotopy_stalk`, `SimplicialPresheaf.exists_homotopyInverse_stalk`:
  the same for simplicial presheaves over `M`.
* `SimplicialSheaf.pathEquiv`: natural homotopies and morphisms to the path object.
-/

@[expose] public section

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory
open scoped Simplicial

noncomputable section

namespace GlobalResolutions

open Kernel.Bar Kernel.Bar.TestOpen

universe u

namespace SimplicialSheaf

/-! ### Natural homotopies -/

/-- The inclusion `Z → Z × Δ[1]` at the vertex `0` of `Δ[1]`, naturally in the simplicial set `Z`.
-/
def cylinderZero : 𝟭 SSet.{u} ⟶ tensorRight Δ[1] where
  app _ := SSet.ι₀
  naturality _ _ f := (SSet.ι₀_comp f).symm

/-- The inclusion `Z → Z × Δ[1]` at the vertex `1` of `Δ[1]`, naturally in the simplicial set `Z`.
-/
def cylinderOne : 𝟭 SSet.{u} ⟶ tensorRight Δ[1] where
  app _ := SSet.ι₁
  naturality _ _ f := (SSet.ι₁_comp f).symm

/-- A natural homotopy from `φ` to `ψ`, for two maps `φ`, `ψ : P → Q` of presheaves of simplicial
sets on the category of Euclidean open sets. It consists of simplicial homotopies
`P(U) × Δ[1] → Q(U)` for all open sets `U`, which are natural in `U`. -/
structure PresheafHomotopy {P Q : TestOpenᵒᵖ ⥤ SSet.{u}} (φ ψ : P ⟶ Q) where
  /-- The homotopy `H : P(U) × Δ[1] → Q(U)` with `H(-, 0) = φ` and `H(-, 1) = ψ`, for each `U`. -/
  homotopy : ∀ U : TestOpen, SSet.Homotopy (φ.app (op U)) (ψ.app (op U))
  /-- The homotopies are natural in `U`: `H(f^* σ, τ) = f^* H(σ, τ)` for each smooth map
  `f : U' → U`. -/
  natural : ∀ {U U' : TestOpen} (f : U' ⟶ U) {n : ℕ} (σ : (P.obj (op U)) _⦋n⦌) (τ : Δ[1] _⦋n⦌),
    (homotopy U').h.app _ ((P.map f.op).app _ σ, τ) =
      (Q.map f.op).app _ ((homotopy U).h.app _ (σ, τ))

namespace PresheafHomotopy

variable {P Q : TestOpenᵒᵖ ⥤ SSet.{u}} {φ ψ : P ⟶ Q} (H : PresheafHomotopy φ ψ)

/-- A natural homotopy as a single map of presheaves of simplicial sets on the presheaf
`U ↦ P(U) × Δ[1]`. -/
def hom : P ⋙ tensorRight Δ[1] ⟶ Q where
  app U := (H.homotopy U.unop).h
  naturality _ _ f := NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun z =>
    H.natural (n := n.unop.len) f.unop z.1 z.2)

theorem whiskerLeft_cylinderZero_hom : Functor.whiskerLeft P cylinderZero ≫ H.hom = φ :=
  NatTrans.ext (funext fun U => (H.homotopy U.unop).h₀)

theorem whiskerLeft_cylinderOne_hom : Functor.whiskerLeft P cylinderOne ≫ H.hom = ψ :=
  NatTrans.ext (funext fun U => (H.homotopy U.unop).h₁)

/-- A map of presheaves of simplicial sets on the presheaf `U ↦ P(U) × Δ[1]` with the restrictions
`φ` and `ψ` to the two ends gives a natural homotopy from `φ` to `ψ`. -/
def ofHom (h : P ⋙ tensorRight Δ[1] ⟶ Q) (h₀ : Functor.whiskerLeft P cylinderZero ≫ h = φ)
    (h₁ : Functor.whiskerLeft P cylinderOne ≫ h = ψ) : PresheafHomotopy φ ψ where
  homotopy U :=
    { h := h.app (op U)
      h₀ := NatTrans.congr_app h₀ (op U)
      h₁ := NatTrans.congr_app h₁ (op U)
      rel := by
        refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun z => ?_
        exact False.elim z.1.2 }
  natural {U U'} f n σ τ := congrArg (fun k : P.obj (op U) ⊗ Δ[1] ⟶ Q.obj (op U') =>
    k.app (op ⦋n⦌) (σ, τ)) (h.naturality f.op)

/-- The natural homotopies from `φ` to `ψ` are the same as the maps of presheaves of simplicial sets
on `U ↦ P(U) × Δ[1]` with the restrictions `φ` and `ψ` to the two ends. -/
def homEquiv : PresheafHomotopy φ ψ ≃ {h : P ⋙ tensorRight Δ[1] ⟶ Q //
    Functor.whiskerLeft P cylinderZero ≫ h = φ ∧ Functor.whiskerLeft P cylinderOne ≫ h = ψ} where
  toFun H := ⟨H.hom, H.whiskerLeft_cylinderZero_hom, H.whiskerLeft_cylinderOne_hom⟩
  invFun h := ofHom h.1 h.2.1 h.2.2
  left_inv _ := rfl
  right_inv _ := rfl

/-! ### The homotopy on the stalks -/

/-- The map `P_d × Δ[1] → Q_d` of a natural homotopy. The left hand side is the stalk of the
presheaf `U ↦ P(U) × Δ[1]`, because the product with `Δ[1]` preserves colimits. -/
def stalkHom (d : ℕ) : (presheafStalk d).obj P ⊗ Δ[1] ⟶ (presheafStalk d).obj Q :=
  inv ((stalkComparison d (tensorRight Δ[1])).app P) ≫ (presheafStalk d).map H.hom

theorem app_comp_stalkHom (d : ℕ) (e : 𝟭 SSet.{u} ⟶ tensorRight Δ[1]) :
    e.app ((presheafStalk d).obj P) ≫ H.stalkHom d =
      (presheafStalk d).map (Functor.whiskerLeft P e ≫ H.hom) := by
  have h : (presheafStalk d).map (Functor.whiskerLeft P e) ≫
      (stalkComparison d (tensorRight Δ[1])).app P = e.app ((presheafStalk d).obj P) := by
    refine (stalkComparison_naturality P e).trans ?_
    rw [stalkComparison_id_app]
    exact Category.id_comp _
  rw [← h, (presheafStalk d).map_comp]
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  exact IsIso.hom_inv_id_assoc ((stalkComparison d (tensorRight Δ[1])).app P) _

/-- A natural homotopy from `φ` to `ψ` gives a simplicial homotopy `P_d × Δ[1] → Q_d` from `φ_d` to
`ψ_d` on the stalks at the germ point `p_d`. -/
def stalk (d : ℕ) : SSet.Homotopy ((presheafStalk d).map φ) ((presheafStalk d).map ψ) where
  h := H.stalkHom d
  h₀ := (H.app_comp_stalkHom d cylinderZero).trans
    (congrArg (presheafStalk d).map H.whiskerLeft_cylinderZero_hom)
  h₁ := (H.app_comp_stalkHom d cylinderOne).trans
    (congrArg (presheafStalk d).map H.whiskerLeft_cylinderOne_hom)
  rel := by
    refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun z => ?_
    exact False.elim z.1.2

variable {d : ℕ} {U : TestOpen} (x : (germPoint.{u} d).fiber.obj U)

/-- The homotopy on the stalks is induced by the homotopies on the sections. -/
theorem whiskerRight_toStalk_stalk_h :
    toStalk P x ▷ Δ[1] ≫ (H.stalk d).h = (H.homotopy U).h ≫ toStalk Q x := by
  have h := toStalk_stalkComparison P (tensorRight Δ[1]) x
  refine (congrArg (· ≫ H.stalkHom d) h.symm).trans ((Category.assoc _ _ _).trans ?_)
  refine (congrArg (_ ≫ ·) (IsIso.hom_inv_id_assoc
    ((stalkComparison d (tensorRight Δ[1])).app P) _)).trans ?_
  exact toStalk_naturality H.hom x

/-- The formula for the homotopy on the stalks: `H_d(σ_x, τ) = H(σ, τ)_x`, where `σ_x` is the germ
at `x` of a simplex `σ` of `P(U)`. -/
theorem stalk_h_app_toStalk {n : ℕ} (σ : (P.obj (op U)) _⦋n⦌) (τ : Δ[1] _⦋n⦌) :
    (H.stalk d).h.app _ ((toStalk P x).app _ σ, τ) =
      (toStalk Q x).app _ ((H.homotopy U).h.app _ (σ, τ)) :=
  congrArg (fun k : P.obj (op U) ⊗ Δ[1] ⟶ (presheafStalk d).obj Q => k.app (op ⦋n⦌) (σ, τ))
    (H.whiskerRight_toStalk_stalk_h x)

/-- Let `φ : P → Q` and `ψ : Q → P` be maps of presheaves of simplicial sets with natural homotopies
from both compositions to the identities. Then the map `φ_d : P_d → Q_d` of the stalks at each germ
point `p_d` is a simplicial homotopy equivalence with the inverse `ψ_d`. -/
theorem nonempty_homotopy_stalk {φ : P ⟶ Q} {ψ : Q ⟶ P} (H : PresheafHomotopy (φ ≫ ψ) (𝟙 P))
    (H' : PresheafHomotopy (ψ ≫ φ) (𝟙 Q)) (d : ℕ) :
    Nonempty (SSet.Homotopy ((presheafStalk d).map φ ≫ (presheafStalk d).map ψ) (𝟙 _)) ∧
      Nonempty (SSet.Homotopy ((presheafStalk d).map ψ ≫ (presheafStalk d).map φ) (𝟙 _)) := by
  rw [← (presheafStalk d).map_comp, ← (presheafStalk d).map_comp, ← (presheafStalk d).map_id,
    ← (presheafStalk d).map_id]
  exact ⟨⟨H.stalk d⟩, ⟨H'.stalk d⟩⟩

end PresheafHomotopy

/-! ### Morphisms of simplicial sheaves -/

section Sheaves

variable {X Y : SimplicialSheaf.{u}} {f g : X ⟶ Y}

/-- A natural homotopy from `f` to `g`, for two morphisms `f`, `g : X → Y` of simplicial sheaves. It
consists of simplicial homotopies `X(U) × Δ[1] → Y(U)` for all open sets `U`, which are natural in
`U`. -/
abbrev NaturalHomotopy (f g : X ⟶ Y) := PresheafHomotopy (sections.map f) (sections.map g)

/-- A natural homotopy from `f` to `g` gives a simplicial homotopy `X_d × Δ[1] → Y_d` from `f_d` to
`g_d` on the stalks at the germ point `p_d`. -/
def NaturalHomotopy.stalk (H : NaturalHomotopy f g) (d : ℕ) :
    SSet.Homotopy ((stalk d).map f) ((stalk d).map g) :=
  PresheafHomotopy.stalk H d

/-- Let `f : X → Y` and `g : Y → X` be morphisms of simplicial sheaves with natural homotopies from
`g ∘ f` and from `f ∘ g` to the identities. Then for each `d ≥ 0` the map `f_d : X_d → Y_d` of the
stalks is a simplicial homotopy equivalence with the inverse `g_d`. -/
theorem nonempty_homotopy_stalk {f : X ⟶ Y} {g : Y ⟶ X} (H : NaturalHomotopy (f ≫ g) (𝟙 X))
    (H' : NaturalHomotopy (g ≫ f) (𝟙 Y)) (d : ℕ) :
    Nonempty (SSet.Homotopy ((stalk d).map f ≫ (stalk d).map g) (𝟙 _)) ∧
      Nonempty (SSet.Homotopy ((stalk d).map g ≫ (stalk d).map f) (𝟙 _)) :=
  PresheafHomotopy.nonempty_homotopy_stalk (φ := sections.map f) (ψ := sections.map g) H H' d

/-- Let `f : X → Y` be a morphism of simplicial sheaves. If there is a morphism `g : Y → X` with
natural homotopies from `g ∘ f` and from `f ∘ g` to the identities, then for each `d ≥ 0` the map
`f_d : X_d → Y_d` of the stalks is a simplicial homotopy equivalence. By
`SimplicialSheaf.nonempty_homotopy_stalk` the map `g_d` is an inverse up to homotopy. -/
theorem exists_homotopyInverse_stalk {f : X ⟶ Y} (h : ∃ g : Y ⟶ X,
    Nonempty (NaturalHomotopy (f ≫ g) (𝟙 X)) ∧ Nonempty (NaturalHomotopy (g ≫ f) (𝟙 Y)))
    (d : ℕ) : ∃ g' : (stalk d).obj Y ⟶ (stalk d).obj X,
      Nonempty (SSet.Homotopy ((stalk d).map f ≫ g') (𝟙 _)) ∧
        Nonempty (SSet.Homotopy (g' ≫ (stalk d).map f) (𝟙 _)) := by
  obtain ⟨g, ⟨H⟩, ⟨H'⟩⟩ := h
  exact ⟨(stalk d).map g, nonempty_homotopy_stalk H H' d⟩

/-! ### Homotopies and paths -/

/-- The composition of a morphism `h : X → Y^K` with the evaluation at a vertex `k` of `K`, on the
sections over `U`. It is the restriction to `{k} × X(U)` of the map `K × X(U) → Y(U)` which belongs
to `h`. -/
theorem sections_map_comp_cotensorEval {K : SSet.{u}} (k : K _⦋0⦌)
    (h : X ⟶ (cotensor.obj (op K)).obj Y) (U : TestOpenᵒᵖ) :
    (sections.map (h ≫ (cotensorEval k).app Y)).app U =
      lift (SSet.const k) (𝟙 _) ≫ (cotensorHomEquiv K X Y h).app U := by
  have e : (sections.map h).app U ≫ lift (SSet.const k) (𝟙 _) =
      lift (SSet.const k) (𝟙 _) ≫ K ◁ (sections.map h).app U := by
    ext1 <;> simp
  refine Eq.trans ?_ (congrArg (lift (SSet.const k) (𝟙 _) ≫ ·)
    ((cotensorHomEquiv_app h U).trans (MonoidalClosed.uncurry_eq _))).symm
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (ihom.ev K).app _) e).trans
    (Category.assoc _ _ _))

/-- The morphisms `X → Y^{Δ[1]}` of simplicial sheaves are the same as the families of maps
`X(U) × Δ[1] → Y(U)` which are natural in `U`. -/
def cylinderHomEquiv (X Y : SimplicialSheaf.{u}) : (X ⟶ (cotensor.obj (op Δ[1])).obj Y) ≃
    (sections.obj X ⋙ tensorRight Δ[1] ⟶ sections.obj Y) :=
  (cotensorHomEquiv Δ[1] X Y).trans (Functor.isoWhiskerLeft (sections.obj X)
    (BraidedCategory.tensorLeftIsoTensorRight Δ[1])).homFromEquiv

theorem cylinderHomEquiv_app (h : X ⟶ (cotensor.obj (op Δ[1])).obj Y) (U : TestOpenᵒᵖ) :
    (cylinderHomEquiv X Y h).app U =
      (β_ Δ[1] ((sections.obj X).obj U)).inv ≫ (cotensorHomEquiv Δ[1] X Y h).app U := rfl

private theorem ι₀_braiding_inv (Z : SSet.{u}) : SSet.ι₀ ≫ (β_ Δ[1] Z).inv =
    lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 Z) := rfl

private theorem ι₁_braiding_inv (Z : SSet.{u}) : SSet.ι₁ ≫ (β_ Δ[1] Z).inv =
    lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) (𝟙 Z) := rfl

theorem whiskerLeft_cylinderZero_cylinderHomEquiv (h : X ⟶ (cotensor.obj (op Δ[1])).obj Y) :
    Functor.whiskerLeft (sections.obj X) cylinderZero ≫ cylinderHomEquiv X Y h =
      sections.map (h ≫ (cotensorEval (SSet.stdSimplex.obj₀Equiv.symm 0)).app Y) :=
  NatTrans.ext (funext fun U => (congrArg (SSet.ι₀ ≫ ·) (cylinderHomEquiv_app h U)).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (cotensorHomEquiv Δ[1] X Y h).app U)
      (ι₀_braiding_inv ((sections.obj X).obj U))).trans
        (sections_map_comp_cotensorEval _ h U).symm)))

theorem whiskerLeft_cylinderOne_cylinderHomEquiv (h : X ⟶ (cotensor.obj (op Δ[1])).obj Y) :
    Functor.whiskerLeft (sections.obj X) cylinderOne ≫ cylinderHomEquiv X Y h =
      sections.map (h ≫ (cotensorEval (SSet.stdSimplex.obj₀Equiv.symm 1)).app Y) :=
  NatTrans.ext (funext fun U => (congrArg (SSet.ι₁ ≫ ·) (cylinderHomEquiv_app h U)).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (cotensorHomEquiv Δ[1] X Y h).app U)
      (ι₁_braiding_inv ((sections.obj X).obj U))).trans
        (sections_map_comp_cotensorEval _ h U).symm)))

/-- The natural homotopies from `f` to `g` are the same as the morphisms from `X` to the path object
`Y^{Δ[1]}` whose compositions with the evaluations at the vertices `0` and `1` are `f` and `g`. -/
def pathEquiv : {h : X ⟶ (cotensor.obj (op Δ[1])).obj Y //
    h ≫ (cotensorEval (SSet.stdSimplex.obj₀Equiv.symm 0)).app Y = f ∧
      h ≫ (cotensorEval (SSet.stdSimplex.obj₀Equiv.symm 1)).app Y = g} ≃ NaturalHomotopy f g :=
  ((cylinderHomEquiv X Y).subtypeEquiv fun h => by
    rw [whiskerLeft_cylinderZero_cylinderHomEquiv, whiskerLeft_cylinderOne_cylinderHomEquiv,
      sections.map_injective.eq_iff, sections.map_injective.eq_iff]).trans
    PresheafHomotopy.homEquiv.symm

end Sheaves

end SimplicialSheaf

/-! ### Simplicial presheaves over a manifold -/

namespace SimplicialPresheaf

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {S T R : SimplicialPresheaf.{u} I M}

/-- A relative homotopy between morphisms of simplicial presheaves over `M` is a natural homotopy
between the maps of presheaves of simplicial sets. -/
def RelativeHomotopy.toPresheafHomotopy {f g : S ⟶ T} (h : RelativeHomotopy f g) :
    SimplicialSheaf.PresheafHomotopy (Hom.toNatTrans f) (Hom.toNatTrans g) where
  homotopy := h.homotopy
  natural := h.natural

/-- The simplicial sets of sections of the simplicial sheaf which belongs to a simplicial presheaf
`S` over `M` with the sheaf condition are the simplicial sets `S(U)`. -/
theorem IsSheaf.sections_simplicialSheaf (hS : S.IsSheaf) :
    SimplicialSheaf.sections.obj hS.simplicialSheaf = S.toFunctor := rfl

/-- The morphism of simplicial sheaves which belongs to a morphism of simplicial presheaves over `M`
with the sheaf condition. -/
def IsSheaf.simplicialSheafMap (hS : S.IsSheaf) (hT : T.IsSheaf) (f : S ⟶ T) :
    hS.simplicialSheaf ⟶ hT.simplicialSheaf :=
  SimplicialSheaf.homOfSections (Hom.toNatTrans f)

theorem IsSheaf.simplicialSheafMap_id (hS : S.IsSheaf) :
    hS.simplicialSheafMap hS (𝟙 S) = 𝟙 hS.simplicialSheaf := rfl

theorem IsSheaf.simplicialSheafMap_comp (hS : S.IsSheaf) (hT : T.IsSheaf) (hR : R.IsSheaf)
    (f : S ⟶ T) (g : T ⟶ R) : hS.simplicialSheafMap hR (f ≫ g) =
      hS.simplicialSheafMap hT f ≫ hT.simplicialSheafMap hR g := rfl

/-- A relative homotopy between morphisms of simplicial presheaves over `M` with the sheaf condition
is a natural homotopy between the morphisms of simplicial sheaves. -/
def RelativeHomotopy.toNaturalHomotopy (hS : S.IsSheaf) (hT : T.IsSheaf) {f g : S ⟶ T}
    (h : RelativeHomotopy f g) : SimplicialSheaf.NaturalHomotopy (hS.simplicialSheafMap hT f)
      (hS.simplicialSheafMap hT g) :=
  h.toPresheafHomotopy

/-- Let `f : S → T` and `g : T → S` be morphisms of simplicial presheaves over `M` with the sheaf
condition, with relative homotopies from both compositions to the identities. Then for each `d ≥ 0`
the map `f_d : S_d → T_d` of the stalks at the germ point `p_d` is a simplicial homotopy equivalence
with the inverse `g_d`. -/
theorem nonempty_homotopy_stalk (hS : S.IsSheaf) (hT : T.IsSheaf) {f : S ⟶ T} {g : T ⟶ S}
    (h : RelativeHomotopy (f ≫ g) (𝟙 S)) (h' : RelativeHomotopy (g ≫ f) (𝟙 T)) (d : ℕ) :
    Nonempty (SSet.Homotopy ((SimplicialSheaf.stalk d).map (hS.simplicialSheafMap hT f) ≫
        (SimplicialSheaf.stalk d).map (hT.simplicialSheafMap hS g)) (𝟙 _)) ∧
      Nonempty (SSet.Homotopy ((SimplicialSheaf.stalk d).map (hT.simplicialSheafMap hS g) ≫
        (SimplicialSheaf.stalk d).map (hS.simplicialSheafMap hT f)) (𝟙 _)) :=
  SimplicialSheaf.nonempty_homotopy_stalk (h.toNaturalHomotopy hS hS) (h'.toNaturalHomotopy hT hT) d

/-- Let `f : S → T` and `g : T → S` be morphisms of simplicial presheaves over `M` with the sheaf
condition, with relative homotopies from both compositions to the identities. Then for each `d ≥ 0`
the map `f_d : S_d → T_d` of the stalks at the germ point `p_d` is a simplicial homotopy
equivalence. By `SimplicialPresheaf.nonempty_homotopy_stalk` the map `g_d` is an inverse up to
homotopy. -/
theorem exists_homotopyInverse_stalk (hS : S.IsSheaf) (hT : T.IsSheaf) {f : S ⟶ T} {g : T ⟶ S}
    (h : RelativeHomotopy (f ≫ g) (𝟙 S)) (h' : RelativeHomotopy (g ≫ f) (𝟙 T)) (d : ℕ) :
    ∃ g' : (SimplicialSheaf.stalk d).obj hT.simplicialSheaf ⟶
        (SimplicialSheaf.stalk d).obj hS.simplicialSheaf,
      Nonempty (SSet.Homotopy ((SimplicialSheaf.stalk d).map (hS.simplicialSheafMap hT f) ≫ g')
        (𝟙 _)) ∧
      Nonempty (SSet.Homotopy (g' ≫ (SimplicialSheaf.stalk d).map (hS.simplicialSheafMap hT f))
        (𝟙 _)) :=
  ⟨_, nonempty_homotopy_stalk hS hT h h' d⟩

end SimplicialPresheaf

end GlobalResolutions
