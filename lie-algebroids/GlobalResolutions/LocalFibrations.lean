module

public import GlobalResolutions.LocalHornFillers
public import GlobalResolutions.MatchingObjects
public import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex

/-!
# Locally Kan simplicial sheaves and local fibrations

A simplicial sheaf `X` on the site of Euclidean open sets is *locally Kan* if all its stalks `X_d`
are Kan complexes. A morphism of simplicial sheaves is a *local fibration* if all its maps of stalks
are Kan fibrations. In this file we describe these notions by horn maps and by local fillers of
horns.

Let `i : K → L` be a map of finite simplicial sets and let `f : X → Y` be a morphism of simplicial
sheaves. The following statements are equivalent:

* each map of stalks `X_d → Y_d` has the right lifting property with respect to `i`;
* the morphism of sheaves of sets `M_L X → M_K X ×_{M_K Y} M_L Y` is an epimorphism;
* local lifts exist: for each commutative square with `K → X(U)` and `L → Y(U)` and for each point
  `x` of `U` there is an open neighborhood `W` of `x` in `U` such that the square over `W` has a
  diagonal `L → X(W)`.

If `i` is the inclusion of a horn `Λ[n, k]` into `Δ[n]`, then `M_{Δ[n]} X` is the sheaf `X_n`. So
`f` is a local fibration if and only if the relative horn maps

`X_n → M_{Λ[n, k]} X ×_{M_{Λ[n, k]} Y} Y_n`, `n ≥ 1`,

are epimorphisms, and `X` is locally Kan if and only if the horn maps `X_n → M_{Λ[n, k]} X`,
`n ≥ 1`, are epimorphisms. The horns are written as `Λ[n + 1, k]` with `n ≥ 0`.

## Main definitions

* `SimplicialSheaf.IsLocallyKan`, `SimplicialSheaf.IsLocalFibration`: locally Kan simplicial sheaves
  and local fibrations.
* `SimplicialSheaf.relativeMatchingMap`: the morphism `M_L X → M_K X ×_{M_K Y} M_L Y`.
* `SimplicialSheaf.HasLocalLifts`: the existence of local lifts.
* `SimplicialSheaf.hornMap`, `SimplicialSheaf.relativeHornMap`: the absolute and relative horn maps.

## Main results

* `SimplicialSheaf.local_lifting_tfae`: the three equivalent statements above.
* `SimplicialSheaf.isLocalFibration_iff_epi_relativeHornMap`,
  `SimplicialSheaf.isLocalFibration_iff_hasLocalLifts`: the characterizations of local fibrations.
* `SimplicialSheaf.isLocallyKan_iff_epi_hornMap`,
  `SimplicialSheaf.isLocallyKan_iff_exists_local_filler`: the characterizations of locally Kan
  simplicial sheaves.
* `SimplicialSheaf.isLocalFibration_of_sections`, `SimplicialSheaf.isLocallyKan_of_sections`: Kan
  fibrations on sections give local fibrations, and Kan complexes of sections give a locally Kan
  simplicial sheaf.
* `SimplicialSheaf.isLocalFibration_iff_sections`: the comparison with the local fibrations of
  simplicial presheaves in `GlobalResolutions.LocalHornFillers`.
-/

@[expose] public section

open CategoryTheory Limits Opposite Set HomotopicalAlgebra
open scoped Simplicial SSet.modelCategoryQuillen

noncomputable section

namespace GlobalResolutions.SimplicialSheaf

open Kernel.Bar Kernel.Bar.TestOpen

universe u

/-! ### Kan complexes and Kan fibrations -/

/-- A simplicial set is a Kan complex if and only if each horn in it has a filler. -/
theorem kanComplex_iff_exists_extension {S : SSet.{u}} :
    SSet.KanComplex S ↔ ∀ (n : ℕ) (k : Fin (n + 2)) (a : (Λ[n + 1, k] : SSet.{u}) ⟶ S),
      ∃ b : Δ[n + 1] ⟶ S, Λ[n + 1, k].ι ≫ b = a := by
  refine ⟨fun _ n k a => (SSet.KanComplex.hornFilling a).imp fun _ h => h.symm, fun h => ?_⟩
  refine (isFibrant_iff _).2 ⟨?_⟩
  rw [SSet.modelCategoryQuillen.fibrations_eq]
  intro _ _ _ hi
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hi
  obtain ⟨n, ⟨k⟩⟩ := hi
  refine ⟨fun {a _} _ => ?_⟩
  obtain ⟨b, hb⟩ := h n k a
  exact ⟨⟨⟨b, hb, Subsingleton.elim _ _⟩⟩⟩

/-- A map of simplicial sets is a Kan fibration if and only if it has the right lifting property
with respect to the inclusions of the horns. -/
theorem fibration_iff_hasLiftingProperty {S T : SSet.{u}} (p : S ⟶ T) :
    Fibration p ↔ ∀ (n : ℕ) (k : Fin (n + 2)), HasLiftingProperty Λ[n + 1, k].ι p := by
  refine ⟨fun _ n k => inferInstance, fun h => ?_⟩
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro _ _ _ hi
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hi
  obtain ⟨n, ⟨k⟩⟩ := hi
  exact h n k

/-! ### Local lifting -/

/-- A map to a fibre product of sets is surjective if and only if each pair of compatible elements
of the two factors comes from an element of the source. -/
private theorem surjective_iff_of_isPullback {W P A B C : Type u} {p : P ⟶ A} {q : P ⟶ B}
    {f : A ⟶ C} {g : B ⟶ C} (h : IsPullback p q f g) (π : W ⟶ P) :
    Function.Surjective π ↔ ∀ a b, f a = g b → ∃ w, p (π w) = a ∧ q (π w) = b := by
  constructor
  · intro hπ a b e
    obtain ⟨z, rfl, rfl⟩ := Types.exists_of_isPullback h a b e
    obtain ⟨w, rfl⟩ := hπ z
    exact ⟨w, rfl, rfl⟩
  · intro hπ z
    obtain ⟨w, h₁, h₂⟩ := hπ (p z) (q z) (ConcreteCategory.congr_hom h.w z)
    exact ⟨w, Types.ext_of_isPullback h h₁ h₂⟩

section Lifting

variable {K L : SSet.{u}} (i : K ⟶ L) {X Y : SimplicialSheaf.{u}} (f : X ⟶ Y)

/-- For a map `i : K → L` of simplicial sets and a morphism `f : X → Y` of simplicial sheaves this
is the morphism of sheaves of sets `M_L X → M_K X ×_{M_K Y} M_L Y`. It sends a map `L → X(U)` to its
restriction along `i` and its composition with `f`. -/
def relativeMatchingMap :
    (matching.obj (op L)).obj X ⟶
      pullback ((matching.obj (op K)).map f) ((matching.map i.op).app Y) :=
  pullback.lift ((matching.map i.op).app X) ((matching.obj (op L)).map f)
    ((matching.map i.op).naturality f).symm

theorem relativeMatchingMap_fst :
    relativeMatchingMap i f ≫ pullback.fst _ _ = (matching.map i.op).app X :=
  pullback.lift_fst _ _ _

theorem relativeMatchingMap_snd :
    relativeMatchingMap i f ≫ pullback.snd _ _ = (matching.obj (op L)).map f :=
  pullback.lift_snd _ _ _

/-- Local lifts exist for a map `i : K → L` of simplicial sets and a morphism `f : X → Y` of
simplicial sheaves, if for each open set `U`, for each commutative square given by `a : K → X(U)`
and `b : L → Y(U)`, and for each point `x` of `U` there are an open neighborhood `W` of `x` in `U`
and a map `c : L → X(W)` such that both triangles over `W` commute. -/
def HasLocalLifts : Prop :=
  ∀ (U : TestOpen) (a : K ⟶ (sections.obj X).obj (op U)) (b : L ⟶ (sections.obj Y).obj (op U)),
    a ≫ (sections.map f).app (op U) = i ≫ b → ∀ x ∈ U.domain,
      ∃ (W : Set (Fin U.dim → ℝ)) (ho : IsOpen W) (h : W ⊆ U.domain)
        (c : L ⟶ (sections.obj X).obj (op ⟨U.dim, W, ho⟩)), x ∈ W ∧
          i ≫ c = a ≫ (sections.obj X).map (inclusion U.isOpen ho h).op ∧
          c ≫ (sections.map f).app (op ⟨U.dim, W, ho⟩) =
            b ≫ (sections.obj Y).map (inclusion U.isOpen ho h).op

/-- The morphism of sheaves `M_L X → M_K X ×_{M_K Y} M_L Y` is an epimorphism if and only if local
lifts exist. This holds for all simplicial sets `K` and `L`. -/
theorem epi_relativeMatchingMap_iff_hasLocalLifts :
    Epi (relativeMatchingMap i f) ↔ HasLocalLifts i f := by
  let p := pullback.fst ((matching.obj (op K)).map f) ((matching.map i.op).app Y)
  let q := pullback.snd ((matching.obj (op K)).map f) ((matching.map i.op).app Y)
  have hp (U : TestOpen) := (IsPullback.of_hasPullback ((matching.obj (op K)).map f)
    ((matching.map i.op).app Y)).map
      (sheafToPresheaf testTopology (Type u) ⋙ (evaluation _ _).obj (op U))
  have h₁ (U : TestOpen) (t : L ⟶ (sections.obj X).obj (op U)) :
      p.hom.app (op U) ((relativeMatchingMap i f).hom.app (op U) t) = i ≫ t :=
    congrArg (fun φ => φ.hom.app (op U) t) (relativeMatchingMap_fst i f)
  have h₂ (U : TestOpen) (t : L ⟶ (sections.obj X).obj (op U)) :
      q.hom.app (op U) ((relativeMatchingMap i f).hom.app (op U) t) =
        t ≫ (sections.map f).app (op U) :=
    congrArg (fun φ => φ.hom.app (op U) t) (relativeMatchingMap_snd i f)
  rw [epi_iff_exists_local_lift]
  constructor
  · intro h U a b e x hx
    obtain ⟨s, rfl, rfl⟩ := Types.exists_of_isPullback (hp U) a b e
    obtain ⟨W, ho, hW, c, hxW, hc⟩ := h U s x hx
    refine ⟨W, ho, hW, c, hxW, ?_, ?_⟩
    · exact (h₁ _ c).symm.trans ((congrArg _ hc).trans (NatTrans.naturality_apply p.hom _ s))
    · exact (h₂ _ c).symm.trans ((congrArg _ hc).trans (NatTrans.naturality_apply q.hom _ s))
  · intro h U s x hx
    obtain ⟨W, ho, hW, c, hxW, hc₁, hc₂⟩ := h U _ _ (ConcreteCategory.congr_hom (hp U).w s) x hx
    refine ⟨W, ho, hW, c, hxW, Types.ext_of_isPullback (hp ⟨U.dim, W, ho⟩) ?_ ?_⟩
    · exact (h₁ _ c).trans (hc₁.trans (NatTrans.naturality_apply p.hom _ s).symm)
    · exact (h₂ _ c).trans (hc₂.trans (NatTrans.naturality_apply q.hom _ s).symm)

/-- The map `(M_K X)_d → Hom(K, X_d)` is compatible with the restriction along `i : K → L`. -/
theorem matchingFiber_map_left (d : ℕ) (X : SimplicialSheaf.{u})
    (w : (germPoint.{u} d).sheafFiber.obj ((matching.obj (op L)).obj X)) :
    ((matchingFiber d).app (op K)).app X
        ((germPoint.{u} d).sheafFiber.map ((matching.map i.op).app X) w) =
      i ≫ ((matchingFiber d).app (op L)).app X w :=
  ConcreteCategory.congr_hom (NatTrans.congr_app ((matchingFiber d).naturality i.op) X) w

/-- The map `(M_K X)_d → Hom(K, X_d)` is compatible with the composition with `f : X → Y`. -/
theorem matchingFiber_map_right (d : ℕ) (K : SSet.{u})
    (w : (germPoint.{u} d).sheafFiber.obj ((matching.obj (op K)).obj X)) :
    ((matchingFiber d).app (op K)).app Y
        ((germPoint.{u} d).sheafFiber.map ((matching.obj (op K)).map f) w) =
      ((matchingFiber d).app (op K)).app X w ≫ (stalk d).map f :=
  ConcreteCategory.congr_hom (((matchingFiber d).app (op K)).naturality f) w

/-- For finite simplicial sets `K` and `L` the morphism of sheaves `M_L X → M_K X ×_{M_K Y} M_L Y`
is an epimorphism if and only if each map of stalks `X_d → Y_d` has the right lifting property with
respect to `i : K → L`. -/
theorem epi_relativeMatchingMap_iff_hasLiftingProperty [K.Finite] [L.Finite] :
    Epi (relativeMatchingMap i f) ↔ ∀ d : ℕ, HasLiftingProperty i ((stalk d).map f) := by
  rw [epi_iff_surjective_stalk]
  refine forall_congr' fun d => ?_
  have hp := (IsPullback.of_hasPullback ((matching.obj (op K)).map f)
    ((matching.map i.op).app Y)).map (germPoint.{u} d).sheafFiber
  rw [surjective_iff_of_isPullback hp]
  have h₁ (w : (germPoint.{u} d).sheafFiber.obj ((matching.obj (op L)).obj X)) :
      (germPoint.{u} d).sheafFiber.map (pullback.fst ((matching.obj (op K)).map f)
          ((matching.map i.op).app Y))
        ((germPoint.{u} d).sheafFiber.map (relativeMatchingMap i f) w) =
      (germPoint.{u} d).sheafFiber.map ((matching.map i.op).app X) w :=
    ConcreteCategory.congr_hom (((germPoint.{u} d).sheafFiber.map_comp _ _).symm.trans
      (congrArg _ (relativeMatchingMap_fst i f))) w
  have h₂ (w : (germPoint.{u} d).sheafFiber.obj ((matching.obj (op L)).obj X)) :
      (germPoint.{u} d).sheafFiber.map (pullback.snd ((matching.obj (op K)).map f)
          ((matching.map i.op).app Y))
        ((germPoint.{u} d).sheafFiber.map (relativeMatchingMap i f) w) =
      (germPoint.{u} d).sheafFiber.map ((matching.obj (op L)).map f) w :=
    ConcreteCategory.congr_hom (((germPoint.{u} d).sheafFiber.map_comp _ _).symm.trans
      (congrArg _ (relativeMatchingMap_snd i f))) w
  simp only [h₁, h₂]
  constructor
  · intro h
    refine ⟨fun {a b} sq => ?_⟩
    obtain ⟨a, rfl⟩ := (bijective_matchingFiber d K X).2 a
    obtain ⟨b, rfl⟩ := (bijective_matchingFiber d L Y).2 b
    obtain ⟨w, hw₁, hw₂⟩ := h a b ((bijective_matchingFiber d K Y).1
      ((matchingFiber_map_right f d K a).trans (sq.w.trans (matchingFiber_map_left i d Y b).symm)))
    exact ⟨⟨⟨((matchingFiber d).app (op L)).app X w,
      (matchingFiber_map_left i d X w).symm.trans (congrArg _ hw₁),
      (matchingFiber_map_right f d L w).symm.trans (congrArg _ hw₂)⟩⟩⟩
  · intro h a b e
    have sq : CommSq (((matchingFiber d).app (op K)).app X a) i ((stalk d).map f)
        (((matchingFiber d).app (op L)).app Y b) :=
      ⟨(matchingFiber_map_right f d K a).symm.trans ((congrArg _ e).trans
        (matchingFiber_map_left i d Y b))⟩
    obtain ⟨w, hw⟩ := (bijective_matchingFiber d L X).2 sq.lift
    refine ⟨w, (bijective_matchingFiber d K X).1 ?_, (bijective_matchingFiber d L Y).1 ?_⟩
    · exact (matchingFiber_map_left i d X w).trans ((congrArg (i ≫ ·) hw).trans sq.fac_left)
    · exact (matchingFiber_map_right f d L w).trans
        ((congrArg (· ≫ (stalk d).map f) hw).trans sq.fac_right)

/-- Let `i : K → L` be a map of finite simplicial sets and let `f : X → Y` be a morphism of
simplicial sheaves. The following statements are equivalent: each map of stalks `X_d → Y_d` has the
right lifting property with respect to `i`; the morphism of sheaves `M_L X → M_K X ×_{M_K Y} M_L Y`
is an epimorphism; local lifts exist for `i` and `f`. -/
theorem local_lifting_tfae [K.Finite] [L.Finite] :
    List.TFAE [∀ d : ℕ, HasLiftingProperty i ((stalk d).map f),
      Epi (relativeMatchingMap i f), HasLocalLifts i f] := by
  tfae_have 2 ↔ 1 := epi_relativeMatchingMap_iff_hasLiftingProperty i f
  tfae_have 2 ↔ 3 := epi_relativeMatchingMap_iff_hasLocalLifts i f
  tfae_finish

private theorem sections_map_inclusion_refl (X : SimplicialSheaf.{u}) (U : TestOpen) :
    (sections.obj X).map (inclusion U.isOpen U.isOpen Subset.rfl).op = 𝟙 _ :=
  (congrArg (fun φ => (sections.obj X).map φ.op) (inclusion_refl U.isOpen)).trans
    ((sections.obj X).map_id _)

/-- If all maps of sections `X(U) → Y(U)` have the right lifting property with respect to `i`, then
local lifts exist. -/
theorem hasLocalLifts_of_sections
    (h : ∀ U : TestOpen, HasLiftingProperty i ((sections.map f).app (op U))) :
    HasLocalLifts i f := by
  intro U a b e x hx
  have sq : CommSq a i ((sections.map f).app (op U)) b := ⟨e⟩
  refine ⟨U.domain, U.isOpen, Subset.rfl, sq.lift, hx, ?_, ?_⟩
  · rw [sections_map_inclusion_refl]
    exact sq.fac_left.trans (Category.comp_id a).symm
  · rw [sections_map_inclusion_refl]
    exact sq.fac_right.trans (Category.comp_id b).symm

/-- For finite simplicial sets `K` and `L` the restriction `M_L X → M_K X` along `i : K → L` is an
epimorphism of sheaves if and only if each map from `K` to a stalk `X_d` extends to `L`. -/
theorem epi_matching_map_iff_exists_extension [K.Finite] [L.Finite] (X : SimplicialSheaf.{u}) :
    Epi ((matching.map i.op).app X) ↔
      ∀ (d : ℕ) (a : K ⟶ (stalk d).obj X), ∃ b : L ⟶ (stalk d).obj X, i ≫ b = a := by
  rw [epi_iff_surjective_stalk]
  refine forall_congr' fun d => ⟨fun h a => ?_, fun h a => ?_⟩
  · obtain ⟨a, rfl⟩ := (bijective_matchingFiber d K X).2 a
    obtain ⟨w, rfl⟩ := h a
    exact ⟨((matchingFiber d).app (op L)).app X w, (matchingFiber_map_left i d X w).symm⟩
  · obtain ⟨b, hb⟩ := h (((matchingFiber d).app (op K)).app X a)
    obtain ⟨w, rfl⟩ := (bijective_matchingFiber d L X).2 b
    exact ⟨w, (bijective_matchingFiber d K X).1 ((matchingFiber_map_left i d X w).trans hb)⟩

/-- The restriction `M_L X → M_K X` along `i : K → L` is an epimorphism of sheaves if and only if
each map `K → X(U)` extends to `L` locally on `U`. -/
theorem epi_matching_map_iff_exists_local_extension (X : SimplicialSheaf.{u}) :
    Epi ((matching.map i.op).app X) ↔
      ∀ (U : TestOpen) (a : K ⟶ (sections.obj X).obj (op U)), ∀ x ∈ U.domain,
        ∃ (W : Set (Fin U.dim → ℝ)) (ho : IsOpen W) (h : W ⊆ U.domain)
          (b : L ⟶ (sections.obj X).obj (op ⟨U.dim, W, ho⟩)),
          x ∈ W ∧ i ≫ b = a ≫ (sections.obj X).map (inclusion U.isOpen ho h).op :=
  epi_iff_exists_local_lift _

end Lifting

/-! ### Horn maps -/

section Horns

variable {K : SSet.{u}} {X Y : SimplicialSheaf.{u}} {n : ℕ}

/-- Let `i : K → Δ[n]` be a map of simplicial sets. This is the morphism of sheaves of sets
`X_n → M_K X`, natural in `X`, which sends an `n`-simplex of `X(U)`, seen as a map `Δ[n] → X(U)`, to
its restriction along `i`. -/
def simplexRestriction (i : K ⟶ Δ[n]) :
    (evaluation SimplexCategoryᵒᵖ SmoothSheaf.{u}).obj (op ⦋n⦌) ⟶ matching.obj (op K) :=
  matchingStdSimplexIso.inv.app (op ⦋n⦌) ≫ matching.map i.op

/-- The morphism `X_n → M_K X` sends an `n`-simplex `σ` of `X(U)` to the restriction along `i` of
the map `Δ[n] → X(U)` of `σ`. -/
theorem simplexRestriction_apply (i : K ⟶ Δ[n]) {U : TestOpen}
    (σ : ((sections.obj X).obj (op U)).obj (op ⦋n⦌)) :
    ((simplexRestriction i).app X).hom.app (op U) σ = i ≫ SSet.yonedaEquiv.symm σ := rfl

/-- Let `i : K → Δ[n]` be a map of simplicial sets and let `f : X → Y` be a morphism of simplicial
sheaves. This is the morphism of sheaves of sets `X_n → M_K X ×_{M_K Y} Y_n`. -/
def relativeSimplexRestriction (i : K ⟶ Δ[n]) (f : X ⟶ Y) :
    X.obj (op ⦋n⦌) ⟶
      pullback ((matching.obj (op K)).map f) ((simplexRestriction i).app Y) :=
  pullback.lift ((simplexRestriction i).app X) (f.app (op ⦋n⦌))
    ((simplexRestriction i).naturality f).symm

theorem epi_simplexRestriction_iff (i : K ⟶ Δ[n]) (X : SimplicialSheaf.{u}) :
    Epi ((simplexRestriction i).app X) ↔ Epi ((matching.map i.op).app X) :=
  epi_comp_iff_of_epi ((matchingStdSimplexIso.inv.app (op ⦋n⦌)).app X) _

theorem epi_relativeSimplexRestriction_iff (i : K ⟶ Δ[n]) (f : X ⟶ Y) :
    Epi (relativeSimplexRestriction i f) ↔ Epi (relativeMatchingMap i f) := by
  let e := pullback.map ((matching.obj (op K)).map f) ((simplexRestriction i).app Y)
    ((matching.obj (op K)).map f) ((matching.map i.op).app Y) (𝟙 _)
    ((matchingStdSimplexIso.inv.app (op ⦋n⦌)).app Y) (𝟙 _)
    ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _)
  have : IsIso ((matchingStdSimplexIso.inv.app (op ⦋n⦌)).app Y) := inferInstance
  have : IsIso e := pullback.map_isIso _ _ _ _ _ _ _ _ _
  have h : relativeSimplexRestriction i f ≫ e =
      (matchingStdSimplexIso.inv.app (op ⦋n⦌)).app X ≫ relativeMatchingMap i f := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, relativeMatchingMap_fst, pullback.lift_fst,
        Category.comp_id, relativeSimplexRestriction, pullback.lift_fst]
      rfl
    · rw [Category.assoc, Category.assoc, relativeMatchingMap_snd, pullback.lift_snd,
        relativeSimplexRestriction, pullback.lift_snd_assoc]
      exact (matchingStdSimplexIso.inv.app (op ⦋n⦌)).naturality f
  rw [← epi_comp_iff_of_isIso _ e, h, epi_comp_iff_of_epi]

/-- The horn map `X_{n+1} → M_{Λ[n+1, k]} X` of a simplicial sheaf `X`. It sends an `(n+1)`-simplex
to the horn which consists of all its faces except the face opposite to the vertex `k`. -/
abbrev hornMap (X : SimplicialSheaf.{u}) (n : ℕ) (k : Fin (n + 2)) :
    X.obj (op ⦋n + 1⦌) ⟶ (matching.obj (op (Λ[n + 1, k] : SSet.{u}))).obj X :=
  (simplexRestriction Λ[n + 1, k].ι).app X

/-- The relative horn map `X_{n+1} → M_{Λ[n+1, k]} X ×_{M_{Λ[n+1, k]} Y} Y_{n+1}` of a morphism
`f : X → Y` of simplicial sheaves. -/
abbrev relativeHornMap (f : X ⟶ Y) (n : ℕ) (k : Fin (n + 2)) :
    X.obj (op ⦋n + 1⦌) ⟶
      pullback ((matching.obj (op (Λ[n + 1, k] : SSet.{u}))).map f) (hornMap Y n k) :=
  relativeSimplexRestriction Λ[n + 1, k].ι f

end Horns

/-! ### Locally Kan simplicial sheaves and local fibrations -/

/-- A simplicial sheaf `X` is locally Kan if all its stalks `X_d`, `d ≥ 0`, are Kan complexes. -/
def IsLocallyKan (X : SimplicialSheaf.{u}) : Prop :=
  ∀ d : ℕ, SSet.KanComplex ((stalk d).obj X)

section

variable {X Y : SimplicialSheaf.{u}} (f : X ⟶ Y)

/-- A morphism `f : X → Y` of simplicial sheaves is a local fibration if all maps of the stalks
`X_d → Y_d`, `d ≥ 0`, are Kan fibrations. -/
def IsLocalFibration : Prop :=
  ∀ d : ℕ, Fibration ((stalk d).map f)

/-- A morphism of simplicial sheaves is a local fibration if and only if its relative horn maps
`X_n → M_{Λ[n, k]} X ×_{M_{Λ[n, k]} Y} Y_n`, `n ≥ 1`, are epimorphisms of sheaves. -/
theorem isLocalFibration_iff_epi_relativeHornMap :
    IsLocalFibration f ↔ ∀ (n : ℕ) (k : Fin (n + 2)), Epi (relativeHornMap f n k) := by
  simp only [IsLocalFibration, fibration_iff_hasLiftingProperty,
    epi_relativeSimplexRestriction_iff, epi_relativeMatchingMap_iff_hasLiftingProperty]
  exact ⟨fun h n k d => h d n k, fun h d n k => h n k d⟩

/-- A morphism `f : X → Y` of simplicial sheaves is a local fibration if and only if the horns have
local fillers: for each horn in `X(U)` with a given filler of its image in `Y(U)`, and for each
point `x` of `U`, there is a filler in `X(W)` over the given one for an open neighborhood `W` of
`x`. -/
theorem isLocalFibration_iff_hasLocalLifts :
    IsLocalFibration f ↔ ∀ (n : ℕ) (k : Fin (n + 2)), HasLocalLifts Λ[n + 1, k].ι f := by
  simp only [isLocalFibration_iff_epi_relativeHornMap, epi_relativeSimplexRestriction_iff,
    epi_relativeMatchingMap_iff_hasLocalLifts]

/-- If all maps of sections `X(U) → Y(U)` are Kan fibrations, then `X → Y` is a local fibration. -/
theorem isLocalFibration_of_sections
    (h : ∀ U : TestOpen, Fibration ((sections.map f).app (op U))) : IsLocalFibration f :=
  (isLocalFibration_iff_hasLocalLifts f).mpr fun n k => hasLocalLifts_of_sections _ f fun U =>
    (fibration_iff_hasLiftingProperty _).mp (h U) n k

variable (X)

/-- A simplicial sheaf `X` is locally Kan if and only if its horn maps `X_n → M_{Λ[n, k]} X`,
`n ≥ 1`, are epimorphisms of sheaves. -/
theorem isLocallyKan_iff_epi_hornMap :
    IsLocallyKan X ↔ ∀ (n : ℕ) (k : Fin (n + 2)), Epi (hornMap X n k) := by
  simp only [IsLocallyKan, kanComplex_iff_exists_extension, epi_simplexRestriction_iff,
    epi_matching_map_iff_exists_extension]
  exact ⟨fun h n k d => h d n k, fun h d n k => h n k d⟩

/-- A simplicial sheaf `X` is locally Kan if and only if the horns have local fillers: for each horn
in `X(U)` and each point `x` of `U` the restriction of the horn to some open neighborhood `W` of `x`
has a filler in `X(W)`. -/
theorem isLocallyKan_iff_exists_local_filler :
    IsLocallyKan X ↔ ∀ (n : ℕ) (k : Fin (n + 2)) (U : TestOpen)
      (a : (Λ[n + 1, k] : SSet.{u}) ⟶ (sections.obj X).obj (op U)), ∀ x ∈ U.domain,
        ∃ (W : Set (Fin U.dim → ℝ)) (ho : IsOpen W) (h : W ⊆ U.domain)
          (b : Δ[n + 1] ⟶ (sections.obj X).obj (op ⟨U.dim, W, ho⟩)),
          x ∈ W ∧ Λ[n + 1, k].ι ≫ b = a ≫ (sections.obj X).map (inclusion U.isOpen ho h).op := by
  simp only [isLocallyKan_iff_epi_hornMap, epi_simplexRestriction_iff,
    epi_matching_map_iff_exists_local_extension]

variable {X} in
/-- If all simplicial sets of sections `X(U)` are Kan complexes, then `X` is locally Kan. -/
theorem isLocallyKan_of_sections
    (h : ∀ U : TestOpen, SSet.KanComplex ((sections.obj X).obj (op U))) : IsLocallyKan X := by
  rw [isLocallyKan_iff_exists_local_filler]
  intro n k U a x hx
  obtain ⟨b, hb⟩ := kanComplex_iff_exists_extension.mp (h U) n k a
  refine ⟨U.domain, U.isOpen, Subset.rfl, b, hx, ?_⟩
  rw [sections_map_inclusion_refl]
  exact hb.trans (Category.comp_id a).symm

end

/-! ### Local fibrations of simplicial presheaves -/

/-- A morphism of simplicial sheaves has local lifts if and only if the map of the presheaves of
sections has local lifts. In `SimplicialSheaf.HasLocalLifts` the lifts are given over open subsets
`W` of `U`, in `SimplicialPresheaf.HasLocalLifts` over the intersections `U ∩ W` with open sets
`W`. -/
theorem hasLocalLifts_iff_sections {K L : SSet.{u}} (i : K ⟶ L) {X Y : SimplicialSheaf.{u}}
    (f : X ⟶ Y) : HasLocalLifts i f ↔ SimplicialPresheaf.HasLocalLifts i (sections.map f) := by
  constructor
  · intro h U a b e x hx
    obtain ⟨W, ho, hW, c, hxW, h₁, h₂⟩ := h U a b e x hx
    let j : U.cut W ho ⟶ ⟨U.dim, W, ho⟩ :=
      inclusion ho (U.cut W ho).isOpen Set.inter_subset_right
    have hj : U.incl W ho = j ≫ inclusion U.isOpen ho hW := hom_ext_val fun _ => rfl
    refine ⟨W, ho, hxW, c ≫ (sections.obj X).map j.op, ?_, ?_⟩
    · rw [← Category.assoc, h₁, Category.assoc, hj, op_comp, Functor.map_comp]
    · rw [Category.assoc, NatTrans.naturality, ← Category.assoc, h₂, Category.assoc, hj, op_comp,
        Functor.map_comp]
  · intro h U a b e x hx
    obtain ⟨W, ho, hxW, c, h₁, h₂⟩ := h U a b e x hx
    exact ⟨U.domain ∩ W, (U.cut W ho).isOpen, Set.inter_subset_left, c, ⟨hx, hxW⟩, h₁, h₂⟩

/-- A morphism of simplicial sheaves is a local fibration if and only if the map of the presheaves
of sections is a local fibration in the sense of `SimplicialPresheaf.IsLocalFibration`. -/
theorem isLocalFibration_iff_sections {X Y : SimplicialSheaf.{u}} (f : X ⟶ Y) :
    IsLocalFibration f ↔ SimplicialPresheaf.IsLocalFibration (sections.map f) :=
  (isLocalFibration_iff_hasLocalLifts f).trans
    (forall₂_congr fun _ _ => hasLocalLifts_iff_sections _ f)

end GlobalResolutions.SimplicialSheaf
