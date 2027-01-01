module

public import GlobalResolutions.SmoothSimplices
public import GlobalResolutions.TestSiteGluing
public import Mathlib.AlgebraicTopology.SimplicialObject.Basic
import GlobalResolutions.MCJointGluing

/-!
# Simplicial sheaves over a manifold

A simplicial presheaf `S` over a manifold `M` in the sense of `SimplicialPresheaf` is not assumed to
satisfy a gluing condition. Here we formulate this condition. The presheaf `S` is a simplicial sheaf
if the `n`-simplices form a sheaf on the site of the open subsets of the spaces `ℝ^d`, for each `n`.
This means that `n`-simplices over the sets of an open cover of `U` which agree over the
intersections are the restrictions of a unique `n`-simplex over `U`. A cover can consist of no sets
if `U` is empty. So there is exactly one `n`-simplex over the empty set.

## Main definitions

* `SimplicialPresheaf.IsSheaf`: the sheaf condition.
* `SimplicialPresheaf.IsSheaf.simplicialSheaf`: the simplicial object in the category of sheaves.

## Main results

* `SimplicialPresheaf.isSheaf_iff`: the sheaf condition in terms of open covers.
* `SimplicialPresheaf.isSheaf_smoothSimplices`: the smooth simplices of `M` form a simplicial sheaf.
-/

@[expose] public section

open CategoryTheory Opposite Set
open scoped ContDiff Manifold Simplicial

noncomputable section

namespace GlobalResolutions

open Kernel Kernel.Bar Kernel.Bar.TestOpen Kernel.Bar.MCFunctions

universe u

namespace Kernel.Bar.TestOpen

/-- Sections of a presheaf over the sets of an open cover are compatible along all smooth maps if
and only if they agree over the intersections of two sets of the cover. -/
theorem compatible_iff_on_inter {F : TestOpenᵒᵖ ⥤ Type*} {U : TestOpen} {ι : Type*}
    (W : ι → Set (Fin U.dim → ℝ)) (ho : ∀ i, IsOpen (W i))
    {s : ∀ i, F.obj (op (U.cut (W i) (ho i)))} :
    Presieve.Arrows.Compatible F (fun i => U.incl (W i) (ho i)) s ↔
      ∀ i j, F.map (U.interLeft (W i) (W j) (ho i) (ho j)).op (s i) =
        F.map (U.interRight (W i) (W j) (ho i) (ho j)).op (s j) := by
  refine ⟨compatible_on_inter W ho, fun h i j Z a b e => ?_⟩
  have ha {k} (c : Z ⟶ U.cut (W k) (ho k)) :
      EqOn (c ≫ U.incl (W k) (ho k)).ambient c.ambient Z.domain :=
    (ambient_comp _ _).trans ((ambient_incl U _ _).comp_right c.smooth.maps)
  have hm : MapsTo (a ≫ U.incl (W i) (ho i)).ambient Z.domain (W i ∩ W j) := fun x hx => by
    refine ⟨?_, ?_⟩
    · rw [ha a hx]
      exact (a.smooth.maps hx).2
    · rw [e, ha b hx]
      exact (b.smooth.maps hx).2
  let c : Z ⟶ U.cut (W i ∩ W j) ((ho i).inter (ho j)) :=
    lift (a ≫ U.incl (W i) (ho i)) (W i ∩ W j) ((ho i).inter (ho j)) hm
  have hc : EqOn c.ambient (a ≫ U.incl (W i) (ho i)).ambient Z.domain := ambient_lift _ _ _ hm
  have h₁ : c ≫ U.interLeft (W i) (W j) (ho i) (ho j) = a := hom_ext <|
    (ambient_comp _ _).trans <| ((ambient_interLeft U _ _ _ _).comp_right c.smooth.maps).trans <|
      hc.trans (ha a)
  have h₂ : c ≫ U.interRight (W i) (W j) (ho i) (ho j) = b := hom_ext <|
    (ambient_comp _ _).trans <| ((ambient_interRight U _ _ _ _).comp_right c.smooth.maps).trans <|
      hc.trans (e ▸ ha b)
  rw [← h₁, ← h₂, op_comp, op_comp, Functor.map_comp, Functor.map_comp]
  exact congrArg (F.map c.op) (h i j)

end Kernel.Bar.TestOpen

namespace SimplicialPresheaf

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {S T : SimplicialPresheaf.{u} I M}

variable (S) in
/-- **Simplicial sheaves over `M`.** The simplicial presheaf `S` is a simplicial sheaf if its
`n`-simplices form a sheaf on the site of the open subsets of the spaces `ℝ^d`, for each `n`. -/
def IsSheaf : Prop := ∀ n : ℕ, Presheaf.IsSheaf testTopology (S.toFunctor.flip.obj (op ⦋n⦌))

/-- The sheaf condition in terms of open covers. Let the open sets `W i` cover `U`. Then
`n`-simplices over the sets `U ∩ W i` which agree over the sets `U ∩ (W i ∩ W j)` are the
restrictions of a unique `n`-simplex over `U`. -/
theorem isSheaf_iff : S.IsSheaf ↔
    ∀ (n : ℕ) (U : TestOpen) (ι : Type) (W : ι → Set (Fin U.dim → ℝ)) (ho : ∀ i, IsOpen (W i)),
      U.domain ⊆ ⋃ i, W i → ∀ s : ∀ i, S.Simplex (U.cut (W i) (ho i)) n,
        (∀ i j, pull (U.interLeft (W i) (W j) (ho i) (ho j)) (s i) =
          pull (U.interRight (W i) (W j) (ho i) (ho j)) (s j)) →
        ∃! σ : S.Simplex U n, ∀ i, pull (U.incl (W i) (ho i)) σ = s i := by
  refine forall_congr' fun n => (isSheaf_iff_gluing _).trans ?_
  exact forall_congr' fun U => forall_congr' fun ι => forall_congr' fun W => forall_congr' fun ho =>
    forall_congr' fun _ => forall_congr' fun s =>
      imp_congr (compatible_iff_on_inter (F := S.toFunctor.flip.obj (op ⦋n⦌)) W ho) .rfl

/-- The simplicial object in the category of sheaves which belongs to a simplicial presheaf over `M`
with the sheaf condition. -/
def IsSheaf.simplicialSheaf (h : S.IsSheaf) : SimplicialObject (Sheaf testTopology (Type u)) where
  obj n := ⟨S.toFunctor.flip.obj n, h n.unop.len⟩
  map θ := ObjectProperty.homMk (S.toFunctor.flip.map θ)
  map_id n := Sheaf.hom_ext (S.toFunctor.flip.map_id n)
  map_comp θ κ := Sheaf.hom_ext (S.toFunctor.flip.map_comp θ κ)

/-- There is exactly one `n`-simplex of a simplicial sheaf over the empty set. -/
theorem IsSheaf.existsUnique_of_isEmpty (h : S.IsSheaf) (n : ℕ) (U : TestOpen)
    (hU : U.domain = ∅) : ∃! _ : S.Simplex U n, True :=
  TestOpen.existsUnique_of_isEmpty (h n) U hU

/-- The sheaf condition is invariant under isomorphisms. -/
theorem IsSheaf.of_iso (e : S ≅ T) (h : S.IsSheaf) : T.IsSheaf := by
  have h₁ : Hom.toNatTrans e.hom ≫ Hom.toNatTrans e.inv = 𝟙 S.toFunctor :=
    congrArg Hom.toNatTrans e.hom_inv_id
  have h₂ : Hom.toNatTrans e.inv ≫ Hom.toNatTrans e.hom = 𝟙 T.toFunctor :=
    congrArg Hom.toNatTrans e.inv_hom_id
  let e' : S.toFunctor ≅ T.toFunctor := ⟨Hom.toNatTrans e.hom, Hom.toNatTrans e.inv, h₁, h₂⟩
  exact fun n => (Presheaf.isSheaf_of_iso_iff
    (((flipFunctor _ _ _).mapIso e').app (op ⦋n⦌))).mp (h n)

/-- **The smooth simplices of `M` form a simplicial sheaf.** -/
theorem isSheaf_smoothSimplices {M : Type u} [TopologicalSpace M] [ChartedSpace H M] :
    (smoothSimplices I M).IsSheaf := by
  refine isSheaf_iff.mpr fun n U ι W ho hc s he => ?_
  change ∀ i, SmoothSimplex I M (U.cut (W i) (ho i)) n at s
  have hb (i j x) (hx : x ∈ U.domain) (hi : x ∈ W i) (hj : x ∈ W j) :
      (s i).1 ⟨x, hx, hi⟩ = (s j).1 ⟨x, hx, hj⟩ := by
    let z : (U.cut (W i ∩ W j) ((ho i).inter (ho j))).domain := ⟨x, hx, hi, hj⟩
    have h := congrArg (fun σ : SmoothSimplex I M _ n => σ.1 z) (he i j)
    have h₁ : (⟨(U.interLeft (W i) (W j) (ho i) (ho j)).ambient x, Hom.smooth _ |>.maps z.2⟩ :
        (U.cut (W i) (ho i)).domain) = ⟨x, hx, hi⟩ :=
      Subtype.ext (ambient_interLeft U _ _ (ho i) (ho j) z.2)
    have h₂ : (⟨(U.interRight (W i) (W j) (ho i) (ho j)).ambient x, Hom.smooth _ |>.maps z.2⟩ :
        (U.cut (W j) (ho j)).domain) = ⟨x, hx, hj⟩ :=
      Subtype.ext (ambient_interRight U _ _ (ho i) (ho j) z.2)
    exact (congrArg (s i).1 h₁).symm.trans (h.trans (congrArg (s j).1 h₂))
  obtain ⟨τ, ⟨hτ, hr⟩, hu⟩ := Joint.gluing W ho hc (fun i => (s i).1) (fun i => (s i).2) hb
  have hi (σ : SmoothSimplex I M U n) (i) :
      (show SmoothSimplex I M (U.cut (W i) (ho i)) n from
        pull (S := smoothSimplices I M) (U.incl (W i) (ho i)) σ).1 =
      fun y : ↥(U.domain ∩ W i) => σ.1 ⟨y.val, y.property.1⟩ :=
    funext fun y => congrArg σ.1 (Subtype.ext (ambient_incl U (W i) (ho i) y.2))
  refine ⟨(⟨τ, hτ⟩ : SmoothSimplex I M U n), fun i => Subtype.ext ((hi _ i).trans (hr i)), ?_⟩
  intro σ hσ
  change SmoothSimplex I M U n at σ
  exact Subtype.ext (hu σ.1 ⟨σ.2, fun i => (hi σ i).symm.trans (congrArg Subtype.val (hσ i))⟩)

end SimplicialPresheaf

end GlobalResolutions
