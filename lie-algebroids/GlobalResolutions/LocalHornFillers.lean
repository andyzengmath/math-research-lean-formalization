module

public import GlobalResolutions.SimplicialPresheaves
public import GlobalResolutions.TestSite
public import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations
public import Mathlib.CategoryTheory.Sites.LocallySurjective
import Mathlib.AlgebraicTopology.SimplicialSet.Presentable

/-!
# Local horn fillers and local fibrations of simplicial presheaves

The site consists of the open subsets `U` of the spaces `ℝ^d` with `d ≥ 0`, of the smooth maps
between them, and of the open covers. Let `p : X ⟶ B` be a map of presheaves of simplicial sets on
this site.

**Local lifts.** Let `K ⟶ L` be a map of simplicial sets. A commutative square from `K ⟶ L` to
`X(U) ⟶ B(U)` is a lifting problem over `U`. The map `p` has local lifts for `K ⟶ L` if for each
lifting problem over an open set `U` and for each point `t` of `U` there is an open neighbourhood
`W` of `t` such that the restriction of the problem to `U ∩ W` has a solution. For the inclusion
`Λ^i[n] ⟶ Δ[n]` of a horn this means that each horn in `X(U)`, together with an `n`-simplex of
`B(U)` which extends its image, has near each point of `U` a filler which lies over the given
simplex.

**Local fibrations.** In Section 4.2 of the paper a map `p` of simplicial sheaves is a local
fibration if for each `d` the map `p_d^* X ⟶ p_d^* B` of the stalks is a Kan fibration, where
`p_d^* X = colim_r X(D^d_{1/r})` is the simplicial set of the germs at the origin of `ℝ^d`. The
paper remarks that equivalently the relative horn maps `X_n ⟶ X(Λ^i[n]) ×_{B(Λ^i[n])} B_n` are
epimorphisms for `n ≥ 1`. Here `p` is called a local fibration if it has local fillers for the
inclusions of the horns `Λ^i[n] ⟶ Δ[n]` with `n ≥ 1`. We prove that this is the same as the
condition on the stalks, and that it is the same as the local surjectivity of the relative horn
maps. For simplicial sheaves the latter is the second condition of the paper, because a morphism of
sheaves of sets is an epimorphism if and only if it is locally surjective
(`CategoryTheory.Sheaf.isLocallySurjective_iff_epi`).

The simplices over the point `ℝ^0` are the stalk `p_0^* X`. So a local fibration is a Kan fibration
over the point.

The file `GlobalResolutions.LocalFibrations` treats the local fibrations of simplicial sheaves. A
morphism of simplicial sheaves is a local fibration if and only if the map of the presheaves of
sections is a local fibration in the sense of the present file
(`SimplicialSheaf.isLocalFibration_iff_sections`).

## Main definitions

* `HasLocalLifts`, `HasLocalHornFillers`: local solutions of lifting problems, and local fillers for
  horns.
* `IsLocalFibration`: local fibrations.
* `matchingObject K X`, `liftingProblems i p`: the presheaf of the maps from a simplicial set `K` to
  `X`, and the presheaf of the lifting problems for `i : K ⟶ L` and `p`.
* `relativeMap i p`: the map from the maps `L ⟶ X` to the lifting problems. For the inclusion of a
  horn it is the relative horn map.
* `disc d r`, `stalk d`: the disc `D^d_{1/(r+1)}` and the functor `p_d^*`.

## Main results

* `hasLocalLifts_iff_isLocallySurjective`, `isLocalFibration_iff_isLocallySurjective`: the
  description by relative horn maps.
* `hasLocalLifts_iff_stalk`, `isLocalFibration_iff_fibration_stalk`: the description by stalks.
* `HasLocalLifts.hasLiftingProperty_point`: over the point a local solution is a solution.
-/

@[expose] public section

open CategoryTheory Limits Opposite Set
open GlobalResolutions.Kernel.Bar
open GlobalResolutions.Kernel.Bar.TestOpen
open scoped ContDiff Simplicial

noncomputable section

namespace GlobalResolutions.SimplicialPresheaf

universe u

variable {X B : TestOpenᵒᵖ ⥤ SSet.{u}} {K L : SSet.{u}}

/-! ### Local solutions of lifting problems -/

/-- **Local lifts.** Let `i : K ⟶ L` be a map of simplicial sets, and let `p : X ⟶ B` be a map of
presheaves of simplicial sets on the open subsets `U` of the spaces `ℝ^d`. A lifting problem over
`U` consists of maps `h : K ⟶ X(U)` and `b : L ⟶ B(U)` with `p ∘ h = b ∘ i`. The map `p` has local
lifts for `i` if for each lifting problem over each `U`, and for each `t ∈ U`, there is an open
neighbourhood `W` of `t` and a map `l : L ⟶ X(U ∩ W)` such that `l ∘ i` is the restriction of `h`
and `p ∘ l` is the restriction of `b`. -/
def HasLocalLifts (i : K ⟶ L) (p : X ⟶ B) : Prop :=
  ∀ (U : TestOpen) (h : K ⟶ X.obj (op U)) (b : L ⟶ B.obj (op U)), h ≫ p.app (op U) = i ≫ b →
    ∀ t ∈ U.domain, ∃ (W : Set (Fin U.dim → ℝ)) (ho : IsOpen W), t ∈ W ∧
      ∃ l : L ⟶ X.obj (op (U.cut W ho)),
        i ≫ l = h ≫ X.map (U.incl W ho).op ∧
          l ≫ p.app (op (U.cut W ho)) = b ≫ B.map (U.incl W ho).op

/-- **Local fillers for the horn `Λ^i[n]`.** Let a horn `Λ^i[n] ⟶ X(U)` and an `n`-simplex of `B(U)`
be given, such that the image of the horn in `B(U)` is the restriction of this simplex. Then each
point of `U` has an open neighbourhood `W` such that there is an `n`-simplex of `X(U ∩ W)` which
fills the restriction of the horn and lies over the restriction of the given simplex. -/
def HasLocalHornFillers (p : X ⟶ B) (n : ℕ) (i : Fin (n + 1)) : Prop :=
  HasLocalLifts (Λ[n, i] : (Δ[n] : SSet.{u}).Subcomplex).ι p

/-- **Local fibrations.** The map `p : X ⟶ B` of presheaves of simplicial sets is a local fibration
if it has local fillers for the horns `Λ^i[n]` with `0 ≤ i ≤ n` and `n ≥ 1`. This is the notion of
Section 4.2 of the paper. There it is defined by the condition that the maps of the stalks are Kan
fibrations, see `isLocalFibration_iff_fibration_stalk`. Equivalently, the relative horn maps are
locally surjective, see `isLocalFibration_iff_isLocallySurjective`. For sheaves the locally
surjective maps are the epimorphisms. The paper considers this notion for simplicial sheaves, which
is `SimplicialSheaf.IsLocalFibration`. The definition makes sense for presheaves too, and for the
presheaves of sections of simplicial sheaves it is the same notion, see
`SimplicialSheaf.isLocalFibration_iff_sections`. -/
def IsLocalFibration (p : X ⟶ B) : Prop :=
  ∀ (n : ℕ) (i : Fin (n + 2)), HasLocalHornFillers p (n + 1) i

/-- A map which has the lifting property over each `U` has local lifts. -/
theorem HasLocalLifts.of_hasLiftingProperty {i : K ⟶ L} {p : X ⟶ B}
    (hp : ∀ U : TestOpen, HasLiftingProperty i (p.app (op U))) : HasLocalLifts i p := by
  intro U h b w t ht
  have := hp U
  let sq : CommSq h i (p.app (op U)) b := ⟨w⟩
  refine ⟨univ, isOpen_univ, trivial, sq.lift ≫ X.map (U.incl univ isOpen_univ).op, ?_, ?_⟩
  · rw [sq.fac_left_assoc]
  · rw [Category.assoc, p.naturality, sq.fac_right_assoc]

/-- **Over the point a local solution is a solution.** If `p` has local lifts for `i`, then the map
`X(pt) ⟶ B(pt)` of the simplicial sets over the point has the right lifting property with respect to
`i`. -/
theorem HasLocalLifts.hasLiftingProperty_point {i : K ⟶ L} {p : X ⟶ B} (hp : HasLocalLifts i p) :
    HasLiftingProperty i (p.app (op point)) := by
  refine ⟨fun {h b} sq => ?_⟩
  obtain ⟨W, ho, hW, l, h₁, h₂⟩ := hp point h b sq.w origin.1 trivial
  let s : point ⟶ point.cut W ho := pointAt ⟨origin.1, trivial, hW⟩
  have hs : s ≫ point.incl W ho = 𝟙 point := (pointAt_comp _ _).trans (pointAt_point _)
  have hs' (Z : TestOpenᵒᵖ ⥤ SSet.{u}) : Z.map (point.incl W ho).op ≫ Z.map s.op = 𝟙 _ := by
    rw [← CategoryTheory.Functor.map_comp, ← op_comp, hs, op_id, CategoryTheory.Functor.map_id]
  refine ⟨⟨l ≫ X.map s.op, ?_, ?_⟩⟩
  · rw [reassoc_of% h₁, hs', Category.comp_id]
  · rw [Category.assoc, p.naturality, reassoc_of% h₂, hs', Category.comp_id]

/-- An isomorphism of the source does not change the existence of local lifts. -/
theorem hasLocalLifts_iso_comp_iff {i : K ⟶ L} {X' : TestOpenᵒᵖ ⥤ SSet.{u}} (e : X' ≅ X)
    (p : X ⟶ B) : HasLocalLifts i (e.hom ≫ p) ↔ HasLocalLifts i p := by
  have key {X X' : TestOpenᵒᵖ ⥤ SSet.{u}} (e : X' ≅ X) (p : X ⟶ B) (hp : HasLocalLifts i p) :
      HasLocalLifts i (e.hom ≫ p) := by
    intro U h b w t ht
    obtain ⟨W, ho, hW, l, h₁, h₂⟩ := hp U (h ≫ e.hom.app (op U)) b (by simpa using w) t ht
    refine ⟨W, ho, hW, l ≫ e.inv.app _, ?_, ?_⟩
    · rw [reassoc_of% h₁, ← e.hom.naturality_assoc]
      simp
    · simpa using h₂
  refine ⟨fun hp => ?_, key e p⟩
  simpa using key e.symm (e.hom ≫ p) hp

/-! ### The relative horn maps -/

/-- The presheaf `M_K X` of the maps from the simplicial set `K` to `X`. Its sections over `U` are
the maps `K ⟶ X(U)`. For `K = Δ[n]` these are the `n`-simplices of `X(U)`, and for a horn
`K = Λ^i[n]` they are the horns in `X(U)`. -/
def matchingObject (K : SSet.{u}) (X : TestOpenᵒᵖ ⥤ SSet.{u}) : TestOpenᵒᵖ ⥤ Type u where
  obj U := K ⟶ X.obj U
  map φ := ↾fun h => h ≫ X.map φ
  map_id U := by
    refine ConcreteCategory.hom_ext _ _ fun h => ?_
    exact (congrArg (h ≫ ·) (X.map_id U)).trans (Category.comp_id _)
  map_comp φ ψ := by
    refine ConcreteCategory.hom_ext _ _ fun h => ?_
    exact (congrArg (h ≫ ·) (X.map_comp φ ψ)).trans (Category.assoc _ _ _).symm

/-- The presheaf `M_K X ×_{M_K B} M_L B` of the lifting problems for `i : K ⟶ L` and `p : X ⟶ B`.
Its sections over `U` are the pairs of maps `h : K ⟶ X(U)` and `b : L ⟶ B(U)` with
`p ∘ h = b ∘ i`. -/
def liftingProblems (i : K ⟶ L) (p : X ⟶ B) : TestOpenᵒᵖ ⥤ Type u where
  obj U := {x : (K ⟶ X.obj U) × (L ⟶ B.obj U) // x.1 ≫ p.app U = i ≫ x.2}
  map φ := ↾fun x => ⟨(x.1.1 ≫ X.map φ, x.1.2 ≫ B.map φ), by
    rw [Category.assoc, p.naturality, reassoc_of% x.2]⟩
  map_id U := ConcreteCategory.hom_ext _ _ fun x => Subtype.ext <| Prod.ext
    ((congrArg (x.1.1 ≫ ·) (X.map_id U)).trans (Category.comp_id _))
    ((congrArg (x.1.2 ≫ ·) (B.map_id U)).trans (Category.comp_id _))
  map_comp φ ψ := ConcreteCategory.hom_ext _ _ fun x => Subtype.ext <| Prod.ext
    ((congrArg (x.1.1 ≫ ·) (X.map_comp φ ψ)).trans (Category.assoc _ _ _).symm)
    ((congrArg (x.1.2 ≫ ·) (B.map_comp φ ψ)).trans (Category.assoc _ _ _).symm)

/-- **The relative map** `M_L X ⟶ M_K X ×_{M_K B} M_L B` for `i : K ⟶ L` and `p : X ⟶ B`. It sends
a map `l : L ⟶ X(U)` to the lifting problem which consists of `l ∘ i` and `p ∘ l`. For the inclusion
of the horn `Λ^i[n]` in `Δ[n]` this is the relative horn map. -/
def relativeMap (i : K ⟶ L) (p : X ⟶ B) : matchingObject L X ⟶ liftingProblems i p where
  app U := ↾fun l => ⟨(i ≫ l, l ≫ p.app U), Category.assoc _ _ _⟩
  naturality U V φ := by
    refine ConcreteCategory.hom_ext _ _ fun (l : L ⟶ X.obj U) => Subtype.ext (Prod.ext ?_ ?_)
    · exact (Category.assoc _ _ _).symm
    · exact (Category.assoc _ _ _).trans ((congrArg (l ≫ ·) (p.naturality φ)).trans
        (Category.assoc _ _ _).symm)

/-- **Local lifts and the relative map.** The map `p` has local lifts for `i : K ⟶ L` if and only if
the map `M_L X ⟶ M_K X ×_{M_K B} M_L B` is locally surjective for the topology of the open covers.
For sheaves the locally surjective maps are the epimorphisms. -/
theorem hasLocalLifts_iff_isLocallySurjective {i : K ⟶ L} {p : X ⟶ B} :
    HasLocalLifts i p ↔ Presheaf.IsLocallySurjective testTopology (relativeMap i p) := by
  refine ⟨fun hp => ⟨fun {U} x t ht => ?_⟩, fun hp U h b w t ht => ?_⟩
  · obtain ⟨W, ho, hW, l, h₁, h₂⟩ := hp U x.1.1 x.1.2 x.2 t ht
    exact ⟨W, ho, hW, l, Subtype.ext (Prod.ext h₁ h₂)⟩
  · obtain ⟨W, ho, hW, l, hl⟩ := hp.imageSieve_mem (U := U) ⟨(h, b), w⟩ t ht
    exact ⟨W, ho, hW, l, congrArg (fun x => x.1.1) hl, congrArg (fun x => x.1.2) hl⟩

/-- **Local fibrations and the relative horn maps.** The map `p` is a local fibration if and only if
for all `0 ≤ i ≤ n` with `n ≥ 1` the relative horn map `X_n ⟶ X(Λ^i[n]) ×_{B(Λ^i[n])} B_n` is
locally surjective. For sheaves the locally surjective maps are the epimorphisms. -/
theorem isLocalFibration_iff_isLocallySurjective {p : X ⟶ B} :
    IsLocalFibration p ↔ ∀ (n : ℕ) (i : Fin (n + 2)), Presheaf.IsLocallySurjective testTopology
      (relativeMap (Λ[n + 1, i] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι p) :=
  forall_congr' fun _ => forall_congr' fun _ => hasLocalLifts_iff_isLocallySurjective

/-! ### The stalks -/

/-- The open disc `D^d_{1/(r+1)}` with the radius `1/(r+1)` around the origin of `ℝ^d`. -/
def disc (d r : ℕ) : TestOpen where
  dim := d
  domain := {x | ∑ i, x i ^ 2 < (1 / ((r : ℝ) + 1)) ^ 2}
  isOpen := isOpen_lt (by fun_prop) continuous_const

theorem zero_mem_disc (d r : ℕ) : (0 : Fin d → ℝ) ∈ (disc d r).domain := by
  change ∑ i : Fin d, (0 : ℝ) ^ 2 < _
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero]
  positivity

theorem disc_anti (d : ℕ) {r s : ℕ} (h : r ≤ s) : (disc d s).domain ⊆ (disc d r).domain := by
  intro x hx
  refine lt_of_lt_of_le (show ∑ i, x i ^ 2 < _ from hx) ?_
  have : (r : ℝ) ≤ s := Nat.cast_le.mpr h
  gcongr

/-- The discs form a basis of the neighbourhoods of the origin. -/
theorem exists_disc_subset {d : ℕ} {W : Set (Fin d → ℝ)} (ho : IsOpen W) (h : 0 ∈ W) :
    ∃ r, (disc d r).domain ⊆ W := by
  obtain ⟨ε, hε, hW⟩ := Metric.isOpen_iff.mp ho 0 h
  obtain ⟨r, hr⟩ := exists_nat_one_div_lt hε
  refine ⟨r, fun (x : Fin d → ℝ) hx => hW ?_⟩
  rw [mem_ball_zero_iff, pi_norm_lt_iff hε]
  intro i
  have h₁ : x i ^ 2 < (1 / ((r : ℝ) + 1)) ^ 2 :=
    (Finset.single_le_sum (f := fun i => x i ^ 2) (fun i _ => sq_nonneg (x i))
      (Finset.mem_univ i)).trans_lt hx
  exact (Real.norm_eq_abs _ ▸ abs_lt_of_sq_lt_sq h₁ (by positivity)).trans hr

/-- The inclusion of the disc `D^d_{1/(s+1)}` in the disc `D^d_{1/(r+1)}`, if `r ≤ s`. -/
def discIncl (d : ℕ) {r s : ℕ} (h : r ≤ s) : disc d s ⟶ disc d r :=
  ofSmooth (SmoothParameter.restrict (disc_anti d h))

/-- The sequence `D^d_1 ⊇ D^d_{1/2} ⊇ D^d_{1/3} ⊇ …` of discs in `ℝ^d` with its inclusions. -/
def discs (d : ℕ) : ℕ ⥤ TestOpenᵒᵖ where
  obj r := op (disc d r)
  map h := (discIncl d (leOfHom h)).op
  map_id _ := rfl
  map_comp _ _ := rfl

/-- **The stalk** `p_d^* X = colim_r X(D^d_{1/(r+1)})` of a simplicial presheaf `X`: the simplicial
set of the germs of simplices at the origin of `ℝ^d`, as a functor of `X`. -/
def stalk (d : ℕ) : (TestOpenᵒᵖ ⥤ SSet.{u}) ⥤ SSet.{u} :=
  (Functor.whiskeringLeft _ _ _).obj (discs d) ⋙ colim

/-- **Lifting problems for filtered colimits.** Let `f : X ⟶ Y` be a map of filtered diagrams, let
`φ` be the induced map of the colimits, and let `i : K ⟶ L` be a map between finitely presentable
objects. Then `φ` has the right lifting property with respect to `i` if and only if each lifting
problem for `i` at a stage `j` of the diagrams has a solution at a later stage. -/
private theorem hasLiftingProperty_iff_of_isColimit {C J : Type*} [Category* C] [Category* J]
    [EssentiallySmall.{u} J] [IsFiltered J] {X Y : J ⥤ C} (f : X ⟶ Y) {c : Cocone X}
    {c' : Cocone Y} (hc : IsColimit c) (hc' : IsColimit c') {φ : c.pt ⟶ c'.pt}
    (hφ : ∀ j, c.ι.app j ≫ φ = f.app j ≫ c'.ι.app j) {K L : C} [IsFinitelyPresentable.{u} K]
    [IsFinitelyPresentable.{u} L] (i : K ⟶ L) :
    HasLiftingProperty i φ ↔ ∀ (j : J) (h : K ⟶ X.obj j) (b : L ⟶ Y.obj j),
      h ≫ f.app j = i ≫ b → ∃ (j' : J) (ψ : j ⟶ j') (l : L ⟶ X.obj j'),
        i ≫ l = h ≫ X.map ψ ∧ l ≫ f.app j' = b ≫ Y.map ψ := by
  have : IsCardinalFiltered J Cardinal.aleph0.{u} := (isCardinalFiltered_aleph0_iff J).mpr ‹_›
  refine ⟨fun _ j h b w => ?_, fun H => ⟨fun {h b} sq => ?_⟩⟩
  · have sq : CommSq (h ≫ c.ι.app j) i φ (b ≫ c'.ι.app j) :=
      ⟨by rw [Category.assoc, hφ, reassoc_of% w]⟩
    obtain ⟨j₁, u, l, h₁, h₂⟩ := IsCardinalPresentable.exists_of_square Cardinal.aleph0.{u} hc i
      sq.lift h sq.fac_left
    obtain ⟨j₂, v, h₃⟩ := IsCardinalPresentable.exists_eq_of_isColimit' Cardinal.aleph0.{u} hc'
      (l ≫ f.app j₁) (b ≫ Y.map u) (by
        rw [Category.assoc, ← hφ, ← reassoc_of% h₂, sq.fac_right, Category.assoc, c'.w])
    refine ⟨j₂, u ≫ v, l ≫ X.map v, ?_, ?_⟩
    · rw [reassoc_of% h₁, X.map_comp]
    · rw [Category.assoc, f.naturality, ← Category.assoc, h₃, Category.assoc, Y.map_comp]
  · obtain ⟨j, h', b', rfl, rfl, sq'⟩ := IsCardinalPresentable.exists_commSq_of_isColimit
      Cardinal.aleph0.{u} f hc hc' φ hφ sq.flip
    obtain ⟨j', ψ, l, h₁, h₂⟩ := H j h' b' sq'.w.symm
    refine ⟨⟨l ≫ c.ι.app j', ?_, ?_⟩⟩
    · rw [reassoc_of% h₁, c.w]
    · rw [Category.assoc, hφ, reassoc_of% h₂, c'.w]

/-- The stalk is the colimit of the simplicial sets over the discs. So a lifting problem for the
stalks is given over a disc, and it has a solution if and only if its restriction to a smaller disc
has a solution. -/
theorem hasLiftingProperty_stalk_iff {i : K ⟶ L} [K.Finite] [L.Finite] {p : X ⟶ B} (d : ℕ) :
    HasLiftingProperty i ((stalk d).map p) ↔
      ∀ (r : ℕ) (h : K ⟶ X.obj (op (disc d r))) (b : L ⟶ B.obj (op (disc d r))),
        h ≫ p.app (op (disc d r)) = i ≫ b →
          ∃ (s : ℕ) (hs : r ≤ s) (l : L ⟶ X.obj (op (disc d s))),
            i ≫ l = h ≫ X.map (discIncl d hs).op ∧
              l ≫ p.app (op (disc d s)) = b ≫ B.map (discIncl d hs).op := by
  refine (hasLiftingProperty_iff_of_isColimit.{u} (Functor.whiskerLeft (discs d) p)
    (colimit.isColimit (discs d ⋙ X)) (colimit.isColimit (discs d ⋙ B))
    (φ := (stalk d).map p) (fun r => ?_) i).trans ?_
  · exact ι_colimMap _ _
  · exact forall₃_congr fun r h b => forall_congr' fun _ =>
      ⟨fun ⟨s, ψ, l, h⟩ => ⟨s, leOfHom ψ, l, h⟩, fun ⟨s, hs, l, h⟩ => ⟨s, homOfLE hs, l, h⟩⟩

/-- **Local lifts and the stalks.** Let `i : K ⟶ L` be a map of finite simplicial sets. The map
`p : X ⟶ B` has local lifts for `i` if and only if for each `d` the map `p_d^* X ⟶ p_d^* B` of the
stalks has the right lifting property with respect to `i`. -/
theorem hasLocalLifts_iff_stalk {i : K ⟶ L} [K.Finite] [L.Finite] {p : X ⟶ B} :
    HasLocalLifts i p ↔ ∀ d, HasLiftingProperty i ((stalk d).map p) := by
  refine ⟨fun hp d => (hasLiftingProperty_stalk_iff d).mpr fun r h b w => ?_,
    fun hp U h b w t ht => ?_⟩
  · obtain ⟨W, ho, hW, l, h₁, h₂⟩ := hp (disc d r) h b w 0 (zero_mem_disc d r)
    obtain ⟨s, hs⟩ := exists_disc_subset ho hW
    let ψ : disc d (max r s) ⟶ (disc d r).cut W ho := ofSmooth <| SmoothParameter.restrict <|
      subset_inter (disc_anti d (le_max_left r s)) ((disc_anti d (le_max_right r s)).trans hs)
    have hψ (Z : TestOpenᵒᵖ ⥤ SSet.{u}) : Z.map ((disc d r).incl W ho).op ≫ Z.map ψ.op =
        Z.map (discIncl d (le_max_left r s)).op := (Z.map_comp _ _).symm
    refine ⟨max r s, le_max_left r s, l ≫ X.map ψ.op, ?_, ?_⟩
    · rw [reassoc_of% h₁, hψ]
    · rw [Category.assoc, p.naturality, reassoc_of% h₂, hψ]
  · -- The translation by `t` sends a small disc into `U`.
    have hO : IsOpen {x : Fin U.dim → ℝ | t + x ∈ U.domain} := U.isOpen.preimage (by fun_prop)
    obtain ⟨r, hr⟩ := exists_disc_subset hO (by simpa using ht)
    let τ : disc U.dim r ⟶ U := ofContDiffOn (U := disc U.dim r)
      (g := fun x : Fin U.dim → ℝ => t + x) (fun x hx => hr hx) (by fun_prop)
    obtain ⟨s, hs, l, h₁, h₂⟩ := (hasLiftingProperty_stalk_iff U.dim).mp (hp U.dim) r
      (h ≫ X.map τ.op) (b ≫ B.map τ.op) (by
        rw [Category.assoc, p.naturality, reassoc_of% w])
    -- The solution over the disc `D` of the stalk is pulled back to the open set `U ∩ (t + D)`.
    let D : Set (Fin U.dim → ℝ) := (disc U.dim s).domain
    have ho : IsOpen {x | x - t ∈ D} := (disc U.dim s).isOpen.preimage (by fun_prop)
    let σ : U.cut _ ho ⟶ disc U.dim s := ofContDiffOn (U := U.cut _ ho) (V := disc U.dim s)
      (g := fun x : Fin U.dim → ℝ => x - t) (fun x hx => hx.2) (by fun_prop)
    have hσ : σ ≫ discIncl U.dim hs ≫ τ = U.incl _ ho := by
      refine hom_ext fun (x : Fin U.dim → ℝ) hx => (ambient_apply _ hx).trans ?_
      refine .trans ?_ (ambient_apply _ hx).symm
      change t + (x - t) = x
      exact add_sub_cancel t x
    have hσ' (Z : TestOpenᵒᵖ ⥤ SSet.{u}) : Z.map τ.op ≫ Z.map (discIncl U.dim hs).op ≫
        Z.map σ.op = Z.map (U.incl _ ho).op := by
      rw [← hσ, op_comp, op_comp, Z.map_comp, Z.map_comp, Category.assoc]
    refine ⟨_, ho, ?_, l ≫ X.map σ.op, ?_, ?_⟩
    · exact (congrArg (· ∈ D) (sub_self t)).mpr (zero_mem_disc U.dim s)
    · rw [reassoc_of% h₁, hσ']
    · rw [Category.assoc, p.naturality, reassoc_of% h₂, hσ']

open HomotopicalAlgebra SSet.modelCategoryQuillen in
/-- **Local fibrations and the stalks.** The map `p : X ⟶ B` is a local fibration if and only if for
each `d` the map `p_d^* X ⟶ p_d^* B` of the stalks is a Kan fibration. This is the definition of
Section 4.2 of the paper. -/
theorem isLocalFibration_iff_fibration_stalk {p : X ⟶ B} :
    IsLocalFibration p ↔ ∀ d, Fibration ((stalk d).map p) := by
  simp only [IsLocalFibration, HasLocalHornFillers, hasLocalLifts_iff_stalk, fibration_iff]
  refine ⟨fun h d _ _ g hg => ?_, fun h n i d => h d _ (horn_ι_mem_J _ _)⟩
  simp only [J, MorphismProperty.iSup_iff] at hg
  obtain ⟨n, ⟨i⟩⟩ := hg
  exact h n i d

open HomotopicalAlgebra SSet.modelCategoryQuillen in
/-- A local fibration is a Kan fibration over the point. -/
theorem IsLocalFibration.fibration_point {p : X ⟶ B} (hp : IsLocalFibration p) :
    Fibration (p.app (op point)) := by
  rw [fibration_iff]
  intro _ _ g hg
  simp only [J, MorphismProperty.iSup_iff] at hg
  obtain ⟨n, ⟨i⟩⟩ := hg
  exact (hp n i).hasLiftingProperty_point

open HomotopicalAlgebra SSet.modelCategoryQuillen in
/-- A map which is a Kan fibration over each `U` is a local fibration. -/
theorem IsLocalFibration.of_fibration {p : X ⟶ B} (hp : ∀ U : TestOpen, Fibration (p.app (op U))) :
    IsLocalFibration p :=
  fun _ _ => .of_hasLiftingProperty fun U => have := hp U; inferInstance

end GlobalResolutions.SimplicialPresheaf
