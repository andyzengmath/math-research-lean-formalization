module

public import BanachK.ApproxColimit
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.Analysis.Normed.Module.Completion

/-!
# The category of Banach rings

A Banach ring is a complete normed ring such that `‖1‖ ≤ 1` and `‖a * b‖ ≤ ‖a‖ * ‖b‖`. The zero ring
is allowed. Morphisms are the unital ring homomorphisms `f` with `‖f x‖ ≤ ‖x‖`.

The category has filtered colimits, and every filtered colimit cocone is an approximate colimit in
the sense of `BanachK.ApproxColimit` (`BanachRing.approxColimit_of_isColimit`): the union of the
images of the stages is dense in the colimit, and the norm of the image of an element is the infimum
of its norms at later stages.

The colimit of a filtered system `F` is constructed in two steps. The colimit `RingColimit F` of the
underlying rings carries a ring seminorm, the infimum of the norms of the representatives of an
element. Its completion is the colimit of `F` in the category of Banach rings (`colimitCocone`,
`isColimitColimitCocone`).
-/

@[expose] public section

namespace BanachK

open CategoryTheory Limits

universe v u

/-- A complete normed ring with `‖1‖ ≤ 1`. The zero ring is allowed. -/
structure BanachRing : Type (u + 1) where
  /-- The underlying type. -/
  carrier : Type u
  [normedRing : NormedRing carrier]
  [completeSpace : CompleteSpace carrier]
  /-- The unit has norm at most `1`. -/
  norm_one_le : ‖(1 : carrier)‖ ≤ 1

namespace BanachRing

instance : CoeSort BanachRing.{u} (Type u) := ⟨carrier⟩

attribute [instance] normedRing completeSpace

/-- A unital ring homomorphism which does not increase norms. -/
@[ext]
structure Hom (E F : BanachRing.{u}) where
  /-- The underlying ring homomorphism. -/
  toRingHom : E →+* F
  /-- The homomorphism is short. -/
  norm_le : ∀ x, ‖toRingHom x‖ ≤ ‖x‖

instance : Category BanachRing.{u} where
  Hom := Hom
  id E := ⟨RingHom.id E, fun _ ↦ le_rfl⟩
  comp f g := ⟨g.toRingHom.comp f.toRingHom, fun x ↦ (g.norm_le _).trans (f.norm_le x)⟩

/-- The underlying ring of a Banach ring. -/
def toRingCat : BanachRing.{u} ⥤ RingCat.{u} where
  obj E := RingCat.of E
  map f := RingCat.ofHom f.toRingHom

section Hom

variable {E F G : BanachRing.{u}}

@[simp]
theorem id_toRingHom (E : BanachRing.{u}) : (𝟙 E : E ⟶ E).toRingHom = RingHom.id E := rfl

@[simp]
theorem comp_toRingHom (f : E ⟶ F) (g : F ⟶ G) :
    (f ≫ g).toRingHom = g.toRingHom.comp f.toRingHom := rfl

/-- Morphisms which agree on all elements are equal. -/
@[ext]
theorem hom_ext {f g : E ⟶ F} (h : ∀ x, f.toRingHom x = g.toRingHom x) : f = g :=
  Hom.ext (RingHom.ext h)

theorem continuous_toRingHom (f : E ⟶ F) : Continuous f.toRingHom :=
  AddMonoidHomClass.continuous_of_bound f.toRingHom 1 fun x ↦ by
    rw [one_mul]; exact f.norm_le x

/-- Isomorphisms of Banach rings preserve norms. -/
theorem norm_iso_hom_apply (e : E ≅ F) (x : E) : ‖e.hom.toRingHom x‖ = ‖x‖ := by
  refine (e.hom.norm_le x).antisymm ?_
  have h : e.inv.toRingHom (e.hom.toRingHom x) = x := congr(($e.hom_inv_id).toRingHom x)
  simpa only [h] using e.inv.norm_le (e.hom.toRingHom x)

end Hom

section Functor

variable {J : Type*} [Category* J] {F : J ⥤ BanachRing.{u}}

theorem map_comp_toRingHom (F : J ⥤ BanachRing.{u}) {i j k : J} (φ : i ⟶ j) (ψ : j ⟶ k) :
    (F.map (φ ≫ ψ)).toRingHom = (F.map ψ).toRingHom.comp (F.map φ).toRingHom := by
  rw [F.map_comp, comp_toRingHom]

/-- The maps of a cocone are compatible with the transition maps. -/
@[simp]
theorem cocone_w_toRingHom (c : Cocone F) {i j : J} (φ : i ⟶ j) :
    (Hom.toRingHom (F := c.pt) (c.ι.app j)).comp (F.map φ).toRingHom =
      Hom.toRingHom (F := c.pt) (c.ι.app i) :=
  congrArg Hom.toRingHom (c.w φ)

@[simp]
theorem cocone_w_apply (c : Cocone F) {i j : J} (φ : i ⟶ j) (x : F.obj i) :
    Hom.toRingHom (F := c.pt) (c.ι.app j) ((F.map φ).toRingHom x) =
      Hom.toRingHom (F := c.pt) (c.ι.app i) x :=
  DFunLike.congr_fun (cocone_w_toRingHom c φ) x

end Functor

section FilteredColimits

open UniformSpace (Completion)

variable {J : Type v} [SmallCategory J] [IsFiltered J]

section RingColimit

variable (F : J ⥤ BanachRing.{max v u})

/-- The filtered colimit of the underlying rings of a system of Banach rings. -/
def RingColimit : Type (max v u) := RingCat.FilteredColimits.colimit.{v, u} (F ⋙ toRingCat)

noncomputable instance : Ring (RingColimit F) :=
  inferInstanceAs (Ring (RingCat.FilteredColimits.colimit.{v, u} (F ⋙ toRingCat)))

namespace RingColimit

/-- The map from a stage to the colimit of the underlying rings. -/
noncomputable def ι (i : J) : F.obj i →+* RingColimit F :=
  ((RingCat.FilteredColimits.colimitCocone.{v, u} (F ⋙ toRingCat)).ι.app i).hom

variable {F}

theorem ι_map {i j : J} (φ : i ⟶ j) (a : F.obj i) :
    ι F j ((F.map φ).toRingHom a) = ι F i a :=
  congr($((RingCat.FilteredColimits.colimitCocone.{v, u} (F ⋙ toRingCat)).w φ) a)

/-- Every element of the colimit comes from a stage. -/
theorem exists_ι_eq (x : RingColimit F) : ∃ (i : J) (a : F.obj i), ι F i a = x :=
  Functor.ιColimitType_jointly_surjective _ x

/-- Elements with the same image in the colimit agree at a later stage. -/
theorem exists_map_eq {i j : J} {a : F.obj i} {b : F.obj j} (h : ι F i a = ι F j b) :
    ∃ (k : J) (φ : i ⟶ k) (ψ : j ⟶ k), (F.map φ).toRingHom a = (F.map ψ).toRingHom b := by
  let G : J ⥤ Type (max v u) := (F ⋙ toRingCat) ⋙ forget RingCat
  have h' : Types.FilteredColimit.Rel G ⟨i, a⟩ ⟨j, b⟩ := by
    rw [Types.FilteredColimit.rel_eq_eqvGen_colimitTypeRel]
    exact (G.ιColimitType_eq_iff a b).1 h
  exact h'

/-- Elements of two stages can be replaced by elements of a common later stage, with the same images
in the colimit and no larger norms. -/
theorem exists_common_stage {i j : J} (a : F.obj i) (b : F.obj j) :
    ∃ (k : J) (a' b' : F.obj k), ι F k a' = ι F i a ∧ ι F k b' = ι F j b ∧
      ‖a'‖ ≤ ‖a‖ ∧ ‖b'‖ ≤ ‖b‖ :=
  ⟨IsFiltered.max i j, (F.map (IsFiltered.leftToMax i j)).toRingHom a,
    (F.map (IsFiltered.rightToMax i j)).toRingHom b, ι_map _ a, ι_map _ b,
    (F.map _).norm_le a, (F.map _).norm_le b⟩

/-- The norms of the representatives of `x`. -/
def repNorms (x : RingColimit F) : Set ℝ := {r | ∃ (i : J) (a : F.obj i), ι F i a = x ∧ ‖a‖ = r}

theorem repNorms_nonempty (x : RingColimit F) : (repNorms x).Nonempty :=
  let ⟨i, a, ha⟩ := exists_ι_eq x
  ⟨‖a‖, i, a, ha, rfl⟩

theorem repNorms_bddBelow (x : RingColimit F) : BddBelow (repNorms x) :=
  ⟨0, by rintro _ ⟨i, a, -, rfl⟩; exact norm_nonneg a⟩

/-- The infimum of the norms of the representatives of `x`. -/
noncomputable def infNorm (x : RingColimit F) : ℝ := sInf (repNorms x)

theorem infNorm_ι_le {i : J} (a : F.obj i) : infNorm (ι F i a) ≤ ‖a‖ :=
  csInf_le (repNorms_bddBelow _) ⟨i, a, rfl, rfl⟩

theorem exists_norm_lt_of_infNorm_lt {x : RingColimit F} {r : ℝ} (h : infNorm x < r) :
    ∃ (i : J) (a : F.obj i), ι F i a = x ∧ ‖a‖ < r := by
  obtain ⟨_, ⟨i, a, ha, rfl⟩, hr⟩ := exists_lt_of_csInf_lt (repNorms_nonempty x) h
  exact ⟨i, a, ha, hr⟩

theorem le_infNorm {x : RingColimit F} {r : ℝ}
    (h : ∀ (i : J) (a : F.obj i), ι F i a = x → r ≤ ‖a‖) : r ≤ infNorm x :=
  le_csInf (repNorms_nonempty x) (by rintro _ ⟨i, a, ha, rfl⟩; exact h i a ha)

theorem infNorm_add_le (x y : RingColimit F) : infNorm (x + y) ≤ infNorm x + infNorm y := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨i, a, rfl, ha⟩ := exists_norm_lt_of_infNorm_lt (lt_add_of_pos_right (infNorm x)
    (half_pos hε))
  obtain ⟨j, b, rfl, hb⟩ := exists_norm_lt_of_infNorm_lt (lt_add_of_pos_right (infNorm y)
    (half_pos hε))
  obtain ⟨k, a', b', ha', hb', hna, hnb⟩ := exists_common_stage a b
  calc infNorm (ι F i a + ι F j b) = infNorm (ι F k (a' + b')) := by rw [map_add, ha', hb']
    _ ≤ ‖a' + b'‖ := infNorm_ι_le _
    _ ≤ ‖a'‖ + ‖b'‖ := norm_add_le _ _
    _ ≤ infNorm (ι F i a) + infNorm (ι F j b) + ε := by linarith

theorem infNorm_mul_le (x y : RingColimit F) : infNorm (x * y) ≤ infNorm x * infNorm y := by
  refine le_mul_of_forall_lt₀ fun r hr s hs ↦ ?_
  obtain ⟨i, a, rfl, ha⟩ := exists_norm_lt_of_infNorm_lt hr
  obtain ⟨j, b, rfl, hb⟩ := exists_norm_lt_of_infNorm_lt hs
  obtain ⟨k, a', b', ha', hb', hna, hnb⟩ := exists_common_stage a b
  calc infNorm (ι F i a * ι F j b) = infNorm (ι F k (a' * b')) := by rw [map_mul, ha', hb']
    _ ≤ ‖a' * b'‖ := infNorm_ι_le _
    _ ≤ ‖a'‖ * ‖b'‖ := norm_mul_le _ _
    _ ≤ r * s := mul_le_mul (hna.trans ha.le) (hnb.trans hb.le) (norm_nonneg _)
        ((norm_nonneg a).trans ha.le)

theorem infNorm_neg (x : RingColimit F) : infNorm (-x) = infNorm x := by
  have h : ∀ y : RingColimit F, infNorm (-y) ≤ infNorm y := fun y ↦
    le_infNorm fun i a ha ↦ by rw [← ha, ← map_neg, ← norm_neg a]; exact infNorm_ι_le _
  exact (h x).antisymm (by simpa using h (-x))

variable (F) in
/-- The seminorm on the colimit of the underlying rings. -/
noncomputable def seminorm : AddGroupSeminorm (RingColimit F) where
  toFun := infNorm
  map_zero' := by
    refine le_antisymm ?_ (le_infNorm fun _ a _ ↦ norm_nonneg a)
    let i : J := IsFiltered.nonempty.some
    rw [← map_zero (ι F i), ← norm_zero (E := F.obj i)]
    exact infNorm_ι_le _
  add_le' := infNorm_add_le
  neg' := infNorm_neg

noncomputable instance : SeminormedRing (RingColimit F) where
  __ := (inferInstance : Ring (RingColimit F))
  __ := (seminorm F).toSeminormedAddCommGroup
  norm_mul_le := infNorm_mul_le

theorem norm_def (x : RingColimit F) : ‖x‖ = infNorm x := rfl

theorem norm_ι_le {i : J} (a : F.obj i) : ‖ι F i a‖ ≤ ‖a‖ := infNorm_ι_le a

theorem norm_one_le : ‖(1 : RingColimit F)‖ ≤ 1 := by
  let i : J := IsFiltered.nonempty.some
  rw [← map_one (ι F i)]
  exact (norm_ι_le _).trans (F.obj i).norm_one_le

/-- The ring homomorphism from the colimit of the underlying rings given by a cocone. -/
noncomputable def desc (s : Cocone F) : RingColimit F →+* s.pt :=
  ((RingCat.FilteredColimits.colimitCoconeIsColimit.{v, u} (F ⋙ toRingCat)).desc
    (toRingCat.mapCocone s)).hom

theorem desc_ι (s : Cocone F) {i : J} (a : F.obj i) :
    desc s (ι F i a) = (s.ι.app i).toRingHom a :=
  congr($((RingCat.FilteredColimits.colimitCoconeIsColimit.{v, u} (F ⋙ toRingCat)).fac
    (toRingCat.mapCocone s) i) a)

theorem norm_desc_le (s : Cocone F) (x : RingColimit F) : ‖desc s x‖ ≤ ‖x‖ :=
  le_infNorm fun i a ha ↦ by rw [← ha, desc_ι]; exact (s.ι.app i).norm_le a

theorem continuous_desc (s : Cocone F) : Continuous (desc s) :=
  AddMonoidHomClass.continuous_of_bound (desc s) 1 fun x ↦ by
    rw [one_mul]; exact norm_desc_le s x

/-- The extension of `desc s` to the completion. -/
noncomputable def completionDesc (s : Cocone F) : Completion (RingColimit F) →+* s.pt :=
  Completion.extensionHom (desc s) (continuous_desc s)

theorem completionDesc_coe (s : Cocone F) (x : RingColimit F) : completionDesc s x = desc s x :=
  Completion.extensionHom_coe _ _ x

theorem continuous_completionDesc (s : Cocone F) : Continuous (completionDesc s) :=
  Completion.continuous_extension

theorem norm_completionDesc_le (s : Cocone F) (x : Completion (RingColimit F)) :
    ‖completionDesc s x‖ ≤ ‖x‖ := by
  induction x using Completion.induction_on with
  | hp => exact isClosed_le (continuous_completionDesc s).norm continuous_norm
  | ih x =>
    rw [completionDesc_coe, Completion.norm_coe]
    exact norm_desc_le s x

end RingColimit

/-- The cocone of a filtered system of Banach rings given by the completion of the colimit of the
underlying rings. -/
noncomputable def colimitCocone : Cocone F where
  pt :=
    { carrier := Completion (RingColimit F)
      norm_one_le := by
        rw [← Completion.coe_one, Completion.norm_coe]
        exact RingColimit.norm_one_le }
  ι :=
    { app := fun i ↦
        { toRingHom := Completion.coeRingHom.comp (RingColimit.ι F i)
          norm_le := fun a ↦ (Completion.norm_coe _).trans_le (RingColimit.norm_ι_le a) }
      naturality := fun _ _ φ ↦ hom_ext fun a ↦
        congrArg ((↑) : RingColimit F → Completion (RingColimit F)) (RingColimit.ι_map φ a) }

theorem norm_colimitCocone_ι {i : J} (a : F.obj i) :
    ‖((colimitCocone F).ι.app i).toRingHom a‖ = ‖RingColimit.ι F i a‖ :=
  Completion.norm_coe _

/-- The completion of the colimit of the underlying rings is a colimit of Banach rings. -/
noncomputable def isColimitColimitCocone : IsColimit (colimitCocone F) where
  desc s := ⟨RingColimit.completionDesc s, RingColimit.norm_completionDesc_le s⟩
  fac s i := hom_ext fun a ↦ (RingColimit.completionDesc_coe s _).trans (RingColimit.desc_ι s a)
  uniq s m hm := hom_ext fun x ↦ by
    induction x using Completion.induction_on with
    | hp => exact isClosed_eq (continuous_toRingHom m) (RingColimit.continuous_completionDesc s)
    | ih x =>
      obtain ⟨i, a, rfl⟩ := RingColimit.exists_ι_eq x
      refine Eq.trans ?_ ((RingColimit.completionDesc_coe s _).trans (RingColimit.desc_ι s a)).symm
      rw [← hm i]
      rfl

/-- The completion of the colimit of the underlying rings is an approximate colimit. -/
theorem approxColimit_colimitCocone :
    ApproxColimit (B := (colimitCocone F).pt) (fun i ↦ F.obj i) (fun _ _ φ ↦ (F.map φ).toRingHom)
      (fun i ↦ ((colimitCocone F).ι.app i).toRingHom) where
  map_map _ _ _ φ ψ x := (DFunLike.congr_fun (map_comp_toRingHom F φ ψ) x).symm
  to_map _ _ φ x := cocone_w_apply (colimitCocone F) φ x
  norm_map_le _ _ φ x := (F.map φ).norm_le x
  norm_to_le i x := ((colimitCocone F).ι.app i).norm_le x
  exists_near b ε hε := by
    obtain ⟨y, hy⟩ := Metric.denseRange_iff.1 Completion.denseRange_coe b ε hε
    obtain ⟨i, a, rfl⟩ := RingColimit.exists_ι_eq y
    exact ⟨i, a, by rw [← dist_eq_norm, dist_comm]; exact hy⟩
  exists_norm_lt {i} x ε hx := by
    rw [norm_colimitCocone_ι, RingColimit.norm_def] at hx
    obtain ⟨j, b, hb, hbε⟩ := RingColimit.exists_norm_lt_of_infNorm_lt hx
    obtain ⟨k, φ, ψ, h⟩ := RingColimit.exists_map_eq hb.symm
    exact ⟨k, φ, by rw [h]; exact ((F.map ψ).norm_le b).trans_lt hbε⟩

end RingColimit

/-- A filtered colimit of Banach rings is an approximate colimit of the underlying normed rings. -/
theorem approxColimit_of_isColimit {F : J ⥤ BanachRing.{max v u}} {c : Cocone F}
    (hc : IsColimit c) :
    ApproxColimit (B := c.pt) (fun i ↦ F.obj i) (fun _ _ φ ↦ (F.map φ).toRingHom)
      (fun i ↦ (c.ι.app i).toRingHom) := by
  have h := approxColimit_colimitCocone F
  let e := hc.coconePointUniqueUpToIso (isColimitColimitCocone F)
  have he : ∀ (i : J) (x : F.obj i), e.hom.toRingHom ((c.ι.app i).toRingHom x) =
      ((colimitCocone F).ι.app i).toRingHom x := fun i x ↦ by
    rw [← hc.comp_coconePointUniqueUpToIso_hom (isColimitColimitCocone F) i]; rfl
  exact {
    map_map := h.map_map
    to_map := fun _ _ φ x ↦ cocone_w_apply c φ x
    norm_map_le := h.norm_map_le
    norm_to_le := fun i x ↦ (c.ι.app i).norm_le x
    exists_near := fun b ε hε ↦ by
      obtain ⟨i, x, hx⟩ := h.exists_near (e.hom.toRingHom b) hε
      exact ⟨i, x, by rwa [← norm_iso_hom_apply e, map_sub, he]⟩
    exists_norm_lt := fun x ε hx ↦
      h.exists_norm_lt x (by rwa [← he, norm_iso_hom_apply e]) }

/-- The category of Banach rings has filtered colimits. -/
instance : HasColimitsOfShape J BanachRing.{max v u} where
  has_colimit F := ⟨⟨⟨colimitCocone F, isColimitColimitCocone F⟩⟩⟩

end FilteredColimits

end BanachRing

end BanachK
