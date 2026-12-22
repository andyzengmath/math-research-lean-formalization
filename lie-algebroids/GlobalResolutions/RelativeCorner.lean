module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

@[expose] public section

/-!
# The comparison map of a naturality square

A splitting of the vertical map identifies the comparison to the pullback
with a base change of the transformation on the kernel. Pulling the two
functors back along a fixed anchor gives a second base change. Both statements
refer to the actual comparison arrows, so they can be applied before choosing
any coordinates on a cotensor.
-/

open CategoryTheory CategoryTheory.Limits

noncomputable section

namespace GlobalResolutions.Relative

variable {C D : Type*} [Category* C] [Category* D]
  {F G : C ⥤ D} {X Y : C}

/-- The arrow to the pullback in the naturality square for `p`. -/
def corner (φ : F ⟶ G) (p : X ⟶ Y) [HasPullback (G.map p) (φ.app Y)] :
    F.obj X ⟶ pullback (G.map p) (φ.app Y) :=
  pullback.lift (φ.app X) (F.map p) (φ.naturality p).symm

@[reassoc (attr := simp)]
theorem corner_fst (φ : F ⟶ G) (p : X ⟶ Y) [HasPullback (G.map p) (φ.app Y)] :
    corner φ p ≫ pullback.fst _ _ = φ.app X :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem corner_snd (φ : F ⟶ G) (p : X ⟶ Y) [HasPullback (G.map p) (φ.app Y)] :
    corner φ p ≫ pullback.snd _ _ = F.map p :=
  pullback.lift_snd _ _ _

section Split

variable [Preadditive C] [Preadditive D] [F.Additive] [G.Additive]
  {K : C} {p : X ⟶ Y} {i : K ⟶ X} {r : X ⟶ K} {s : Y ⟶ X}

private theorem recompose (split : r ≫ i + p ≫ s = 𝟙 X) (H : C ⥤ D) [H.Additive]
    {T : D} (x : T ⟶ H.obj X) :
    (x ≫ H.map r) ≫ H.map i + (x ≫ H.map p) ≫ H.map s = x := by
  rw [Category.assoc, Category.assoc, ← H.map_comp, ← H.map_comp,
    ← Preadditive.comp_add, ← H.map_add, split, H.map_id, Category.comp_id]

private theorem cross_zero (sp : s ≫ p = 𝟙 Y) (ir : i ≫ r = 𝟙 K)
    (split : r ≫ i + p ≫ s = 𝟙 X) : s ≫ r = 0 := by
  have h := congrArg (fun z => s ≫ z) split
  simp only [Preadditive.comp_add, ← Category.assoc, sp,
    Category.id_comp, Category.comp_id, add_eq_right] at h
  simpa only [Category.assoc, ir, Category.comp_id, zero_comp] using
    congrArg (fun z => z ≫ r) h

/-- Project both sides of the comparison to the kernel summand. The
complementary summand is transported identically. -/
theorem split_corner (φ : F ⟶ G) (ip : i ≫ p = 0) (sp : s ≫ p = 𝟙 Y)
    (ir : i ≫ r = 𝟙 K) (split : r ≫ i + p ≫ s = 𝟙 X)
    [HasPullback (G.map p) (φ.app Y)] :
    IsPullback (corner φ p) (F.map r) (pullback.fst _ _ ≫ G.map r) (φ.app K) := by
  have sr := cross_zero sp ir split
  refine IsPullback.mk' ?_ ?_ ?_
  · rw [← Category.assoc, corner_fst, φ.naturality]
  · intro T u v hc hr
    have hp : u ≫ F.map p = v ≫ F.map p := by
      rw [← corner_snd φ p, ← Category.assoc, hc, Category.assoc]
    exact (recompose split F u).symm.trans (by rw [hp, hr, recompose split])
  · intro T a b w
    let d := a ≫ pullback.snd (G.map p) (φ.app Y)
    let c := a ≫ pullback.fst (G.map p) (φ.app Y)
    have wr : c ≫ G.map r = b ≫ φ.app K := by simpa only [c, Category.assoc] using w
    have wp : c ≫ G.map p = d ≫ φ.app Y := by
      simp only [c, d, Category.assoc, pullback.condition]
    refine ⟨b ≫ F.map i + d ≫ F.map s, ?_, ?_⟩
    · apply pullback.hom_ext
      · rw [Category.assoc, corner_fst, Preadditive.add_comp, Category.assoc,
          Category.assoc, φ.naturality, φ.naturality, ← Category.assoc, ← Category.assoc,
          ← wr, ← wp]
        exact recompose split G c
      · rw [Category.assoc, corner_snd, Preadditive.add_comp, Category.assoc,
          Category.assoc, ← F.map_comp, ← F.map_comp, ip, sp, F.map_zero,
          comp_zero, F.map_id, Category.comp_id, zero_add]
    · rw [Preadditive.add_comp, Category.assoc, Category.assoc, ← F.map_comp,
        ← F.map_comp, ir, sr, F.map_zero, comp_zero, F.map_id, Category.comp_id, add_zero]

end Split

/-! ## Change of base along the anchor -/

/-- Forget the base component in both the cell and the matching object.
The two horizontal squares for `p` are pullbacks. The induced map of the
two comparison arrows is then a pullback as well. The object `P` can be
the image of a strict pullback, without an equality of chosen limits. -/
theorem change_base (φ : F ⟶ G) (p : X ⟶ Y)
    [HasPullback (G.map p) (φ.app Y)]
    {A B A' B' P : D} {a : A ⟶ A'} {b : B ⟶ B'}
    {x : A ⟶ F.obj X} {y : A' ⟶ F.obj Y}
    {u : B ⟶ G.obj X} {v : B' ⟶ G.obj Y}
    {d : A ⟶ B} {e : A' ⟶ B'} {f : P ⟶ B} {g : P ⟶ A'} {l : A ⟶ P}
    (cell : IsPullback a x y (F.map p)) (matching : IsPullback b u v (G.map p))
    (dx : d ≫ u = x ≫ φ.app X) (ey : e ≫ v = y ≫ φ.app Y)
    (target : IsPullback f g b e) (lf : l ≫ f = d) (lg : l ≫ g = a) :
    ∃ t : P ⟶ pullback (G.map p) (φ.app Y), IsPullback l x t (corner φ p) := by
  have compatible : (f ≫ u) ≫ G.map p = (g ≫ y) ≫ φ.app Y := by
    rw [Category.assoc, ← matching.w, ← Category.assoc, target.w, Category.assoc,
      ey, Category.assoc]
  let t := pullback.lift (f ≫ u) (g ≫ y) compatible
  have tf : t ≫ pullback.fst _ _ = f ≫ u := pullback.lift_fst _ _ _
  have tg : t ≫ pullback.snd _ _ = g ≫ y := pullback.lift_snd _ _ _
  have right : IsPullback g t y (pullback.snd (G.map p) (φ.app Y)) := by
    apply IsPullback.of_bot _ tg.symm (IsPullback.of_hasPullback _ _).flip
    rw [tf, ← ey]
    exact target.flip.paste_vert matching
  refine ⟨t, IsPullback.of_right ?_ ?_ right⟩
  · rw [lg, corner_snd]
    exact cell
  · apply pullback.hom_ext
    · rw [Category.assoc, tf, ← Category.assoc, lf, dx, Category.assoc, corner_fst]
    · rw [Category.assoc, tg, ← Category.assoc, lg, cell.w, Category.assoc, corner_snd]

/-- A cotensor has an underlying pullback over the anchor. The map `e`
extends elements of the anchor complex to constant parameters. -/
structure AnchorSquare (S : C ⥤ D) {T : D} (ρ : S ⟶ (Functor.const C).obj T)
    (L : C ⥤ C) (H : D ⥤ D) (e : T ⟶ H.obj T) where
  incl : L ⋙ S ⟶ S ⋙ H
  square : ∀ Y, IsPullback (incl.app Y) (ρ.app (L.obj Y)) (H.map (ρ.app Y)) e

namespace AnchorSquare

variable {S : C ⥤ D} {T : D} {ρ : S ⟶ (Functor.const C).obj T}
  {L : C ⥤ C} {H : D ⥤ D} {e : T ⟶ H.obj T}
  (sq : AnchorSquare S ρ L H e)

theorem anchor_natural {X Y : C} (p : X ⟶ Y) : S.map p ≫ ρ.app Y = ρ.app X :=
  (ρ.naturality p).trans (Category.comp_id _)

/-- The forgetful map from an anchored cotensor to a tensor is cartesian. -/
theorem naturality (p : X ⟶ Y) :
    IsPullback (S.map (L.map p)) (sq.incl.app X) (sq.incl.app Y) (H.map (S.map p)) := by
  apply IsPullback.of_right _ (sq.incl.naturality p) (sq.square Y).flip
  rw [Functor.comp_map, Functor.comp_map, anchor_natural, ← H.map_comp, anchor_natural]
  exact (sq.square X).flip

include sq in
/-- A split monic anchor stays monic in every cotensor. -/
theorem mono_anchor (Z : C) [IsSplitMono (ρ.app Z)] : Mono (ρ.app (L.obj Z)) :=
  (sq.square Z).mono_snd_of_mono

end AnchorSquare

end GlobalResolutions.Relative
