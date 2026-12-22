module

public import GlobalResolutions.OverCotensor

@[expose] public section

/-!
# Limits of pullbacks over a common anchor

The point and each leg of the cone are pullbacks along maps out of T.
Their other two corners form limit cones. The lift of a cone in the
slice uses the anchor of its vertex, even for a disconnected index.
-/

open CategoryTheory CategoryTheory.Limits

noncomputable section

namespace GlobalResolutions.Relative.OverCotensor

variable {C J : Type*} [Category* C] [Category* J] {T : C}
  {A B : J ⥤ C} {D : J ⥤ Over T} {a : Cone A} {b : Cone B}

/-- Given limits on the two varying corners, form the limit over T
by pulling back the induced map between these limits. -/
def isLimitOfPullbacks (ha : IsLimit a) (hb : IsLimit b)
    (s : Cone D) (incl : D ⋙ Over.forget T ⟶ A)
    (p : a.pt ⟶ b.pt) (e : T ⟶ b.pt) (i : s.pt.left ⟶ a.pt)
    (sq : IsPullback i s.pt.hom p e)
    (f : ∀ j, A.obj j ⟶ B.obj j)
    (legs : ∀ j, IsPullback (incl.app j) (D.obj j).hom (f j) (e ≫ b.π.app j))
    (hp : ∀ j, p ≫ b.π.app j = a.π.app j ≫ f j)
    (hi : ∀ j, (s.π.app j).left ≫ incl.app j = i ≫ a.π.app j) : IsLimit s := by
  apply IsLimit.ofExistsUnique
  intro d
  let c := (Cone.postcompose incl).obj ((Over.forget T).mapCone d)
  let u : d.pt.left ⟶ a.pt := ha.lift c
  have fac (j : J) : u ≫ a.π.app j = (d.π.app j).left ≫ incl.app j := ha.fac c j
  have he : u ≫ p = d.pt.hom ≫ e := by
    apply hb.hom_ext
    intro j
    rw [Category.assoc, hp, ← Category.assoc, fac, Category.assoc, (legs j).w,
      ← Category.assoc, Over.w, Category.assoc]
    rfl
  let l : d.pt ⟶ s.pt := Over.homMk (sq.lift u d.pt.hom he) (sq.lift_snd _ _ _)
  have hl : l.left ≫ i = u := sq.lift_fst _ _ _
  refine ⟨l, ?_, ?_⟩
  · intro j
    apply Over.OverMorphism.ext
    apply (legs j).hom_ext
    · rw [Over.comp_left, Category.assoc, hi, ← Category.assoc, hl, fac]
    · rw [Over.w, Over.w]
  · intro m hm
    apply Over.OverMorphism.ext
    apply sq.hom_ext
    · rw [hl]
      apply ha.hom_ext
      intro j
      rw [Category.assoc, ← hi, ← Category.assoc, ← Over.comp_left, hm, fac]
    · rw [Over.w, Over.w]

end GlobalResolutions.Relative.OverCotensor
