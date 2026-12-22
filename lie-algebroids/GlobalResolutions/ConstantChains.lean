module

public import GlobalResolutions.ChainTensor
public import GlobalResolutions.FieldSplitting
public import GlobalResolutions.RelativeCorner

@[expose] public section

/-!
# Constant extension for anchored chain complexes

For a degree-zero object with monic anchor, constant extension to the
cotensor is an isomorphism. Every vertex evaluation gives its inverse.
The construction uses the pullback square of the given cotensor.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace GlobalResolutions.Relative

/-- Tensoring by the complex `k[0]` identifies naturally with the identity. -/
def tensorUnitNatIso (k : Type u) [Field k] :
    𝟭 (ChainComplex (ModuleCat.{u} k) ℤ) ≅
      tensorBy (HomologicalComplex.tensorUnit (ModuleCat.{u} k) (.down ℤ)) :=
  NatIso.ofComponents (fun K => (HomologicalComplex.rightUnitor K).symm)
    (fun f => (tensorUnitInclusion k).naturality f)

variable {k : Type u} [Field k] {A T : ChainComplex (ModuleCat.{u} k) ℤ}
  {u : HomologicalComplex.tensorUnit (ModuleCat.{u} k) (.down ℤ) ⟶ A}

/-- Evaluate the parameter factor and remove the copy of `k[0]`. -/
def tensorEvaluation (v : A ⟶ HomologicalComplex.tensorUnit (ModuleCat.{u} k) (.down ℤ)) :
    tensorBy A ⟶ 𝟭 (ChainComplex (ModuleCat.{u} k) ℤ) :=
  tensorRestriction v ≫ (tensorUnitNatIso k).inv

theorem tensorUnitMap_evaluation
    {v : A ⟶ HomologicalComplex.tensorUnit (ModuleCat.{u} k) (.down ℤ)}
    (hv : u ≫ v = 𝟙 _) (K : ChainComplex (ModuleCat.{u} k) ℤ) :
    (tensorUnitMap u).app K ≫ (tensorEvaluation v).app K = 𝟙 K := by
  have hid : tensorRestriction (𝟙 (HomologicalComplex.tensorUnit (ModuleCat.{u} k) (.down ℤ))) =
      𝟙 _ := (tensorBifunctor k).map_id _
  have h : tensorUnitMap u ≫ tensorEvaluation v = 𝟙 _ := by
    rw [tensorEvaluation, ← Category.assoc, tensorUnitMap_comp, hv, tensorUnitMap, hid,
      Category.comp_id]
    exact (tensorUnitNatIso k).hom_inv_id
  exact NatTrans.congr_app h K

namespace AnchorSquare

variable {C : Type*} [Category* C] {S : C ⥤ ChainComplex (ModuleCat.{u} k) ℤ}
  {ρ : S ⟶ (Functor.const C).obj T} {L : C ⥤ C}
  (sq : AnchorSquare S ρ L (tensorBy A) ((tensorUnitMap u).app T)) (Z : C)

/-- Lift the constant tensor and the original anchor to the given cotensor. -/
def constantMap : S.obj Z ⟶ S.obj (L.obj Z) :=
  (sq.square Z).lift ((tensorUnitMap u).app (S.obj Z)) (ρ.app Z)
    ((tensorUnitMap u).naturality (ρ.app Z)).symm

@[reassoc (attr := simp)]
theorem constantMap_incl :
    sq.constantMap Z ≫ sq.incl.app Z = (tensorUnitMap u).app (S.obj Z) :=
  (sq.square Z).lift_fst _ _ _

@[reassoc (attr := simp)]
theorem constantMap_anchor : sq.constantMap Z ≫ ρ.app (L.obj Z) = ρ.app Z :=
  (sq.square Z).lift_snd _ _ _

variable (v : A ⟶ HomologicalComplex.tensorUnit (ModuleCat.{u} k) (.down ℤ))

/-- Evaluation on the first projection of the anchored cotensor. -/
def evaluate : S.obj (L.obj Z) ⟶ S.obj Z :=
  sq.incl.app Z ≫ (tensorEvaluation v).app (S.obj Z)

theorem constantMap_evaluate (hv : u ≫ v = 𝟙 _) :
    sq.constantMap Z ≫ sq.evaluate Z v = 𝟙 (S.obj Z) := by
  rw [evaluate, ← Category.assoc, constantMap_incl, tensorUnitMap_evaluation hv]

theorem evaluate_anchor (hv : u ≫ v = 𝟙 _) :
    sq.evaluate Z v ≫ ρ.app Z = ρ.app (L.obj Z) := by
  have natural : (tensorEvaluation v).app (S.obj Z) ≫ ρ.app Z =
      (tensorBy A).map (ρ.app Z) ≫ (tensorEvaluation v).app T :=
    ((tensorEvaluation v).naturality (ρ.app Z)).symm
  rw [evaluate, Category.assoc, natural, ← Category.assoc, (sq.square Z).w,
    Category.assoc, tensorUnitMap_evaluation hv]
  exact Category.comp_id (ρ.app (L.obj Z))

/-- For a monic anchor between degree-zero complexes, constant extension
is invertible on the underlying complexes. -/
@[simps hom inv]
def constantIso (hv : u ≫ v = 𝟙 _)
    (hZ : ∀ i : ℤ, i ≠ 0 → IsZero ((S.obj Z).X i))
    (hT : ∀ i : ℤ, i ≠ 0 → IsZero (T.X i)) (hinj : Mono ((ρ.app Z).f 0)) :
    S.obj Z ≅ S.obj (L.obj Z) where
  hom := sq.constantMap Z
  inv := sq.evaluate Z v
  hom_inv_id := sq.constantMap_evaluate Z v hv
  inv_hom_id := by
    have := degreeZero_splitMono (ρ.app Z) hZ hT hinj
    have := sq.mono_anchor Z
    rw [← cancel_mono (ρ.app (L.obj Z)), Category.assoc, constantMap_anchor,
      sq.evaluate_anchor Z v hv, Category.id_comp]

/-- All evaluations giving a retraction of the constant cycle agree on the cotensor. -/
theorem evaluate_independent (hv : u ≫ v = 𝟙 _)
    (v' : A ⟶ HomologicalComplex.tensorUnit (ModuleCat.{u} k) (.down ℤ)) (hv' : u ≫ v' = 𝟙 _)
    (hZ : ∀ i : ℤ, i ≠ 0 → IsZero ((S.obj Z).X i))
    (hT : ∀ i : ℤ, i ≠ 0 → IsZero (T.X i)) (hinj : Mono ((ρ.app Z).f 0)) :
    sq.evaluate Z v = sq.evaluate Z v' := by
  have := degreeZero_splitMono (ρ.app Z) hZ hT hinj
  rw [← cancel_mono (ρ.app Z), sq.evaluate_anchor Z v hv, sq.evaluate_anchor Z v' hv']

end AnchorSquare

end GlobalResolutions.Relative
