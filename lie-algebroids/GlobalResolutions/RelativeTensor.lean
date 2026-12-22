module

public import GlobalResolutions.ChainTensor
public import GlobalResolutions.EpicPullback
public import GlobalResolutions.FieldSplitting
public import GlobalResolutions.RelativeCorner
public import GlobalResolutions.ResolvedMapping

@[expose] public section

/-!
# The relative cotensor calculation

The strict augmentation in Theorem 5.2 is tested on unbounded complexes.
Over the ground field the acyclic kernel splits off and admits a contraction.
After tensoring, the comparison to the matching pullback is a base change
of the restriction on this summand. The constant-anchor squares express the
second base change, including the case of a zero matching complex of forms.
-/

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u v w t

namespace GlobalResolutions.Relative

variable {k : Type u} [Field k]
  {X Y A B : ChainComplex (ModuleCat.{u} k) ℤ}

/-- The boundary restriction `q` need only be epic. The total tensor
uses direct sums in all integer degrees. -/
theorem tensor_corner (p : X ⟶ Y) (q : A ⟶ B) [Epi p] [QuasiIso p] [Epi q] :
    Epi (corner (tensorRestriction q) p) ∧ QuasiIso (corner (tensorRestriction q) p) := by
  obtain ⟨⟨s, r, sp, ir, decomp⟩, ⟨h⟩⟩ := field_splitting p
  obtain ⟨ha⟩ := tensorBy_contractible A h
  obtain ⟨hb⟩ := tensorBy_contractible B h
  have := tensorRestriction_epi (kernel p) q
  have := quasiIso_of_contractible ((tensorRestriction q).app (kernel p)) ha hb
  exact epic_pullback (split_corner (tensorRestriction q) (kernel.condition p) sp ir decomp)

variable {C : Type v} [Category.{w} C]
  {S : C ⥤ ChainComplex (ModuleCat.{u} k) ℤ}
  {T : ChainComplex (ModuleCat.{u} k) ℤ}
  {ρ : S ⟶ (Functor.const C).obj T} {L M : C ⥤ C}

/-- A restriction of constant-anchor cotensors. The unit of the boundary
parameters is the restriction of the unit of the cell parameters. The
squares concern objects and the indicated projection, before any lifting. -/
structure Restriction (S : C ⥤ ChainComplex (ModuleCat.{u} k) ℤ)
    (ρ : S ⟶ (Functor.const C).obj T) {L M : C ⥤ C} (δ : L ⟶ M) where
  cellForms : ChainComplex (ModuleCat.{u} k) ℤ
  boundaryForms : ChainComplex (ModuleCat.{u} k) ℤ
  unit : HomologicalComplex.tensorUnit (ModuleCat.{u} k) (.down ℤ) ⟶ cellForms
  restrict : cellForms ⟶ boundaryForms
  cell : AnchorSquare S ρ L (tensorBy cellForms) ((tensorUnitMap unit).app T)
  matching : AnchorSquare S ρ M (tensorBy boundaryForms) ((tensorUnitMap (unit ≫ restrict)).app T)
  compatible : ∀ Z, S.map (δ.app Z) ≫ matching.incl.app Z =
    cell.incl.app Z ≫ (tensorRestriction restrict).app (S.obj Z)

namespace Restriction

variable {δ : L ⟶ M}

/-- Relative preservation follows from the complex of forms and the
underlying pullbacks. Only the pullback defining this comparison has to
be preserved by the section functor. -/
theorem comparison (model : Restriction S ρ δ) {U V : C} (p : U ⟶ V)
    [HasPullback (M.map p) (δ.app V)] [PreservesLimit (cospan (M.map p) (δ.app V)) S]
    [Epi (S.map p)] [QuasiIso (S.map p)] [Epi model.restrict] :
    Epi (S.map (corner δ p)) ∧ QuasiIso (S.map (corner δ p)) := by
  obtain ⟨f, h⟩ := change_base (tensorRestriction model.restrict) (S.map p)
    (l := S.map (corner δ p)) (model.cell.naturality p) (model.matching.naturality p)
    (model.compatible U) (model.compatible V)
    (S.map_isPullback (IsPullback.of_hasPullback (M.map p) (δ.app V)))
    (by rw [← S.map_comp, corner_fst]) (by rw [← S.map_comp, corner_snd])
  obtain ⟨hep, hq⟩ := tensor_corner (S.map p) model.restrict
  exact epic_pullback h

end Restriction

variable {Q : C} {D : Frame.{v,w,t} Q}

/-- Apply the comparison to all boundary dimensions in a strict frame. -/
theorem relative_preserves [HasPullbacks C] [PreservesLimitsOfShape WalkingCospan S]
    (models : ∀ n, Restriction S ρ (D.restrict n))
    (extend : ∀ n, Epi (models n).restrict) :
    D.RelativePreserves (trivialFibrations S) := by
  intro U V p hp n
  have : Epi (S.map p) := HomologicalComplex.epi_of_epi_f _ hp.2
  have : QuasiIso (S.map p) := hp.1
  have := extend n
  obtain ⟨hep, hq⟩ := (models n).comparison p
  change trivialFibrations S (corner (D.restrict n) p)
  exact ⟨hq, fun i => inferInstanceAs (Epi ((S.map (corner (D.restrict n) p)).f i))⟩

end GlobalResolutions.Relative
