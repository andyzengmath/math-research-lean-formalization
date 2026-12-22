module

public import GlobalResolutions.EmptyChains
public import GlobalResolutions.OverCotensor
public import GlobalResolutions.OverLifting
public import GlobalResolutions.RelativeTensor
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Connected

@[expose] public section

/-!
# Constant-anchor tensor products in the slice of complexes

This instantiates the two pullback squares and their compatibility on
the category of all complexes equipped with a map to a fixed complex.
The tensor factors can be unbounded. The unit of the parameter complex
is a cycle represented by a chain map out of the ground field.
-/

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace GlobalResolutions.Relative.OverCotensor

variable {k : Type u} [Field k] {A B : ChainComplex (ModuleCat.{u} k) ℤ}
  (T : ChainComplex (ModuleCat.{u} k) ℤ)
  (η : HomologicalComplex.tensorUnit (ModuleCat.{u} k) (.down ℤ) ⟶ A)

/-- Pull the tensor of the anchor back along the constant extension of `T`. -/
def cotensor : Over T ⥤ Over T :=
  functor (tensorBy A) ((tensorUnitMap η).app T)

/-- A map of parameters transports the distinguished cycle as well. -/
def restriction (q : A ⟶ B) : cotensor T η ⟶ cotensor T (η ≫ q) :=
  restrict ((tensorUnitMap η).app T) (tensorRestriction q)
    (NatTrans.congr_app (tensorUnitMap_comp η q) T)

/-- The underlying complex and its anchor have the required universal
property, including the comparison of restriction with the tensor factors. -/
def restrictionModel (q : A ⟶ B) :
    Restriction (Over.forget T) (anchor T) (restriction T η q) where
  cellForms := A
  boundaryForms := B
  unit := η
  restrict := q
  cell := square (tensorBy A) ((tensorUnitMap η).app T)
  matching := square (tensorBy B) ((tensorUnitMap (η ≫ q)).app T)
  compatible := restrict_incl ((tensorUnitMap η).app T) (tensorRestriction q)
    (NatTrans.congr_app (tensorUnitMap_comp η q) T)

/-- The relative cotensor lemma for complexes with arbitrary anchor.
The only condition on the restriction of parameter complexes is
degreewise surjectivity. -/
theorem relative {X Y : Over T} (p : X ⟶ Y) (hp : trivialFibrations (Over.forget T) p)
    (q : A ⟶ B) [Epi q] :
    trivialFibrations (Over.forget T) (corner (restriction T η q) p) := by
  have : Epi ((Over.forget T).map p) := HomologicalComplex.epi_of_epi_f _ hp.2
  have : QuasiIso ((Over.forget T).map p) := hp.1
  have : Epi (restrictionModel T η q).restrict := inferInstanceAs (Epi q)
  obtain ⟨hep, hq⟩ := (restrictionModel T η q).comparison p
  exact ⟨hq, fun i =>
    inferInstanceAs (Epi (((Over.forget T).map (corner (restriction T η q) p)).f i))⟩

/-- For an injectively anchored degree-zero target, evaluation gives the
inverse to constant extension in the slice. No connectedness condition
on the parameters is used. -/
def constantIso (Z : Over T)
    (v : A ⟶ HomologicalComplex.tensorUnit (ModuleCat.{u} k) (.down ℤ))
    (hv : η ≫ v = 𝟙 _)
    (hZ : ∀ i : ℤ, i ≠ 0 → IsZero (Z.left.X i))
    (hT : ∀ i : ℤ, i ≠ 0 → IsZero (T.X i)) (hinj : Mono (Z.hom.f 0)) :
    Z ≅ (cotensor T η).obj Z :=
  let sq := square (tensorBy A) ((tensorUnitMap η).app T)
  Over.isoMk (sq.constantIso Z v hv hZ hT hinj) (sq.constantMap_anchor Z)

/-- An empty parameter complex gives the terminal object over `T`,
even if the original anchor is far from surjective. -/
def emptyTerminal (X : Over T) (hA : IsZero A) :
    IsTerminal ((cotensor T η).obj X) := by
  let Y := (cotensor T η).obj X
  have : IsIso Y.hom :=
    (square (tensorBy A) ((tensorUnitMap η).app T)).empty_anchor_iso X hA
  let i : Y ≅ Over.mk (𝟙 T) := Over.isoMk (asIso Y.hom) (Category.comp_id _)
  exact Over.mkIdTerminal.ofIso i.symm

/-- An epic quasi-isomorphism of complexes over the field admits a chain
section. The lift into its domain is automatically over the target. -/
theorem field_lifts (Q : Over T) :
    LiftsAgainst Q (trivialFibrations (Over.forget T)) := by
  apply (over_lifts_iff Q).mpr
  intro X Y p hp a
  change QuasiIso p ∧ ∀ i, Epi (p.f i) at hp
  have : Epi p := HomologicalComplex.epi_of_epi_f _ hp.2
  have : QuasiIso p := hp.1
  obtain ⟨⟨s, _, sp, _, _⟩, _⟩ := field_splitting p
  exact ⟨a ≫ s, by rw [Category.assoc, sp, Category.comp_id]⟩

/-- Solve both restriction conditions with the same anchored chain map. -/
theorem lift {Q X Y : Over T} (p : X ⟶ Y) (hp : trivialFibrations (Over.forget T) p)
    (q : A ⟶ B) [Epi q]
    (b : Q ⟶ (cotensor T (η ≫ q)).obj X) (c : Q ⟶ (cotensor T η).obj Y)
    (comm : b ≫ (cotensor T (η ≫ q)).map p = c ≫ (restriction T η q).app Y) :
    ∃ l : Q ⟶ (cotensor T η).obj X, l ≫ (restriction T η q).app X = b ∧
      l ≫ (cotensor T η).map p = c := by
  obtain ⟨l, h⟩ := field_lifts T Q _ (relative T η p hp q) (pullback.lift b c comm)
  refine ⟨l, ?_, ?_⟩
  · rw [← corner_fst (restriction T η q) p, ← Category.assoc, h, pullback.lift_fst]
  · rw [← corner_snd (restriction T η q) p, ← Category.assoc, h, pullback.lift_snd]

end GlobalResolutions.Relative.OverCotensor
