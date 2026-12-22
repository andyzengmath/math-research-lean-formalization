module

public import GlobalResolutions.AnchorPreservation
public import GlobalResolutions.StrictMatching
public import GlobalResolutions.TensorMono

@[expose] public section

/-!
# Mapping spaces of anchored real chain complexes

The simplicial mapping spaces here use the polynomial forms and the
constant-anchor pullbacks. Every complex over the field lifts against
epic quasi-isomorphisms. Thus no condition on a representing object is
needed in this category.
-/

open CategoryTheory CategoryTheory.Limits Opposite
open GlobalResolutions.Relative
open scoped Simplicial

noncomputable section

namespace GlobalResolutions.Poly

variable {T : ChainComplex (ModuleCat.{0} ℝ) ℤ} {Q Y Z : Over T}

/-- The mapping space to the resolved object for a strict diagram with the prescribed cells.
An augmentation supplies a vertex and injectivity gives uniqueness. -/
def CellData.mapsToTargetIso {C : Type*} [Category.{0} C] [HasFiniteLimits C]
    {S : C ⥤ ChainComplex (ModuleCat.{0} ℝ) ℤ} [S.Faithful]
    {ρ : S ⟶ (Functor.const C).obj T} {D : C ⥤ SimplicialObject C}
    (cells : CellData S ρ D) (c : 𝟭 C ⟶ Frame.evalCell D 0)
    {X F : C} (a : X ⟶ F) (hinj : Mono (ρ.app F)) :
    (Frame.mapsOf X D).obj F ≅ Δ[0] := by
  let s := strictFrame X D c
  have mono (n : ℕ) : Mono (ρ.app ((s.cell n).obj F)) := by
    have := tensorBy_mono (simplexForms.obj (op ⦋n⦌)) (ρ.app F)
    exact ((cells.square n).square F).mono_snd_of_mono
  have unique := unique_over_base ρ s F mono
  let t : IsTerminal (s.maps.obj F) :=
    IsTerminal.ofUniqueHom (fun _ => SSet.const (s.vertex a)) (fun K f => unique K f _)
  exact t.uniqueUpToIso SSet.stdSimplex.isTerminalObj₀

/-- The polynomial mapping frame of any anchored real chain complex. -/
abbrev frame (Q : Over T) := strictFrame Q (diagram T) (cellZeroIso T).hom

/-- The simplicial cells are the specified pullbacks, with their tensor projections. -/
def diagramCells (T : ChainComplex (ModuleCat.{0} ℝ) ℤ) :
    CellData (Over.forget T) (OverCotensor.anchor T) (diagram T) where
  square n := OverCotensor.square (tensorBy (simplexForms.obj (op ⦋n⦌)))
    ((tensorUnitMap (unit ⦋n⦌)).app T)
  compatible X _ _ θ := diagram_map_incl X θ

/-- The matching isomorphism proves the second square in every dimension. -/
def frameSquares (Q : Over T) :
    Squares (Over.forget T) (OverCotensor.anchor T) (frame Q) := by
  have := anchor_preservesFiniteLimits (Over.forget T) (OverCotensor.anchor T)
    (Over.mk (𝟙 T)) Over.mkIdTerminal (inferInstanceAs (IsIso (𝟙 T)))
  exact (diagramCells T).squares Q (cellZeroIso T).hom

/-- A trivial fibration of anchored complexes induces a map with the
right lifting property for all simplicial monomorphisms. -/
theorem mapping_rlp (Q : Over T) (p : Y ⟶ Z)
    (hp : trivialFibrations (Over.forget T) p) :
    (MorphismProperty.monomorphisms SSet).rlp ((Frame.mapsOf Q (diagram T)).map p) := by
  rw [SSet.rlp_monomorphisms]
  exact (frame Q).boundary_rlp (OverCotensor.field_lifts T Q)
    (relative_preserves (frameSquares Q).model (fun n => restriction_epi n)) p hp

/-- A monic target anchor and a given augmentation suffice for the full
space of maps into the source of a trivial fibration to be contractible. -/
theorem anchored_mapping_of_trivial (a : Q ⟶ Z) (p : Y ⟶ Z)
    (hp : trivialFibrations (Over.forget T) p) (hinj : Mono Z.hom) :
    (∀ (K : SSet.{0}) (f : K ⟶ (Frame.mapsOf Q (diagram T)).obj Y),
      f ≫ (Frame.mapsOf Q (diagram T)).map p =
        SSet.const ((frame Q).vertex a)) ∧
    ContractibleKan ((Frame.mapsOf Q (diagram T)).obj Y) := by
  let i := (diagramCells T).mapsToTargetIso (cellZeroIso T).hom a hinj
  let t := SSet.stdSimplex.isTerminalObj₀.ofIso i.symm
  exact (frame Q).comparison (OverCotensor.field_lifts T Q)
    (relative_preserves (frameSquares Q).model (fun n => restriction_epi n))
    p hp a (fun _ f g => t.hom_ext f g)

/-- For a resolution of an injectively anchored degree-zero target, the
augmentation is automatically epic. The anchor base T can be unbounded. -/
theorem anchored_mapping (a : Q ⟶ Z) (p : Y ⟶ Z) (hp : QuasiIso p.left)
    (hZ : ∀ i : ℤ, i ≠ 0 → IsZero (Z.left.X i)) (hinj : Mono (Z.hom.f 0)) :
    (∀ (K : SSet.{0}) (f : K ⟶ (Frame.mapsOf Q (diagram T)).obj Y),
      f ≫ (Frame.mapsOf Q (diagram T)).map p =
        SSet.const ((frame Q).vertex a)) ∧
    ContractibleKan ((Frame.mapsOf Q (diagram T)).obj Y) := by
  refine anchored_mapping_of_trivial a p (augmentation_trivial (Over.forget T) p hp hZ) ?_
  apply HomologicalComplex.mono_of_mono_f
  intro i
  by_cases hi : i = 0
  · exact hi.symm ▸ hinj
  · exact (hZ i hi).mono _

end GlobalResolutions.Poly
