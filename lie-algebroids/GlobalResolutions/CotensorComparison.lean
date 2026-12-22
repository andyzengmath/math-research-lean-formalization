module

public import GlobalResolutions.RelativeTensor
public import GlobalResolutions.Resolutions
public import GlobalResolutions.ScalarRestriction

@[expose] public section

/-!
# Coherent comparison from the underlying cotensor diagrams

For Theorem 5.2, the only lifting assumption below concerns the strict
representing objects. Surjectivity of the restriction of forms and the
constant-anchor pullbacks provide the relative trivial fibrations.
Injectivity of the anchor of the resolved module gives uniqueness on every
cell. Neither argument uses a splitting over the ring of functions.
-/

open CategoryTheory CategoryTheory.SimplicialCategory CategoryTheory.Limits
open scoped Simplicial

universe u v w t z

namespace GlobalResolutions.Relative

variable {C : Type v} [Category.{w} C]

/-- Monicity of the cell anchors gives uniqueness over the base. The
augmentation provides the vertex used for existence in the comparison. -/
theorem unique_over_base {D : Type*} [Category* D] {S : C ⥤ D} [S.Faithful] {T : D}
    (ρ : S ⟶ (Functor.const C).obj T) {Q : C} (frame : Frame Q) (Z : C)
    (mono : ∀ n, Mono (ρ.app ((frame.cell n).obj Z)))
    (K : SSet) (f g : K ⟶ frame.maps.obj Z) : f = g := by
  have unique (n : ℕ) (x y : Q ⟶ (frame.cell n).obj Z) : x = y := by
    have := mono n
    apply S.map_injective
    apply (cancel_mono (ρ.app ((frame.cell n).obj Z))).mp
    rw [AnchorSquare.anchor_natural, AnchorSquare.anchor_natural]
  ext i a
  induction i using Opposite.rec with
  | op i =>
    cases i with
    | mk n =>
      apply SSet.yonedaEquiv.symm.injective
      apply (frame.cellRep n Z).injective
      apply unique

variable [HasPullbacks C] {k A : Type u} [Field k] [CommRing A] [Algebra k A]
  {R : Type z} [Category.{t} R] [SimplicialCategory R]

/-- Apply relative preservation after forgetting the module structure
down to the ground field. The class of strict arrows is the original one
over the ring of functions. -/
theorem relative_preserves_over_ring {Q : C} {D : Frame Q}
    {sections : C ⥤ ChainComplex (ModuleCat.{u} A) ℤ}
    [PreservesLimitsOfShape WalkingCospan (forgetToField k sections)]
    {T : ChainComplex (ModuleCat.{u} k) ℤ}
    {ρ : forgetToField k sections ⟶ (Functor.const C).obj T}
    (models : ∀ n, Restriction (forgetToField k sections) ρ (D.restrict n))
    (extend : ∀ n, Epi (models n).restrict) :
    D.RelativePreserves (trivialFibrations sections) := by
  rw [← trivialFibrations_forgetToField k sections]
  exact relative_preserves models extend

/-- Coherent comparison at the strict presentation, with cell and matching
objects described by actual tensor pullbacks of unbounded complexes.
The restriction of parameter forms must be epic in each degree. -/
theorem cotensor_resolutions [Nonempty R]
    (sections : C ⥤ ChainComplex (ModuleCat.{u} k) ℤ)
    [sections.Faithful] [PreservesLimitsOfShape WalkingCospan sections]
    (T : ChainComplex (ModuleCat.{u} k) ℤ)
    (ρ : sections ⟶ (Functor.const C).obj T) (Z : C)
    (hT : ∀ i : ℤ, i ≠ 0 → IsZero (T.X i))
    (hZ : ∀ i : ℤ, i ≠ 0 → IsZero ((sections.obj Z).X i))
    (hinj : Mono ((ρ.app Z).f 0))
    (Q objects : R → C) (frames : ∀ a, Frame.{v, w, t} (Q a))
    (a : ∀ X, Q X ⟶ Z) (p : ∀ X, objects X ⟶ Z) (hp : ∀ X, QuasiIso (sections.map (p X)))
    (model : ∀ X Y, sHom X Y ≅ (frames X).maps.obj (objects Y))
    (cofibrant : ∀ X, LiftsAgainst (Q X) (trivialFibrations sections))
    (forms : ∀ X n, Restriction sections ρ ((frames X).restrict n))
    (extend : ∀ X n, Epi (forms X n).restrict) :
    (∀ X Y (K : SSet.{t}) (f : K ⟶ sHom X Y),
      f ≫ (model X Y).hom ≫ (frames X).maps.map (p Y) =
        SSet.const ((frames X).vertex (a X))) ∧
    Coherent.LocalExtension R ∧
    (∀ X Y : R, ContractibleKan (sHom X Y)) ∧
    (∀ {X Y : R} (f : X ⟶ Y), HasInverseEdges f) ∧
    ContractibleKan (SimplicialNerve R) := by
  have := degreeZero_splitMono (ρ.app Z) hZ hT hinj
  have unique (X : R) := unique_over_base ρ (frames X) Z
    (fun n => (forms X n).cell.mono_anchor Z)
  have extension : Coherent.LocalExtension R := by
    intro X Y
    apply Boundary.extend
    intro n x
    obtain ⟨b, hb⟩ := (frames X).fill (cofibrant X)
      (relative_preserves (forms X) (extend X)) (p Y)
      (augmentation_trivial sections _ (hp Y) hZ) (a X) (unique X)
      n (x ≫ (model X Y).hom)
    exact ⟨b ≫ (model X Y).inv, by rw [← Category.assoc, hb]; simp⟩
  exact ⟨fun X _ _ _ => unique X _ _ _, extension,
    fun X Y => Boundary.kan_and_contraction (Boundary.of_extension (extension X Y)),
    fun f => inverse_edges extension f, Coherent.nerve_contraction extension⟩

end GlobalResolutions.Relative
