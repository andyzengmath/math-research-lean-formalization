module

public import GlobalResolutions.AnchorPreservation
public import GlobalResolutions.StrictMatching

@[expose] public section

/-!
# The resolution comparison from polynomial cells

The strict matching objects and restriction are obtained from the
simplicial diagram. Pullback preservation on sections and an invertible
anchor at the terminal object suffice for this construction.
-/

open CategoryTheory CategoryTheory.SimplicialCategory CategoryTheory.Limits
open GlobalResolutions.Relative
open scoped Simplicial

noncomputable section

namespace GlobalResolutions.Poly

variable {C : Type*} [Category.{0} C] [HasPullbacks C]
  {A : Type} [CommRing A] [Algebra ℝ A]
  {R : Type*} [Category.{0} R] [SimplicialCategory R]

/-- Theorem 5.2 under a strict presentation with polynomial cells.
The presentation identifies the mapping spaces and supplies cofibrant
representatives. The cell squares and simplex operators determine all
matching data. -/
theorem resolutions_of_cells [Nonempty R]
    (sections : C ⥤ ChainComplex (ModuleCat.{0} A) ℤ)
    [sections.Faithful] [PreservesLimitsOfShape WalkingCospan sections]
    (T : ChainComplex (ModuleCat.{0} ℝ) ℤ)
    (ρ : forgetToField ℝ sections ⟶ (Functor.const C).obj T)
    (P : C) (hP : IsTerminal P) (hρ : IsIso (ρ.app P))
    (D : C ⥤ SimplicialObject C) (c : 𝟭 C ⟶ Frame.evalCell D 0)
    (cells : CellData (forgetToField ℝ sections) ρ D)
    (Z : C) (hT : ∀ i : ℤ, i ≠ 0 → IsZero (T.X i))
    (hZ : ∀ i : ℤ, i ≠ 0 → IsZero ((sections.obj Z).X i))
    (hinj : Mono ((ρ.app Z).f 0))
    (Q objects : R → C) (a : ∀ X, Q X ⟶ Z)
    (p : ∀ X, objects X ⟶ Z) (hp : ∀ X, QuasiIso (sections.map (p X)))
    (model : ∀ X Y, sHom X Y ≅ (Frame.mapsOf (Q X) D).obj (objects Y))
    (cofibrant : ∀ X, LiftsAgainst (Q X) (trivialFibrations sections)) :
    (∀ X Y (K : SSet.{0}) (f : K ⟶ sHom X Y),
      f ≫ (model X Y).hom ≫ (Frame.mapsOf (Q X) D).map (p Y) =
        SSet.const (show ((Frame.mapsOf (Q X) D).obj Z) _⦋0⦌ from a X ≫ c.app Z)) ∧
    Coherent.LocalExtension R ∧
    (∀ X Y : R, ContractibleKan (sHom X Y)) ∧
    (∀ {X Y : R} (f : X ⟶ Y), HasInverseEdges f) ∧
    ContractibleKan (SimplicialNerve R) := by
  have := hasFiniteLimits_of_terminal P hP
  have : PreservesLimitsOfShape WalkingCospan (forgetToField ℝ sections) := by
    unfold forgetToField
    infer_instance
  have := anchor_preservesFiniteLimits _ ρ P hP hρ
  obtain ⟨aug, rest⟩ := polynomial_resolutions sections T ρ Z hT hZ hinj Q objects
    (fun X => strictFrame (Q X) D c) a p hp model cofibrant (fun X => cells.squares (Q X) c)
  refine ⟨?_, rest⟩
  have : ∀ (n : ℕ) (Y : C), HasLimit (Frame.testDiagram (∂Δ[n] : SSet.{0}) (D.obj Y)) :=
    fun n Y => hasLimit_boundary n (D.obj Y)
  intro X Y K f
  exact (aug X Y K f).trans (congrArg SSet.const (Frame.ofDiagram_vertex (Q X) D c (a X)))

end GlobalResolutions.Poly
