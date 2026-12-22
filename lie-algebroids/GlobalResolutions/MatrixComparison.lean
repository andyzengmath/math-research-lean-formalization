module

public import GlobalResolutions.Blocks
public import GlobalResolutions.PlotInvariance
public import GlobalResolutions.SmoothMatrices

@[expose] public section

/-!
# Regular Hom blocks and the smooth matrix model

For a fixed model of the graded fibers, the coefficient functions in
endpoint frames can be tested on all real open charts. Closed idempotents
select the source and target summands of a morphism complex. Pullback on
these summands is a chain homotopy equivalence.
-/

open CategoryTheory HomologicalComplex
open scoped Simplicial

noncomputable section

namespace GlobalResolutions.Raw.Plots

open TwistedPrism

universe u v

variable {R : Type v} [Ring R] [Coeff R] {D : Tests R} {X Y : SSet.{u}}
    {P : Plots D X} {Q : Plots D Y} {f : X ⟶ Y} {g : Y ⟶ X}

theorem mixed_homotopyEquivalence (hf : P.Maps Q f) (hg : Q.Maps P g)
    {H : SSet.Homotopy (g ≫ f) (𝟙 Y)} {K : SSet.Homotopy (f ≫ g) (𝟙 X)}
    (hy : Q.Cylinder Q H) (hx : P.Cylinder P K) (hH : Pointed H) (hK : Pointed K)
    {W V : Twisting (algebra Y R)} (hW : Q.Admissible W) (hV : Q.Admissible V)
    (l : Projector Q.morphisms W) (r : Projector Q.morphisms V) :
    homotopyEquivalences _ _ (Projector.mixedMap l r (stable hW hV) (endpoint R f)
      hf.on_morphisms (stable (hW.pull hf) (hV.pull hf))) :=
  Projector.mixed_homotopyEquivalence l r _ _ _ _
    (homotopyEquivalence hf hg hy hx hH hK hW hV)

/-- Smooth framed plots on a fixed finite list of internal weights. -/
abbrev MatrixPlots {I : Type v} [Fintype I] [DecidableEq I] (weight : I → ℤ) (X : SSet.{u}) :=
  letI := matrixCoeff ℝ weight
  Plots (matrixTests weight) X

/-- Specialization to smooth matrices, for arbitrary finite grading and test plots. -/
theorem matrix_homotopyEquivalence {I : Type v} [Fintype I] [DecidableEq I]
    (weight : I → ℤ) (P : MatrixPlots weight X) (Q : MatrixPlots weight Y)
    (f : X ⟶ Y) (g : Y ⟶ X)
    {H : SSet.Homotopy (g ≫ f) (𝟙 Y)} {K : SSet.Homotopy (f ≫ g) (𝟙 X)}
    (hH : Pointed H) (hK : Pointed K) :
    letI := matrixCoeff ℝ weight
    ∀ (hf : Maps P Q f) (_hg : Maps Q P g) (_hy : Cylinder Q Q H) (_hx : Cylinder P P K)
      (W V : Twisting (algebra Y (Matrix I I ℝ))) (hW : Admissible Q W) (hV : Admissible Q V),
      homotopyEquivalences _ _ (pullHom hf hW hV) := by
  let _ := matrixCoeff ℝ weight
  intro hf hg hy hx W V hW hV
  exact homotopyEquivalence hf hg hy hx hH hK hW hV

end GlobalResolutions.Raw.Plots
