module

public import HomDescent.GeneratorAction
public import HomDescent.TargetSplit

/-!
# From free generator components to the regularization data

The input differential identities are tested only on generators in the
source and target modules. The connection matrices and both signed actions
on Hom are constructed from the components of these two connections.
-/

@[expose] public section

noncomputable section
namespace HomDescent

universe ui us ux ua ub ud

variable {B : Blocks.{ui,us,ux}} {P : Factors B} {L : B.ModuleLevels}
  {G : Tower.Coordinates.{ua,ub,ud,ux} L.differential.tower} {R : G.Regularizer}

structure FreeConnection.{uf} (A : GeneratorCoordinates P L G R) where
  part : ∀ k : Fin (R.N + 1), Component.{ui,us,ux,ua,ub,ud,uf} A k.val
  source : ∀ n b, (L.src n).d (A.gen n b) = ∑ k, (part k).input n b
  target : TargetConnection A part

namespace FreeConnection

variable {A : GeneratorCoordinates P L G R} (D : FreeConnection A)

/-- Section 5.1 in free generator coordinates, including the matrix action
on every bounded homogeneous Hom input. -/
def terms : L.ConnectionTerms G R where
  out := A.out
  gen := A.gen
  evaluate := A.evaluate
  filtration := A.filtration
  input k := (D.part k).input
  output k := (D.part k).output
  src_split := D.source
  tgt_split := D.target.split
  matrix k := (D.part k).matrix
  generator k := (D.part k).generator

end FreeConnection
end HomDescent
