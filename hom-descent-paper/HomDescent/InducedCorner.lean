module

public import HomDescent.LevelCorner
public import HomDescent.SmoothCorner
public import HomDescent.OperatorPair

/-!
# Operator pairs for the induced corner topologies

Extend both strict splittings and form the algebraic Hom corners. The
ambient projection is continuous in the block readings, which supplies
the continuity of each extraction for the induced subspace topology.
-/

@[expose] public section

noncomputable section
namespace HomDescent.BalancedFamily

variable {A K : Type*} [Ring A] [Algebra ℂ A] [TopologicalSpace A]
  [Ring K] [Algebra ℂ K] [TopologicalSpace K]
  {D : Curved.Coefficients A} {D' : Curved.Coefficients K} {Obj : Type*}
  {S : HomCoordinates Obj D} {T : HomCoordinates Obj D'} {U V U' V' : Obj}

/-- Extend the two smooth closed splittings by the balanced universal property. -/
def completedCorner (E : BalancedFamily S T) (C : S.LinearCorner U V U' V') :
    T.LinearCorner U V U' V' where
  source := E.closedRetract C.source
  target := E.closedRetract C.target

/-- A closed splitting of each module and the two induced Hom topologies
supply the operator pair for comparison and descent. -/
def FreePair.corner {E : BalancedFamily S T} {b N j : ℕ} (F : E.FreePair b N j U' V')
    (C : S.LinearCorner U V U' V') (smooth : Topology.IsInducing C.incl)
    (level : Topology.IsInducing (E.completedCorner C).incl) : E.OperatorPair b N j U V where
  left := U'
  right := V'
  ambient := F
  smooth := C.summand smooth (F.smooth.continuous_corner C)
  completed := (E.completedCorner C).summand level
    (F.completed.continuous_corner F.topology (E.completedCorner C))
  src := rfl
  tgt := rfl

end HomDescent.BalancedFamily
