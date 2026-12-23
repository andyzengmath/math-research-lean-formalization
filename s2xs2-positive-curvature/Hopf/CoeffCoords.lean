import Hopf.CoeffRay

/-!
# Sum and difference coordinates on the tilted torus
-/

noncomputable section
open Filter Set
open scoped ContDiff Topology

namespace Hopf.Ambient.Reduction.Auxiliary

open Cheeger Deformation Slope
open Cheeger.Parametric

open Surface

/-- The angular and normal bases both use the sum followed by the difference. -/
def splitPair (y : Param) : Param := (y.1 + y.2, y.1 - y.2)

def anglePoint (z : Anchor) (y : Param) : Anchor := (circle z (splitPair y), z.2)

def along (z : Anchor) (i : Param) : E := angularVector z (splitPair i)

def across (z : Anchor) (n : Param) : E :=
  axial z.2 (n.1 + n.2) (n.1 - n.2)

/-- The graph columns in the original frame are minus the difference, then the sum. -/
def graphTilt (v : Four) (i : Param) : Param :=
  (i.1*v.2.1 - i.2*v.2.2.1, i.1*v.2.2.2 - i.2*v.1)

def graphColumn (z : Anchor) (v : Four) (s : ℝ) (i : Param) : E :=
  along z i + s • across z (graphTilt v i)

/-- Great-circle latitude displacements through the fixed base point. -/
def graphPoint (z : Anchor) (v : Four) (s : ℝ) (y : Param) : E :=
  let a := (anglePoint z y).1
  let r := splitPair (graphTilt v y)
  (Real.cos (s*r.1) • a.1 + Real.sin (s*r.1) • z.2,
    Real.cos (s*r.2) • a.2 + Real.sin (s*r.2) • z.2)

theorem anglePoint_mem {z : Anchor} (hz : z ∈ anchors) (y : Param) :
    anglePoint z y ∈ anchors := circle_mem hz _

@[simp] theorem anglePoint_zero (z : Anchor) : anglePoint z 0 = z := by
  unfold anglePoint
  rw [show splitPair 0 = 0 by ext <;> simp [splitPair], circle_zero]

@[simp] theorem graphPoint_base (z : Anchor) (v : Four) (s : ℝ) :
    graphPoint z v s 0 = z.1 := by
  simp [graphPoint,graphTilt,splitPair]

@[simp] theorem graphPoint_initial (z : Anchor) (v : Four) (y : Param) :
    graphPoint z v 0 y = (anglePoint z y).1 := by
  simp [graphPoint]

end Hopf.Ambient.Reduction.Auxiliary
