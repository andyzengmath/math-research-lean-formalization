import Hopf.CoeffGaussData
import Hopf.CoeffImmersion

/-!
# Metric and graph parameters in the fixed chart
-/

noncomputable section
open Filter Set
open scoped ContDiff Topology

namespace Hopf.Ambient.Reduction.Auxiliary

open Cheeger Deformation Slope
open Cheeger.Parametric

open Surface

/-- The metric parameter is the first coordinate. The second multiplies all slopes. -/
def raySection (g : Field) (z : Axes) (v : Four) (p : Param) : ℝ :=
  secOf g (plane (slopeRay z v p.2)) p.1

def rayMetric (g : Field) (z : Anchor) (p : Param) : Form :=
  chartOf g p.1 z.1 0

def rayArea (g : Field) (z : Anchor) (v : Four) (p : Param) : ℝ :=
  areaSq (rayMetric g z p) (graphColumn z v p.2 eU) (graphColumn z v p.2 eV)

def rayAccel (g : Field) (z : Anchor) (v : Four) (p i j : Param) : E :=
  gamma (chartOf g p.1 z.1) 0 (graphColumn z v p.2 i) (graphColumn z v p.2 j)

def rayEntry (g : Field) (z : Anchor) (v : Four) (p i j y : Param) : ℝ :=
  g p.1 (graphPoint z v p.2 y) (d i (graphPoint z v p.2) y)
    (d j (graphPoint z v p.2) y)

theorem graphColumn_zero (z : Anchor) (v : Four) (i : Param) :
    graphColumn z v 0 i = along z i := by simp [graphColumn]

theorem graphColumn_sum (z : Axes) (v : Four) (s : ℝ) :
    graphColumn z.val v s eU = (slopeRay z v s).v := by
  change _ = eColumn z.val (s*v.2.1) (s*v.2.2.2)
  simp [graphColumn,along,across,angularVector,splitPair,graphTilt,eU,eColumn,axial,
    smul_smul,mul_add,mul_sub]

theorem graphColumn_difference (z : Axes) (v : Four) (s : ℝ) :
    graphColumn z.val v s eV = -(slopeRay z v s).u := by
  change _ = -dColumn z.val (s*v.1) (s*v.2.2.1)
  ext <;> simp [graphColumn,along,across,angularVector,splitPair,graphTilt,eV,
    dColumn,axial,torusVector,scale3] <;> ring

end Hopf.Ambient.Reduction.Auxiliary
