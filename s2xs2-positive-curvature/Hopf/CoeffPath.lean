import Hopf.CoeffEntries
import Hopf.CoeffFields

/-!
# The data of a quadratic perturbation in dimension three
-/

noncomputable section
open Filter Set
open scoped ContDiff Topology

namespace Hopf.Ambient.Reduction.Auxiliary

open Cheeger Deformation Slope
open Cheeger.Parametric

open Surface

/-- A quadratic metric path with its given linear and quadratic tensors. -/
structure QuadPath (g : Field) (P Q : E → Form) : Prop where
  path : TorusPath g
  formula : ∀ (t : ℝ) (p : E), g t p = half p + t • P p + t^2 • Q p

/-- Components of the two bending modes in one of the moving frames. -/
def mixedEntry (c s a b : ℝ) (i n : Param) : ℝ :=
  a * bendEntry c s i n + b * bendEntry (-c) (-s) i n.swap

def heightEntry (c s a b : ℝ) (n i j : Param) : ℝ :=
  a * bendHeight c s n i j + b * bendHeight (-c) (-s) n.swap i j

def angularEntry (c a b k : ℝ) (i j : Param) : ℝ :=
  ((a^2*wulleCorrection c + b^2*wulleCorrection (-c))/6 + k) * i.1*j.1

/-- The two axial amplitudes and the optional constant correction depend only on
the supporting axis. Thus they are constant in both angular variables. -/
structure ModeData (g : Field) (P Q : E → Form) (a b k : Vec → ℝ) : Prop
    extends QuadPath g P Q where
  mixed : ∀ {z : Anchor}, z ∈ anchors → ∀ i n : Param,
    P z.1 (along z i) (across z n) =
      mixedEntry (cAxis z) (sAxis z) (a z.2) (b z.2) i n
  height : ∀ {z : Anchor}, z ∈ anchors → ∀ n i j : Param,
    fderiv ℝ P z.1 (across z n) (along z i) (along z j) =
      heightEntry (cAxis z) (sAxis z) (a z.2) (b z.2) n i j
  angular : ∀ {z : Anchor}, z ∈ anchors → ∀ i j : Param,
    Q z.1 (along z i) (along z j) = angularEntry (cAxis z) (a z.2) (b z.2) (k z.2) i j

end Hopf.Ambient.Reduction.Auxiliary
