import Hopf.CoeffRaise
import Hopf.CoeffTilt

/-!
# The change in the acceleration term of the Gauss formula
-/

noncomputable section
open Filter Set
open scoped ContDiff Topology

namespace Hopf.Ambient.Reduction.Auxiliary

open Cheeger Deformation Slope
open Cheeger.Parametric

open Surface

variable {g : Field} {P Q : E → Form} {a b k : Vec → ℝ} {z : Anchor}

attribute [local irreducible] rayMetric rayAccel half across

theorem ModeData.bend_eq (h : ModeData g P Q a b k) (hz : z ∈ anchors) (v : Four) :
    changeBend (rayMetric g z 0) (fun i j ↦ d eU (fun p ↦ rayAccel g z v p i j) 0)
      (fun i j ↦ d eV (fun p ↦ rayAccel g z v p i j) 0) =
      jetBend (cAxis z) (sAxis z) (a z.2) (b z.2) v := by
  let X (i j : Param) := d eU (fun p ↦ rayAccel g z v p i j) 0
  let Y (i j : Param) := d eV (fun p ↦ rayAccel g z v p i j) 0
  let R := raisedShape (cAxis z) (sAxis z) (a z.2) (b z.2)
  have ht (i j : Param) := h.time_pair hz v i j
  have hs (i j : Param) := h.path.regular.tilt_lower hz v i j
  have prod (i j l m : Param) : rayMetric g z 0 (X i j) (X l m) =
      shapePair (cAxis z) (sAxis z) (a z.2) (b z.2) i j (R l m) := by
    rw [rayMetric_zero h.path.regular (ht i j).1 (ht l m).1]
    rw [h.time_vector hz v l m]
    exact (ht i j).2.2 _
  have mix (i j l m : Param) : rayMetric g z 0 (X i j) (Y l m) =
      tiltPair (cAxis z) (sAxis z) v l m (R i j) := by
    rw [rayMetric_zero h.path.regular (ht i j).1 (hs l m (R i j)).1,half_sym]
    rw [h.time_vector hz]
    exact (hs l m (R i j)).2
  change changeBend (rayMetric g z 0) X Y = _
  rw [changeBend,prod,prod,mix,mix,mix]
  rfl

end Hopf.Ambient.Reduction.Auxiliary
