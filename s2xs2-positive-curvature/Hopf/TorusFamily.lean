import Hopf.TorusPhase
import Hopf.Compact

/-!
# Parameters of a tangent plane to a product of great circles

An anchor consists of the two sphere points and a common oriented unit
axis. Squared tilt is independent of the choice of sign of that axis.
-/

noncomputable section
open scoped ContDiff
namespace Hopf.Ambient.Deformation

abbrev Anchor := E × V3 ℝ

def anchors : Set Anchor :=
  {z | unitSphereProduct z.1 ∧ dot z.2 z.2 = 1 ∧
    dot z.2 z.1.1 = 0 ∧ dot z.2 z.1.2 = 0}

def tiltSq (z : Anchor) : ℝ := (dot eA z.2)^2 + (dot eB z.2)^2

theorem tilt_nonneg (z : Anchor) : 0 ≤ tiltSq z := by
  unfold tiltSq
  positivity

theorem tilt_smooth (z : Anchor) : ContDiffAt ℝ ∞ tiltSq z := by
  unfold tiltSq dot
  fun_prop

end Hopf.Ambient.Deformation
