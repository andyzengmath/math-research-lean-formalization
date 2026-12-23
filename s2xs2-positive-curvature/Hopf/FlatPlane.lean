import Hopf.Lift

/-!
# Planes of the flat tori and horizontal components

The first two components of a horizontal lift determine the whole vector.
The inverse linear transformation is taken at the common base point.
-/

noncomputable section
namespace Hopf.Ambient.Cheeger

def aligned (m : Vec) (u : E) : Prop := dot m u.1 = 0 ∧ dot m u.2 = 0

/-- Both base points and both components of each generator lie in the
great-circle plane perpendicular to the same unit vector. -/
def OnTorus (x : Frame ℝ) : Prop :=
  ∃ m : Vec, dot m m = 1 ∧ aligned m x.p ∧ aligned m x.u ∧ aligned m x.v

def zeroCross (X Y : Total) : Prop :=
  cross X.1.1 Y.1.1 = 0 ∧ cross X.1.2 Y.1.2 = 0 ∧ cross X.2 Y.2 = 0

def down (p u : E) : E := u + orbit p ((1/2 : ℝ) • orbitAdj p u)

/-- The three area terms and the vertical correction in the curvature formula. -/
def energy (p : E) (a b c : Vec) : ℝ :=
  dot a a + dot b b + 1/2 * dot c c + 3 * dot (a+b+c) (solve3 p (a+b+c))

end Hopf.Ambient.Cheeger
