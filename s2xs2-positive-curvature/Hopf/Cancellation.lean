import Rotation

/-!
# Angular terms in the Taylor expansion

Here c = cos(v-u), s = sin(v-u), x = -cos u and p = sin u.  Both
second-order residuals are evaluated on exactly the same array (5.8).
The normalization throughout this file is 9 F = 18 sec.
-/

namespace Hopf

open Std Lean.Grind Rotation

variable {R : Type} [Field R]

/-- Positions and first derivatives determine both rotations by (5.10). -/
structure Phase (R : Type) [Field R] where
  c : R
  s : R
  x : R
  p : R
  circle : c^2 + s^2 = 1
  longitude : x^2 + p^2 = 1

namespace Phase

def C (z : Phase R) : Jet R := ⟨z.c, -z.s, -z.c⟩
def S (z : Phase R) : Jet R := ⟨z.s, z.c, -z.s⟩

/-- The first rotation evaluated at the second longitude. -/
def Y (z : Phase R) : Jet R :=
  let y := z.c*z.x + z.s*z.p
  ⟨y, -z.s*z.x + z.c*z.p, -y⟩

/-- Four times the first residual of (5.9). -/
def tilt (z : Phase R) (x p : R) : R :=
  let y := z.c*x + z.s*p
  let q := -z.s*x + z.c*p
  lin x p y q (fourW z.C z.S) - 4*flux x p y q (twoH z.C)

/-- Leading tilt derivative applied to (μ,ν), using 9κ = 16. -/
def tiltTerm (z : Phase R) (t μ ν : R) : R :=
  4*t^2*(μ*z.tilt z.x z.p + ν*z.tilt (-z.p) z.x)

/-- The terms through degree three in 9 I, before the two cancellations.
The signed tensor in q contributes the last second derivative. -/
def scalarTerm (z : Phase R) (t : R) : R :=
  8*t^2*(vv z.x z.Y.v (twoH z.C) - flux z.x z.p z.Y.v z.Y.d (fourW z.C z.S)) +
  8*t^3*(4*z.Y.v^2 - (-(z.Y*z.Y)).d2)

theorem tilt_zero (z : Phase R) (x p : R) : z.tilt x p = 0 := by
  have h := (tiltAndDensity z.c z.s x p z.circle).1
  unfold tilt C S
  dsimp only at h ⊢
  rw [h]
  grobner

theorem tiltTerm_zero (z : Phase R) (t μ ν : R) : z.tiltTerm t μ ν = 0 := by
  unfold tiltTerm
  rw [tilt_zero, tilt_zero]
  grobner

theorem y_unit (z : Phase R) : z.Y.v^2 + z.Y.d^2 = 1 := by
  have := z.circle
  have := z.longitude
  simp only [Y]
  grobner

theorem scalarTerm_eq (z : Phase R) (t : R) : z.scalarTerm t = 16*t^3 := by
  have cancel : flux z.x z.p z.Y.v z.Y.d (fourW z.C z.S) = vv z.x z.Y.v (twoH z.C) :=
    (tiltAndDensity z.c z.s z.x z.p z.circle).2
  have gain : 4*z.Y.v^2 - (-(z.Y*z.Y)).d2 = 2 := cubic _ _ z.y_unit
  unfold scalarTerm
  rw [cancel, gain]
  grobner

end Phase
end Hopf
