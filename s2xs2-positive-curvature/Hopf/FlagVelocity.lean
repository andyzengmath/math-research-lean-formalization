import Hopf.FlatPlane

/-!
# Velocities of the sphere flags

For the two sphere components of a lifted vector we use their separate angular
momenta. Each is perpendicular to its own sphere point. At a flat frame all four
momenta are multiples of a common axis. We use the actual rotation area, including
the factor coming from the two halves in the moment equation.
-/

noncomputable section
open scoped ContDiff

namespace Hopf.Ambient.Cheeger

def moment (p u : E) : E := (cross p.1 u.1, cross p.2 u.2)

def axial (m : Vec) (a c : ℝ) : E := (a • m, c • m)

def tangentRate (p A dp dA : E) : Prop :=
  dot dp.1 A.1 + dot p.1 dA.1 = 0 ∧ dot dp.2 A.2 + dot p.2 dA.2 = 0

def flagRate (p A B dp dA dB : E) : Prop :=
  tangentAt p dp ∧ tangentRate p A dp dA ∧ tangentRate p B dp dB

def axisRate (m ξ : Vec) (p dp : E) : Prop :=
  dot m ξ = 0 ∧ dot ξ p.1 + dot m dp.1 = 0 ∧ dot ξ p.2 + dot m dp.2 = 0

def crossRate (u v du dv : Vec) : Vec := cross du v + cross u dv

def areaRate (A B dA dB : E) : Total :=
  ((crossRate A.1 B.1 dA.1 dB.1, crossRate A.2 B.2 dA.2 dB.2),
    (1/4 : ℝ) • crossRate (A.1 + A.2) (B.1 + B.2) (dA.1 + dA.2) (dB.1 + dB.2))

/-- Candidate velocities of the two sphere areas and the rotation area. -/
def transverse (p : E) (m : Vec) (z : Total) : Prop :=
  (∃ u : ℝ, z.1.1 = u • p.1) ∧ (∃ v : ℝ, z.1.2 = v • p.2) ∧ dot m z.2 = 0

/-- A smooth curve germ through a specified value with a specified derivative. -/
def Through {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℝ → F) (x v : F) : Prop :=
  ContDiffAt ℝ ∞ f 0 ∧ f 0 = x ∧ HasDerivAt f v 0

end Hopf.Ambient.Cheeger
