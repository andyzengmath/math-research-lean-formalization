import Hopf.LatitudeBasis
import Hopf.NormalGraph

/-!
# Longitude shear and the change of generators
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Latitude
open Surface

open Normal (Space Motion side point)

/-- Columns of an affine graph at its central longitude. -/
def column (x : Param) (v : Motion) (i : Param) : E :=
  d (side v i) chart (point x v)

/-- The two angular components of the infinitesimal rotation about the second axis. -/
def drift (x z : Param) : Param :=
  (-Real.sin x.1 * (Real.sin z.1 / Real.cos z.1),
   -Real.sin x.2 * (Real.sin z.2 / Real.cos z.2))

def weight (z : Param) (r : ℝ) := r * Real.cos z.1 ^ 2

def factor (x z : Param) (r : ℝ) := 1 - weight z r * (drift x z).1

/-- Restore the identity in the angular block of the sheared graph. -/
def normalize (x : Param) (v : Motion) (r : ℝ) : Motion :=
  let z := v.1
  let a := weight z r
  let u := v.2.1 - a • rotationField .first x + (a * (drift x z).2) • v.2.2
  (z, (factor x z r)⁻¹ • u, v.2.2)

@[simp]
theorem normalize_zero (x : Param) (v : Motion) : normalize x v 0 = v := by
  simp [normalize, factor, weight]

end Hopf.Ambient.Latitude
