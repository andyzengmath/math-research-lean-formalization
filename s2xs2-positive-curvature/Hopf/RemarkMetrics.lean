import Hopf.RemarkCoefficients
import Hopf.CheegerTorus
import Hopf.CheegerReflection

/-!
# The two auxiliary tensors in dimension three
-/

noncomputable section
open Filter Set
open scoped ContDiff Topology

namespace Hopf.Ambient.Reduction.Auxiliary

open Cheeger Deformation Slope
open Cheeger.Parametric

abbrev Field := ℝ → E → Form

def half (p : E) : Form := (1/2 : ℝ) • metric 1 p

def rotateX (p : E) (a : Vec) : E := (cross a p.1,0)
def rotateY (p : E) (a : Vec) : E := (0,cross a p.2)

def symProd (p V W : E) : Form :=
  let α := half p V
  let β := half p W
  (1/2 : ℝ) • (α.smulRight β + β.smulRight α)

theorem symProd_apply (p V W u v : E) :
    symProd p V W u v =
      1/2 * (half p V u * half p W v + half p W u * half p V v) := rfl

/-- A single mode with both indices lowered. -/
def mode (a : Vec) (p : E) : Form :=
  symProd p (rotateX p p.2) (rotateY p a) + symProd p (rotateX p a) (rotateY p p.1)

def antipodeX : E →L[ℝ] E :=
  (-ContinuousLinearMap.id ℝ Vec).prodMap (ContinuousLinearMap.id ℝ Vec)

def antipodeY : E →L[ℝ] E :=
  (ContinuousLinearMap.id ℝ Vec).prodMap (-ContinuousLinearMap.id ℝ Vec)

def bendModes (J : E →L[ℝ] E) (p : E) : Form :=
  mode eA p + (mode eB (J p)).bilinearComp J J

def rotationSq (a : Vec) (p : E) : Form :=
  let α := half p (orbit p a)
  α.smulRight α

theorem rotationSq_apply (a : Vec) (p u v : E) :
    rotationSq a p u v = half p (orbit p a) u * half p (orbit p a) v := rfl

def correction (f : ℝ → ℝ) (p : E) : Form :=
  f (dot p.1 p.2) • rotationSq eA p + f (-dot p.1 p.2) • rotationSq eB p

def wulleCorrection (C : ℝ) : ℝ := -(1-C)^2 / (8 * (2-C))

/-- Wulle, §5, with the antipodal map on the second factor. -/
def wulle (t : ℝ) (p : E) : Form :=
  half p + t • bendModes antipodeY p + (3/2 * t^2) • correction wulleCorrection p

/-- Li–Petersen (5.1), with ε = 0 and the antipodal map on the first factor. -/
def direct (t : ℝ) (p : E) : Form :=
  half p + (6*t) • bendModes antipodeX p + (9*t^2) • correction directCorrection p

theorem wulle_zero : wulle 0 = half := by funext p; simp [wulle]

theorem direct_zero : direct 0 = half := by funext p; simp [direct]

/-- The radial extension has half the coefficient of the Cheeger chart. -/
def chartOf (g : Field) (s : ℝ) (p z : E) : Form :=
  (g s (position p z)).bilinearComp (velocity p z) (velocity p z) +
    (1/3 : ℝ) • euclidean.bilinearComp (radial p) (radial p)

theorem chartOf_zero {g : Field} (hg : g 0 = half) (p : E) :
    chartOf g 0 p = (1/2 : ℝ) • centered 1 p := by
  funext z
  refine ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun v ↦ ?_
  unfold chartOf
  rw [hg]
  let M := metric 1 (position p z) (velocity p z u) (velocity p z v)
  let R := dot6 (radial p u) (radial p v)
  change 1/2*M + 1/3*R = 1/2*(M + 2/3*R)
  ring

end Hopf.Ambient.Reduction.Auxiliary
