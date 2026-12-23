import Hopf.NormalBending
import Hopf.NormalVelocity

/-!
# Coordinate sectional curvature of the varied metric
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Normal
open Surface

/-- The lowered connection applied to the two affine graph generators. -/
def acceleration (M P Q : Tensor) (x i j : Param) : Change → Dual :=
  polynomial (christ M x i j) (christ P x i j) (christ Q x i j)

def productTerm (M P Q : Tensor) (x i j k l : Param) (s : Change) : ℝ :=
  raised M P Q x s (acceleration M P Q x i j s) (acceleration M P Q x k l s)

/-- The two signed products of the Christoffel covectors. -/
def correction (M P Q : Tensor) (x : Param) (s : Change) : ℝ :=
  productTerm M P Q x eU eV eU eV s - productTerm M P Q x eU eU eV eV s

def numerator (M P Q : Tensor) (x : Param) (s : Change) : ℝ :=
  correction M P Q x s - (1/2) * angular M P Q x s

/-- Twice the sectional curvature, as in the paper. -/
def curvature (M P Q : Tensor) (x : Param) (s : Change) : ℝ :=
  2 * numerator M P Q x s / determinant M P Q x s

variable {M P Q : Tensor} {x : Param}

theorem smooth_acceleration (h : Regular M x) (hp : Regular P x) (hq : Regular Q x)
    (i j : Param) : ContDiffAt ℝ ∞ (acceleration M P Q x i j) 0 :=
  smooth_polynomial (h.smooth_christ i j) (hp.smooth_christ i j) (hq.smooth_christ i j)

theorem Adapted.acceleration_zero (h : Adapted M x) (P Q : Tensor) (i j : Param) :
    acceleration M P Q x i j 0 = 0 := by
  rw [acceleration, polynomial_zero, h.christ_zero]

theorem Adapted.acceleration_horizontal (h : Adapted M x) (hp : TangentZero P x)
    (hq : Regular Q x) (a : Change) (i j k : Param) :
    d a (acceleration M P Q x i j) 0 (hor k) = 0 := by
  rw [acceleration, diff_polynomial (h.smooth_christ _ _) (hp.smooth_christ _ _)
    (hq.smooth_christ _ _)]
  simp only [add_apply, h.christ_horizontal, smul_apply, hp.christ_horizontal, smul_zero, add_zero]

/-- Both variations contribute to the normal part of the first derivative. -/
def columnRate (M P : Tensor) (x : Param) (a : Change) (i j : Param) : Cov :=
  jacobi (coeff M) (affine x a.1) x i j + a.2 • shape P x i j

theorem Adapted.acceleration_vertical (h : Adapted M x) (hp : Regular P x)
    (hq : Regular Q x) (a : Change) (i j : Param) :
    (d a (acceleration M P Q x i j) 0).comp ver = columnRate M P x a i j := by
  rw [acceleration, diff_polynomial (h.smooth_christ _ _) (hp.smooth_christ _ _)
    (hq.smooth_christ _ _), columnRate, ← h.christ_vertical]
  simp only [christ, side_zero, point_zero]
  rfl

theorem columnRate_eq (M P : Tensor) (x : Param) (a : Change) :
    columns (columnRate M P x a) = J (coeff M) (affine x a.1) x + a.2 • D P x := rfl

end Hopf.Ambient.Normal
