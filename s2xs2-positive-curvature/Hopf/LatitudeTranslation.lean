import Hopf.LatitudeAdapted
import Hopf.LatitudePrescription
import Hopf.NormalArticle

/-!
# The actual translated Taylor coefficients
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Latitude
open Surface

open Normal (Change Motion coeff jet slope)

/-- Linear coefficient after translation by the first rotation slope. -/
def bStar (t : ℝ) (x : Param) (v : Motion) : ℝ :=
  Normal.L (coeff (M t) x) (fun y ↦ t^2 • W y) x v -
    Normal.comm (Normal.J (coeff (M t)) (rotationField .first)) x v

/-- Quadratic coefficient in the shear variable for twice sectional curvature. -/
def I (t : ℝ) (x : Param) : ℝ :=
  Normal.translationConstant (coeff (M t)) (rotationField .first) (fun y ↦ t^2 • W y) x
    (Normal.curlQ (Q t) x)

def path (t : ℝ) (x : Param) : Change → ℝ := Normal.path (M t) (P t) (Q t) x

@[simp] theorem bStar_zero (t : ℝ) (x : Param) : bStar t x 0 = 0 := by
  simp [bStar, Normal.L, Normal.comm, Normal.firstPart, Normal.crossG_expand, Normal.J₀,
    shapeX, shapeY]

theorem critical {t : ℝ} (ht : Admissible t 0) (x : Param) :
    ContDiffAt ℝ ∞ (path t x) 0 ∧ path t x 0 = 0 ∧ fderiv ℝ (path t x) 0 = 0 :=
  Normal.path_critical (adapted ht x) (tangentZero t x) (regular_Q t x)

/-- The translation is made in the first angular column, with a positive sign. -/
theorem translated {t : ℝ} (ht : Admissible t 0) (x : Param) (v : Motion) (r : ℝ) :
    let z := v + r • slope (rotationField .first x)
    Normal.taylor (path t x) (v, r) =
      1/2 * Normal.planeHessian (M t) x z z + r * bStar t x z + r^2 * I t x := by
  exact Normal.rotation_translation (adapted ht x) (tangentZero t x) (regular_Q t x)
    (Eventually.of_forall (smooth_rotationField .first)) ((smooth_W x).const_smul (t^2))
    (EventuallyEq.of_eq (prescription t)) v r

end Hopf.Ambient.Latitude
