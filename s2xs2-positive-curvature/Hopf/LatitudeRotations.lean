import Hopf.LatitudeJacobi
import Hopf.LatitudeArrays
import Hopf.LatitudeSpin
import Hopf.NormalArticle

/-!
# The two infinitesimal rotations of the equatorial torus
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Latitude
open Surface

open Normal (J coeff)

variable {t : ℝ}

/-- The full time polynomial of the first Jacobi array, with its sign fixed by
the rotation of the metric labels. -/
theorem rotation_expansion (ht : Admissible t 0) (x : Param) :
    J (coeff (M t)) (rotationField .first) x =
      t ^ 2 • D₁ x + t ^ 3 • D₃ x + t ^ 4 • D₄ x := by
  have h (i j : Param) (hi : i = eU ∨ i = eV) (hj : j = eU ∨ j = eV) (z : Param) :=
    (jacobi_speed ht (rotation_global .first) x i j z).trans (speed_first_lower ht x i j z hi hj)
  exact label_expansion t x _ (h _ _ (.inl rfl) (.inl rfl)) (h _ _ (.inl rfl) (.inr rfl))
    (h _ _ (.inr rfl) (.inr rfl))

/-- Both rotations move through flat tori for the background metric. -/
theorem rotation_zero (k : AngleRotation) (x : Param) :
    J (coeff (M 0)) (rotationField k) x = 0 := by
  have h (i j : Param) (hi : i = eU ∨ i = eV) (hj : j = eU ∨ j = eV) :
      Normal.jacobi (coeff (M 0)) (rotationField k) x i j = 0 := by
    apply ContinuousLinearMap.ext
    intro z
    rw [jacobi_speed admissible_zero (rotation_global k), speed_rotation_zero k x i j hi hj,
      map_zero]
    rfl
  exact Prod.ext (h _ _ (.inl rfl) (.inl rfl))
    (Prod.ext (h _ _ (.inl rfl) (.inr rfl)) (h _ _ (.inr rfl) (.inr rfl)))

/-- Lemma 5.2 at every longitude pair, with an arbitrary smooth array. -/
theorem tilt (k : AngleRotation) (x : Param) {A : Param → Normal.Columns}
    (ha : ContDiffAt ℝ ∞ A x) :
    Normal.L (coeff (M 0) x) A x (Normal.jet (rotationField k) x) =
      Normal.κ * Normal.contraction (rotationField k) A x :=
  Normal.tilt_identity (adapted admissible_zero x) (smooth_rotationField k x) ha
    (rotation_zero k x)

end Hopf.Ambient.Latitude
