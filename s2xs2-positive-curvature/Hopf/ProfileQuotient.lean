import Hopf.ProfileActual

/-!
# The section and profile on the full unoriented flat locus
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Reduction

open Cheeger Deformation Slope

open Tube
open Cheeger.Parametric hiding curvature curvature_continuous

abbrev FlatLocus := ↥{P : Plane | Flat P}

/-- Choose a representative of the unoriented axis. -/
def orient (P : FlatLocus) : Axes := ((anchorPlane_iff P.val).mp P.property).choose

theorem orient_eq (P : FlatLocus) : anchorPlane (orient P) = P.val :=
  ((anchorPlane_iff P.val).mp P.property).choose_spec

def onFlat (z : Axes) : FlatLocus := ⟨anchorPlane z, (anchorPlane_iff _).mpr ⟨z,rfl⟩⟩

theorem orient_cases (z : Axes) : orient (onFlat z) = z ∨ orient (onFlat z) = reverseAxis z :=
  (anchor_fibers _ _).mp (orient_eq (onFlat z))

def coefficientOn (P : FlatLocus) : ℝ := normalProfile (orient P).val

theorem coefficient_eq (z : Axes) : coefficientOn (onFlat z) = normalProfile z.val := by
  unfold coefficientOn
  rcases orient_cases z with h | h
  · rw [h]
  · rw [h]; exact profile_flip z.val

variable {b r d t : ℝ} {hb : Window directions b} {s : Motion}

def minimizingPlane (hb : Window directions b) (s : Motion) (P : FlatLocus) (t : ℝ) : Plane :=
  movingPlane hb s (orient P) t

theorem minimizingPlane_eq (hm : Minimizer (data directions_normal hb) r d s)
    (ht : |t| < d) (z : Axes) :
    minimizingPlane hb s (onFlat z) t = project hb (z,s z t) := by
  unfold minimizingPlane
  rcases orient_cases z with h | h
  · rw [h]; rfl
  · rw [h]; exact (reduced_flip hm z ht).2

theorem minimizingPlane_zero (hm : Minimizer (data directions_normal hb) r d s)
    (P : FlatLocus) : minimizingPlane hb s P 0 = P.val := by
  rw [minimizingPlane,movingPlane,hm.center,project_zero,orient_eq]

/-- On each oriented chart the actual reduced remainder is the one estimated in the bundle. -/
theorem reduced_eq (hm : Minimizer (data directions_normal hb) r d s)
    (ht : |t| < d) (z : Axes) :
    curvature (minimizingPlane hb s (onFlat z) t) t - t^4 * coefficientOn (onFlat z) =
      error directions s z t := by
  rw [minimizingPlane_eq hm ht,coefficient_eq,error,at_minimum hm ht]
  rfl

end Hopf.Ambient.Reduction
