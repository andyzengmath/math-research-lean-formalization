import Hopf.SurfaceGauss
import Hopf.SurfaceChart
import Hopf.Section

/-!
# The section in coordinates on a moving sphere-product surface

Both derivatives of the induced metric are taken in surface coordinates.
The connection is evaluated at the center of the chart for each point.
-/

noncomputable section

namespace Hopf.Ambient.Surface

open Filter
open scoped ContDiff Topology

attribute [local irreducible] gForm chartMetric

def induced (t r : ℝ) (P : Param → E) (i j x : Param) :=
  g t r (P x) (d i P x) (d j P x)

def covariant (t r : ℝ) (P : Param → E) (x i j : Param) : E :=
  proj (P x) (d i (d j P) x) +
    gamma (chartMetric t r (P x)) 0 (d i P x) (d j P x)

variable {t r : ℝ} {P : Param → E}

theorem covariant_tangent (ha : Admissible t r) (h : ∀ y, unitSphereProduct (P y))
    (x i j : Param) : tangentAt (P x) (covariant t r P x i j) := by
  have ht := chart_christoffel_tangent t r (h x) 0 (d i P x) (d j P x)
    (chartMetric_positive ha (h x)).invertible
  apply tangent_of_radial_zero (h x)
  unfold covariant gamma
  rw [map_add, radial_zero (proj_tangent (h x) _), radial_zero ht, zero_add]

def surfaceNum (t r : ℝ) (P : Param → E) (x : Param) :=
  -curl eU eV (induced t r P) x / 2 +
    bend (gForm t r (P x)) (covariant t r P x) eU eV

def surfaceArea (t r : ℝ) (P : Param → E) (x : Param) :=
  areaSq (gForm t r (P x)) (d eU P x) (d eV P x)

/-- The ambient angular curvature numerator equals the surface expression. -/
theorem surface_num (ha : Admissible t r) (hs : ContDiff ℝ ∞ P)
    (h : ∀ y, unitSphereProduct (P y)) (x : Param) :
    let H := chartMetric t r (P x)
    curvNum (H 0) (fderiv ℝ (fderiv ℝ H) 0) (gamma H 0) (d eU P x) (d eV P x) =
      surfaceNum t r P x := by
  let Q := centered P x
  let H := chartMetric t r (P x)
  have hz : Q x = 0 := centered_value (h x)
  have hi : (H (Q x)).IsInvertible := by
    rw [hz]
    exact (chartMetric_positive ha (h x)).invertible
  have eq := gauss (H := H) ((chartMetric_smooth t r (h x)).contDiffAt)
    (chartMetric_symm _ _ _) hi (centered_smooth hs.contDiffAt (h x)) eU eV
  have hd (a : Param) : d a Q x = d a P x := centered_d hs h a
  have hb (i j : Param) : accel H Q x i j = covariant t r P x i j := by
    rw [accel, hz, hd, hd, covariant]
    exact congrArg (· + _) (centered_dd hs h i j)
  have he (a b i j : Param) :
      d a (d b (entry (H ∘ Q) Q i j)) x = d a (d b (induced t r P i j)) x :=
    dd_congr (centered_entry hs h t r i j) a b
  have ht := covariant_tangent ha h x
  have hg (i j k l : Param) : H 0 (covariant t r P x i j) (covariant t r P x k l) =
      gForm t r (P x) (covariant t r P x i j) (covariant t r P x k l) := by
    rw [gForm_apply]
    exact chartMetric_at_center t r (ht i j) (ht k l)
  dsimp only
  change curvNum (H (Q x)) _ (gamma H (Q x)) (d eU Q x) (d eV Q x) =
    -curl eU eV (entry (H ∘ Q) Q) x / 2 + bend (H (Q x)) (accel H Q x) eU eV at eq
  simp only [hz, hd, curl, he, bend, hb, hg] at eq
  exact eq

/-- The curvature can be computed without differentiating the chart inverse. -/
theorem surface_section (ha : Admissible t r) (hs : ContDiff ℝ ∞ P)
    (h : ∀ y, unitSphereProduct (P y)) (x : Param) :
    sectionValue t r (P x) (d eU P x) (d eV P x) =
      surfaceNum t r P x / surfaceArea t r P x := by
  have ht := surface_tangent (x := x) hs h
  have e := surface_num ha hs h x
  dsimp only [gamma] at e
  simp only [sectionValue, e, surfaceArea, areaSq, chartMetric_at_center t r (ht _) (ht _),
    gForm_apply]

end Hopf.Ambient.Surface
