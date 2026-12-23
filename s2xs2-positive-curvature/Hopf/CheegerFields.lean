import Hopf.CheegerChart
import Hopf.CheegerHorizontal
import Hopf.CheegerONeill
import Hopf.LiftMetric

/-!
# A moving horizontal lift at arbitrary positive time
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Cheeger.Parametric

def sphereMap (t : ℝ) (p z : E) : E := radius t • position p z

def lifted (t : ℝ) (p u z : E) : Total :=
  stretch t (horizontal t (position p z) (velocity p z u))

theorem sphereMap_center (t : ℝ) (p : E) : sphereMap t p 0 = radius t • p := by
  simp only [sphereMap, position, map_zero, chart_zero]

theorem lifted_center (t : ℝ) {p u : E} (hu : tangentAt p u) :
    lifted t p u 0 = stretch t (horizontal t p u) := by
  simp only [lifted, position, velocity, map_zero, chart_zero, ContinuousLinearMap.comp_apply,
    chart_fderiv_zero, proj_eq hu]

theorem sphereMap_derivative (t : ℝ) (p z u : E) :
    fderiv ℝ (sphereMap t p) z u = radius t • velocity p z u := by
  have hs : ContDiffAt ℝ ∞ (chart p) (proj p z) := smooth_chart contDiffAt_const contDiffAt_id
  have hd : HasFDerivAt (position p) (velocity p z) z :=
    (hs.differentiableAt (by simp)).hasFDerivAt.comp z (proj p).hasFDerivAt
  exact DFunLike.congr_fun (hd.const_smul (radius t)).fderiv u

theorem sphereMap_tangent (t : ℝ) {p u : E} (hu : tangentAt p u) :
    fderiv ℝ (sphereMap t p) 0 u = radius t • u := by
  rw [sphereMap_derivative, velocity, map_zero, ContinuousLinearMap.comp_apply,
    chart_fderiv_zero, proj_eq hu]

theorem lifted_smooth {t : ℝ} (ht : 0 ≤ t) (p u : E) : ContDiff ℝ ∞ (lifted t p u) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  have hq := (position_smooth p).contDiffAt (x := z)
  have hv : ContDiffAt ℝ ∞ (fun y ↦ velocity p y u) z :=
    smooth_velocity contDiffAt_const contDiffAt_id contDiffAt_const
  have hw := (smooth_primal contDiffAt_const hq ht).clm_apply hv
  exact ((contDiffAt_const (c := radius t)).smul hw).prodMk
    ((contDiffAt_const (c := t)).smul (smooth_moment hq hw))

private theorem projected_stretch (t : ℝ) (p : E) (X : Total) :
    projection (radius t • p) (stretch t X) = radius t • projection p X := by
  ext <;> simp [projection, stretch, orbit, cross, smul_eq_mul] <;> ring

private theorem tangent_stretch (a : ℝ) {p u : E} (hu : tangentAt p u) :
    tangentAt (a • p) (a • u) := by
  have d (x y : Vec) : dot (a • x) (a • y) = a * (a * dot x y) := by
    change dot (scale3 a x) (scale3 a y) = _
    rw [dot_scale_right, dot_comm, dot_scale_right, dot_comm y]
  simp only [tangentAt, Prod.smul_fst, Prod.smul_snd, d, hu.1, hu.2, mul_zero, and_self]

private theorem moment_stretch {t : ℝ} (ht : 0 ≤ t) (p w : E) :
    orbitAdj (radius t • p) (radius t • w) = (2 : ℝ) • (t • orbitAdj p w) := by
  have eq (a : ℝ) : orbitAdj (a • p) (a • w) = a ^ 2 • orbitAdj p w := by
    ext <;> simp [orbitAdj, add3, cross, smul_eq_mul] <;> ring
  rw [eq, radius_sq ht, mul_smul]

theorem submersion_data {t : ℝ} (ht : 0 ≤ t) {p : E} (hp : unitSphereProduct p) :
    SubmersionData (sphereMap t p) (lifted t p) := by
  refine ⟨(contDiff_const (c := radius t)).smul (position_smooth p), lifted_smooth ht p,
    ?_, ?_, ?_⟩
  · intro u z
    change projection (sphereMap t p z) (lifted t p u z) = _
    rw [sphereMap, lifted, projected_stretch, projection_horizontal ht, sphereMap_derivative]
  · exact fun u z ↦ tangent_stretch _ (primal_tangent ht (velocity_tangent hp z u))
  · exact fun _ _ ↦ moment_stretch ht _ _

theorem lifted_metric {t : ℝ} (ht : 0 < t) (p z u v : E) :
    centered t p z u v = (2*t)⁻¹ * pair (lifted t p u z) (lifted t p v z) +
      2/3 * dot6 (radial p u) (radial p v) := by
  rw [centered_apply, lifted, lifted, stretch_pair ht, horizontal_metric ht,
    inv_mul_cancel_left₀ (by positivity : 2 * t ≠ 0)]

theorem presentation {t : ℝ} (ht : 0 < t) {p : E} (hp : unitSphereProduct p) :
    Presentation (centered t p) (lifted t p) (2*t)⁻¹ := by
  have d := submersion_data ht.le hp
  have hi := (centered_pos ht.le p).invertible
  refine ⟨by positivity, centered_smooth ht.le p, centered_symm ht.le p, hi, d.fields,
    fun u v ↦ ⟨_, fun z ↦ lifted_metric ht p z u v⟩, d.torsion, ?_⟩
  intro u v w
  rw [lifted_metric ht, radial_zero (centered_connection ht.le hp 0 u v hi)]
  simp [dot6, dot]

end Hopf.Ambient.Cheeger.Parametric
