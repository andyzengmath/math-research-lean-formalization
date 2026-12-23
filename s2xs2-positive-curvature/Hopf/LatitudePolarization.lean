import Hopf.NormalArticle
import Hopf.SurfaceScalar

/-!
# Polarization of normal Taylor coefficients on a parameter surface
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Latitude
open Surface

/-- At a zero critical value, the mixed and pure surface coefficients are determined by
the normal Taylor polynomial on the two parameter velocities. -/
theorem polarization {S : Param → ℝ} {F : Normal.Change → ℝ} {Z : Param → Normal.Change}
    (hF : ContDiffAt ℝ ∞ F 0) (hF0 : F 0 = 0) (hcrit : fderiv ℝ F 0 = 0)
    (hZ : ContDiffAt ℝ ∞ Z 0) (hZ0 : Z 0 = 0)
    (hS : S =ᶠ[𝓝 0] fun q ↦ 9 * F (Z q)) :
    d eU (d eV S) 0 = 9 * (Normal.taylor F (d eU Z 0 + d eV Z 0)
      - Normal.taylor F (d eU Z 0) - Normal.taylor F (d eV Z 0)) ∧
    d eV (d eV S) 0 / 2 = 9 * Normal.taylor F (d eV Z 0) := by
  have hFZ : ContDiffAt ℝ ∞ F (Z 0) := hZ0 ▸ hF
  have second (a b : Param) :
      d a (d b S) 0 = 9 * fderiv ℝ (fderiv ℝ F) 0 (d a Z 0) (d b Z 0) := by
    apply (dd_congr hS a b).trans
    apply (dd_scale (hFZ.comp 0 hZ) 9 a b).trans
    rw [dd_chain hFZ hZ, hZ0, hcrit]
    simp
  rw [second, second]
  simp [Normal.taylor, hF0, hcrit, map_add]
  constructor
  · rw [hF.isSymmSndFDerivAt (by simp) (d eV Z 0) (d eU Z 0)]
    ring
  · ring

end Hopf.Ambient.Latitude
