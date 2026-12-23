import Hopf.FrameDifferentials
import Hopf.SlopeComplement
import Hopf.MixedCoefficient

/-!
# The first deformation at a common-axis plane
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Reduction

open Cheeger Deformation Slope

/-- The two labels in the normalization of twice sectional curvature. -/
def normalProfile (z : Anchor) : ℝ :=
  (dot eA z.2)^2 * Profile.j (dot z.1.1 z.1.2) +
    (dot eB z.2)^2 * Profile.j (-dot z.1.1 z.1.2)

/-- Ambient columns of the angular difference and sum. -/
def origin (z : Anchor) : Columns := (z.1, dColumn z 0 0, eColumn z 0 0)

def center (z : Anchor) (hz : z ∈ anchors) : Frame ℝ := graph z hz 0 0 0 0

theorem center_columns {z : Anchor} (hz : z ∈ anchors) :
    columns (center z hz) = origin z := rfl

theorem origin_smooth (z : Anchor) : ContDiffAt ℝ ∞ origin z := by
  unfold origin dColumn eColumn axial torusVector cross scale3
  fun_prop

theorem center_aligned {z : Anchor} (hz : z ∈ anchors) :
    aligned z.2 (center z hz).u ∧ aligned z.2 (center z hz).v := by
  simp [aligned, center, graph, dColumn, eColumn, axial, torusVector, dot, cross, scale3]
  ring_nf
  simp

theorem center_flat {z : Anchor} (hz : z ∈ anchors) : OnTorus (center z hz) :=
  ⟨z.2, hz.2.1, hz.2.2, center_aligned hz⟩

theorem origin_usable {z : Anchor} (hz : z ∈ anchors) : usable (origin z) 0 :=
  center_usable (center z hz)

/-- Fourth coefficient of 18 sec under a displacement with leading term t²w. -/
def planeJet (z : Anchor) (w : Columns) : ℝ :=
  backgroundHess (origin z) 0 w w / 2 +
    responseDiff 0 (origin z) 0 w + fixedCoefficient z

theorem phase_eq {z : Anchor} (hz : z ∈ anchors) :
    (dot z.1.1 z.1.2)^2 + (dot z.2 (cross z.1.1 z.1.2))^2 = 1 :=
  phase_unit hz.1 hz.2.1 hz.2.2.1 hz.2.2.2

theorem cosine_le {z : Anchor} (hz : z ∈ anchors) : |dot z.1.1 z.1.2| ≤ 1 := by
  apply (sq_le_one_iff_abs_le_one _).mp
  nlinarith only [phase_eq hz, sq_nonneg (dot z.2 (cross z.1.1 z.1.2))]

theorem profile_lower {z : Anchor} (hz : z ∈ anchors) :
    8/63 * tiltSq z ≤ normalProfile z := by
  have e := phase_eq hz
  obtain ⟨ha,hb⟩ := abs_le.mp (cosine_le hz)
  have j := Profile.j_lower _ _ e ha hb
  have k := Profile.j_lower (-dot z.1.1 z.1.2) (-dot z.2 (cross z.1.1 z.1.2))
    (by simpa only [neg_sq] using e) (by linarith) (by linarith)
  unfold normalProfile tiltSq
  rw [mul_add]
  exact add_le_add (by rw [mul_comm]; gcongr) (by rw [mul_comm]; gcongr)

theorem profile_smooth {z : Anchor} (hz : z ∈ anchors) :
    ContDiffAt ℝ ∞ normalProfile z := by
  obtain ⟨ha,hb⟩ := abs_le.mp (cosine_le hz)
  have hp : 216 * (6 - dot z.1.1 z.1.2) ≠ 0 := by linarith
  have hm : 216 * (6 - -dot z.1.1 z.1.2) ≠ 0 := by linarith
  unfold normalProfile Profile.j Profile.P
  fun_prop (disch := first | exact hp | exact hm | unfold dot; fun_prop)

end Hopf.Ambient.Reduction
