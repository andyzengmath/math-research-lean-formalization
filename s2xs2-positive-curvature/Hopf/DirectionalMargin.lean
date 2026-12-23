import Hopf.TransverseRegion

/-!
# All directions at both endpoint cosines

Pass to the limit in the directional inequality at fixed displacement,
time multiplier and angular coefficients. The axis now belongs to the
flat plane that serves as the center of the comparison.
-/

noncomputable section
open scoped ContDiff
namespace Hopf.Ambient.Deformation
open Cheeger

attribute [local irreducible] movingExcess fixedFactor

private theorem angular_interior {z : Anchor} (hz : z ∈ anchors) {a : Four}
    (ha : a ∈ angularWindow) (hc : |dot z.1.1 z.1.2| < 1) (k : ℝ) (b : Columns) :
    k^4 * tiltSq z / 4 ≤
      movingExcess (angularData z a) 0 k b 0 + k^4 * fixedFactor 0 z := by
  obtain ⟨x, e, hu, hv⟩ := angularData_frame hz ha
  have p : z.1 = x.p := congrArg Prod.fst e
  have hp : aligned z.2 x.p := p ▸ (show aligned z.2 z.1 from hz.2.2)
  have hi : |dot x.p.1 x.p.2| < 1 := by rw [← p]; exact hc
  have h := directional_interior hz.2.1 hp hu hv hi k b
  rw [← p, Prod.mk.eta, ← e] at h
  exact h

/-- The limiting comparison has the same constants in all eighteen directions. -/
theorem directional_margin {z : Anchor} (hz : z ∈ anchors) {a : Four} (ha : a ∈ angularWindow)
    (k : ℝ) (b : Columns) (r : ℝ × ℝ) :
    k^4 * tiltSq z / 4 ≤
      movingExcess (angularData z a) 0 k b r + k^4 * fixedFactor 0 z := by
  rw [movingExcess_zero, ← sub_nonneg]
  let f := fun y : Anchor ↦
    movingExcess (angularData y a) 0 k b 0 + k^4 * fixedFactor 0 y - k^4 * tiltSq y / 4
  apply extend_anchors (f := f) z hz
  · have hq : ContDiffAt ℝ ∞ (fun y ↦ angularData y a) z :=
      (smooth_angularData (z,a)).comp z (contDiffAt_id.prodMk contDiffAt_const)
    have h := smooth_movingExcess hq (contDiffAt_const (c := (0 : ℝ)))
      (contDiffAt_const (c := k)) (contDiffAt_const (c := b)) (contDiffAt_const (c := 0))
      hz.1 (angular_usable hz ha) (by simpa using admissible_zero) rfl
    have hf := (smooth_fixedFactor admissible_zero hz).comp z
      ((contDiffAt_const (c := (0 : ℝ))).prodMk contDiffAt_id)
    exact (h.continuousAt.add (continuousAt_const.mul hf.continuousAt)).sub
      ((continuousAt_const.mul (tilt_smooth z).continuousAt).div_const 4)
  · intro y hy hc
    exact sub_nonneg.mpr (angular_interior hy ha hc k b)

end Hopf.Ambient.Deformation
