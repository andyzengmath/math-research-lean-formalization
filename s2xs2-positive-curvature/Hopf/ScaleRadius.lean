import Hopf.AreaScreen
import Hopf.Dilation

/-!
# Simultaneous rescaling of time and the four slope coordinates
-/

namespace Hopf.Ambient.Deformation

open Cheeger

/-- A common radius rescales time linearly and the four slopes quadratically. -/
theorem dilate_pair {t δ ρ : ℝ} {w : Four} (hd : 0 < δ)
    (ht : |t| < δ) (hw : ‖w‖ < δ^2) (ha : 0 ≤ ρ) (hb : ρ ≤ 1) :
    ∃ (h k : ℝ) (b : Four), |h| < δ ∧ |k| ≤ 1 ∧ ‖b‖ ≤ 1 ∧ t = h*k ∧
      w = h^2 • b ∧ h^4 * (ρ + ‖b‖^2) ≤ 2 * (‖w‖^2 + t^4 * ρ) :=
  dilate_displacement hd ht hw ha hb

end Hopf.Ambient.Deformation
