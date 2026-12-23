import Hopf.ProfileData
import Hopf.LevelEquations
import Hopf.HeightSpace
import Hopf.ProfileRightInverse

/-!
# A smooth choice of four transverse directions through both collinear loci
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Reduction

open Cheeger Deformation Slope

def screenRate (z : Anchor) : Columns →L[ℝ] E × Four :=
  fderiv ℝ (levelEquations z.1 z.2) (origin z)

theorem screen_surjective {z : Anchor} (hz : z ∈ anchors) :
    Function.Surjective (screenRate z) :=
  level_surjective (z := center z hz) hz.2.1 hz.2.2
    (center_aligned hz).1 (center_aligned hz).2

theorem screen_kernel {z : Anchor} (hz : z ∈ anchors) :
    LinearMap.ker (screenRate z).toLinearMap = torusSpace (center z hz) :=
  level_kernel (z := center z hz) hz.2.1 hz.2.2
    (center_aligned hz).1 (center_aligned hz).2

private theorem encoded_areas_smooth {q : Columns} (hd : denominator q.1 ≠ 0) :
    ContDiffAt ℝ ∞ (fun v ↦ flagAreas (encode v).2.1 (encode v).2.2) q := by
  have h := encode_smooth q hd
  have a := h.snd.fst
  have b := h.snd.snd
  have k : ContDiffAt ℝ ∞ (fun _ : Columns ↦ (1/4 : ℝ)) q := contDiffAt_const
  exact ((smooth_cross a.fst b.fst).prodMk (smooth_cross a.snd b.snd)).prodMk
    (k.smul (smooth_cross (a.fst.add a.snd) (b.fst.add b.snd)))

theorem screen_smooth {z : Anchor} (hz : z ∈ anchors) :
    ContDiffAt ℝ ∞ screenRate z := by
  let q := (z, origin z)
  let F := fun z : Anchor ↦ levelEquations z.1 z.2
  have x : ContDiffAt ℝ ∞ (fun p : Anchor × Columns ↦ p.1.1.1) q := contDiffAt_fst.fst.fst
  have y : ContDiffAt ℝ ∞ (fun p : Anchor × Columns ↦ p.1.1.2) q := contDiffAt_fst.fst.snd
  have m : ContDiffAt ℝ ∞ (fun p : Anchor × Columns ↦ p.1.2) q := contDiffAt_fst.snd
  have a := (encoded_areas_smooth (q := origin z) (denominator_pos z.1 hz.1).ne').comp q
    (f := Prod.snd) contDiffAt_snd
  have h : ContDiffAt ℝ ∞ (Function.uncurry F) q :=
    ((sphereEquations_smooth (origin z)).comp q contDiffAt_snd).prodMk
      ((smooth_dot x a.fst.fst).prodMk ((smooth_dot y a.fst.snd).prodMk
        ((smooth_dot x a.snd).prodMk (smooth_dot (smooth_cross m x) a.snd))))
  exact h.fderiv (origin_smooth z) (by simp)

/-- A right inverse of all ten equations evaluated at zero in the sphere block.
This choice varies smoothly with the anchor even at the diagonal and antidiagonal. -/
def normalLift (z : Anchor) : Four →L[ℝ] Columns :=
  (rightLift (screenRate z)).comp (ContinuousLinearMap.inr ℝ E Four)

theorem normalLift_smooth {z : Anchor} (hz : z ∈ anchors) :
    ContDiffAt ℝ ∞ normalLift z :=
  ((rightLift_smooth (screen_surjective hz)).comp z (screen_smooth hz)).clm_comp
    contDiffAt_const

theorem screen_lift {z : Anchor} (hz : z ∈ anchors) (v : Four) :
    screenRate z (normalLift z v) = (0,v) := rightLift_apply (screen_surjective hz) _

theorem screen_fst {z : Anchor} (hz : z ∈ anchors) (w : Columns) :
    (screenRate z w).1 = 0 ↔ w ∈ frameSpace (center z hz) := by
  have h := level_first z.1 z.2 (center z hz) w
  rw [sphereEquations_fderiv] at h
  rw [frameSpace_eq_kernel, LinearMap.mem_ker]
  exact iff_of_eq (congrArg (· = 0) h)

theorem normalLift_mem {z : Anchor} (hz : z ∈ anchors) (v : Four) :
    normalLift z v ∈ frameSpace (center z hz) :=
  (screen_fst hz _).mp (congrArg Prod.fst (screen_lift hz v))

theorem lift_transverse {z : Anchor} (hz : z ∈ anchors) {v : Four}
    (h : normalLift z v ∈ torusSpace (center z hz)) : v = 0 := by
  rw [← screen_kernel hz, LinearMap.mem_ker] at h
  exact congrArg Prod.snd ((screen_lift hz v).symm.trans h)

theorem lift_covers {z : Anchor} (hz : z ∈ anchors) {w : Columns}
    (hw : w ∈ frameSpace (center z hz)) :
    w - normalLift z (screenRate z w).2 ∈ torusSpace (center z hz) := by
  rw [← screen_kernel hz, LinearMap.mem_ker]
  change screenRate z (w - _) = 0
  rw [map_sub, screen_lift hz, sub_eq_zero]
  exact Prod.ext ((screen_fst hz w).mpr hw) rfl

end Hopf.Ambient.Reduction
