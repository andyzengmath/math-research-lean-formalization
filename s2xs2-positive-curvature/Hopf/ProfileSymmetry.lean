import Hopf.ProfileAtlas
import Hopf.ProfileSign

/-!
# An equivariant choice of transverse representatives
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Reduction

open Cheeger Deformation Slope

theorem flipAxis_twice (z : Anchor) : flipAxis (flipAxis z) = z := by
  simp [flipAxis]

theorem flipFrame_twice (u : Columns) : flipFrame (flipFrame u) = u := by
  simp [flipFrame_apply]

theorem flipFour_twice (v : Four) : flipFour (flipFour v) = v := by
  simp [flipFour_apply]

theorem flipFour_norm (v : Four) : ‖flipFour v‖ = ‖v‖ := by
  simp [flipFour_apply, Prod.norm_def]

theorem flipAxis_smooth : ContDiff ℝ ∞ flipAxis :=
  contDiff_fst.prodMk contDiff_snd.neg

def reverseAxis (z : Axes) : Axes := ⟨flipAxis z.val, flip_mem z.property⟩

theorem reverse_continuous : Continuous reverseAxis :=
  (flipAxis_smooth.continuous.comp continuous_subtypeVal).subtype_mk _

theorem reverse_twice (z : Axes) : reverseAxis (reverseAxis z) = z :=
  Subtype.ext (flipAxis_twice z.val)

theorem profile_flip (z : Anchor) : normalProfile (flipAxis z) = normalProfile z := by
  simp [normalProfile, flipAxis, dot, eA, eB]

/-- Average with the conjugate under reversal of the two frame generators.
Both terms are right inverses on the four transverse coordinates. -/
def directions (z : Anchor) : Four →L[ℝ] Columns :=
  (1/2 : ℝ) • (normalLift z + flipFrame.comp ((normalLift (flipAxis z)).comp flipFour))

theorem directions_apply (z : Anchor) (v : Four) :
    directions z v = (1/2 : ℝ) •
      (normalLift z v + flipFrame (normalLift (flipAxis z) (flipFour v))) := rfl

theorem directions_flip (z : Anchor) (v : Four) :
    directions (flipAxis z) (flipFour v) = flipFrame (directions z v) := by
  rw [directions_apply,directions_apply,flipAxis_twice,flipFour_twice,map_smul,
    map_add,flipFrame_twice,add_comm]

theorem directions_screen {z : Anchor} (hz : z ∈ anchors) (v : Four) :
    screenRate z (directions z v) = (0,v) := by
  have e := screen_flip (flip_mem hz) (screen_lift (flip_mem hz) (flipFour v))
  rw [flipAxis_twice,flipFour_twice] at e
  rw [directions_apply,map_smul,map_add,screen_lift hz,e,← two_smul ℝ,
    smul_smul,one_div,inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0),one_smul]

theorem directions_normal : NormalDirections directions := by
  constructor
  · intro z hz
    have h := (normalLift_smooth (flip_mem hz)).comp z flipAxis_smooth.contDiffAt
    have hf : ContDiffAt ℝ ∞ (fun _ : Anchor ↦ flipFrame) z := contDiffAt_const
    have e := hf.clm_comp (h.clm_comp (contDiffAt_const (c := flipFour)))
    exact ((normalLift_smooth hz).add e).const_smul (1/2 : ℝ)
  intro z hz
  apply transverse_of_rank hz (by norm_num [Four, Module.finrank_prod])
  · intro v
    exact (screen_fst hz _).mp (congrArg Prod.fst (directions_screen hz v))
  · intro v hv
    rw [← screen_kernel hz,LinearMap.mem_ker] at hv
    exact congrArg Prod.snd ((directions_screen hz v).symm.trans hv)

end Hopf.Ambient.Reduction
