import Hopf.CheegerRotation

/-!
# Source coordinates for the rotation submersion

The group factor acts on the centered product chart and is inverted in the source coordinates.
Both maps extend smoothly to ambient neighborhoods of points in their respective domains.
-/

noncomputable section
open scoped ContDiff

namespace Hopf.Ambient.Cheeger.Parametric

def sourceMap (p : E) (q : E × End3) : E × End3 :=
  (turn q.2 (position p q.1), q.2.inverse)

def sourceInverse (p : E) (q : E × End3) : E × End3 :=
  (chartInv p (turn q.2 q.1), q.2.inverse)

def sourceDomain (p : E) : Set (E × End3) :=
  {q | tangentAt p q.1 ∧ Rotation3 q.2}

def sourceRange (p : E) : Set (E × End3) :=
  {q | unitSphereProduct q.1 ∧ Rotation3 q.2 ∧ chartPatch p (turn q.2 q.1)}

variable {p : E} {q : E × End3}

theorem source_projects_position (h : q ∈ sourceDomain p) :
    turn (sourceMap p q).2 (sourceMap p q).1 = chart p q.1 :=
  (turn_left h.2 _).trans (congrArg (chart p) (proj_eq h.1))

theorem source_maps (hp : unitSphereProduct p) (h : q ∈ sourceDomain p) :
    sourceMap p q ∈ sourceRange p := by
  refine ⟨turn_unit h.2 ?_, rotation_inverse h.2, ?_⟩
  · rw [position, proj_eq h.1]
    exact chart_unit _ _ hp h.1
  · rw [source_projects_position h]
    exact chart_mem_patch _ _ hp h.1

theorem source_inverse_maps (hp : unitSphereProduct p) (h : q ∈ sourceRange p) :
    sourceInverse p q ∈ sourceDomain p :=
  ⟨chartInv_tangent _ _ hp, rotation_inverse h.2.1⟩

theorem source_left (hp : unitSphereProduct p) (h : q ∈ sourceDomain p) :
    sourceInverse p (sourceMap p q) = q := by
  refine Prod.ext ?_ (rotation_invertible h.2).inverse_inverse
  change chartInv p (turn (sourceMap p q).2 (sourceMap p q).1) = q.1
  rw [source_projects_position h, chartInv_chart _ _ hp h.1]

theorem source_right (hp : unitSphereProduct p) (h : q ∈ sourceRange p) :
    sourceMap p (sourceInverse p q) = q := by
  refine Prod.ext ?_ (rotation_invertible h.2.1).inverse_inverse
  change turn q.2.inverse (position p (chartInv p (turn q.2 q.1))) = q.1
  rw [position, proj_eq (chartInv_tangent _ _ hp),
    chart_chartInv _ _ hp (turn_unit h.2.1 h.1) h.2.2, turn_left h.2.1]

private theorem smooth_turn_apply {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {x : X} {R : X → End3} {v : X → E}
    (hR : ContDiffAt ℝ ∞ R x) (hv : ContDiffAt ℝ ∞ v x) :
    ContDiffAt ℝ ∞ (fun y ↦ turn (R y) (v y)) x :=
  (hR.clm_apply hv.fst).prodMk (hR.clm_apply hv.snd)

theorem source_smooth (h : q ∈ sourceDomain p) : ContDiffAt ℝ ∞ (sourceMap p) q := by
  apply ContDiffAt.prodMk
  · apply smooth_turn_apply contDiffAt_snd
    exact smooth_chart contDiffAt_const (smooth_proj contDiffAt_const contDiffAt_fst)
  · exact (rotation_invertible h.2).contDiffAt_map_inverse.comp q contDiffAt_snd

theorem source_inverse_smooth (h : q ∈ sourceRange p) :
    ContDiffAt ℝ ∞ (sourceInverse p) q := by
  apply ContDiffAt.prodMk
  · exact smooth_chartInv contDiffAt_const (smooth_turn_apply contDiffAt_snd contDiffAt_fst) h.2.2
  · exact (rotation_invertible h.2.1).contDiffAt_map_inverse.comp q contDiffAt_snd

end Hopf.Ambient.Cheeger.Parametric
