import Hopf.ProfileFamily
import Hopf.ProfileSymmetry
import Hopf.ProfilePlanes

/-!
# Normal coordinates as actual unoriented tangent planes
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Reduction

open Cheeger Deformation Slope

open Cheeger.Parametric

variable {L : Lifts} {b : ℝ}

abbrev Points := Axes × Four

def displaced (L : Lifts) (p : Points) :=
  shifted p.1.val (L p.1.val p.2)

/-- Choose the actual frame on the validity window, with its center as total extension. -/
def normalFrame (hb : Window L b) (p : Points) : Frame ℝ :=
  if h : ‖p.2‖ < b then
    (actual_frame p.1.property (hb.valid p.1 p.2 h)).choose
  else center p.1.val p.1.property

def project (hb : Window L b) (p : Points) : Plane := plane (normalFrame hb p)

theorem frame_eq (hb : Window L b) {p : Points} (hp : ‖p.2‖ < b) :
    columns (normalFrame hb p) = displaced L p := by
  rw [normalFrame, dite_eq_left hp]
  exact (actual_frame p.1.property (hb.valid p.1 p.2 hp)).choose_spec.symm

theorem frame_at_zero (hb : Window L b) (z : Axes) :
    normalFrame hb (z,0) = center z.val z.property := by
  have hv : ‖(z,(0 : Four)).2‖ < b := by simpa using hb.size
  have e := frame_eq hb hv
  change columns (normalFrame hb (z,0)) = shifted z.val (L z.val 0) at e
  rw [map_zero, shifted_zero z.property, ← center_columns z.property] at e
  exact Frame.ext (congrArg Prod.fst e)
    (congrArg (fun q : Columns ↦ q.2.1) e) (congrArg (fun q : Columns ↦ q.2.2) e)

theorem project_zero (hb : Window L b) (z : Axes) :
    project hb (z,0) = anchorPlane z := by
  rw [project, frame_at_zero]
  rfl

theorem project_curvature (hb : Window L b) {z : Axes} {v : Four} (hv : ‖v‖ < b) (t : ℝ) :
    family L z t v = 2 * familySection t 0 (project hb (z,v)) := by
  rw [project, ← twice_plane, frame_eq hb (p := (z,v)) hv]
  rfl

def reversal (p : Points) : Points := (reverseAxis p.1,flipFour p.2)

theorem reversal_continuous : Continuous reversal :=
  (reverse_continuous.comp continuous_fst).prodMk (flipFour.continuous.comp continuous_snd)

theorem shift_flip (z : Anchor) (w : Columns) :
    shifted (flipAxis z) (flipFrame w) = flipFrame (shifted z w) := by
  unfold shifted
  rw [origin_flip]
  simp only [displace,flipFrame_apply,← neg_add,map_neg]

theorem displaced_flip (p : Points) :
    displaced directions (reversal p) = flipFrame (displaced directions p) := by
  change shifted (flipAxis p.1.val) (directions (flipAxis p.1.val) (flipFour p.2)) = _
  rw [directions_flip,shift_flip]
  rfl

theorem frame_flip (hb : Window directions b) (p : Points) :
    columns (normalFrame hb (reversal p)) = flipFrame (columns (normalFrame hb p)) := by
  have h : ‖(reversal p).2‖ = ‖p.2‖ := flipFour_norm _
  by_cases hp : ‖p.2‖ < b
  · rw [frame_eq hb hp, frame_eq hb (h.trans_lt hp), displaced_flip]
  rw [normalFrame, normalFrame, dite_eq_right (h ▸ hp), dite_eq_right hp,
    center_columns, center_columns]
  exact origin_flip _

theorem project_flip (hb : Window directions b) (p : Points) :
    project hb (reversal p) = project hb p := by
  have he := frame_flip hb p
  unfold project
  apply plane_eq_iff.mpr
  refine ⟨congrArg Prod.fst he, -1, 0, 0, -1, by norm_num, ?_, ?_⟩
  · simpa using (show (normalFrame hb (reversal p)).u = -(normalFrame hb p).u from
      congrArg (fun q : Columns ↦ q.2.1) he)
  · simpa using (show (normalFrame hb (reversal p)).v = -(normalFrame hb p).v from
      congrArg (fun q : Columns ↦ q.2.2) he)

end Hopf.Ambient.Reduction
