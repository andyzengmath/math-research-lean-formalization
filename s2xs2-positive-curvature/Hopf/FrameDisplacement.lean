import Hopf.FrameRealization
import Hopf.ResponseRegularity
import Hopf.TorusBound

/-!
# Ambient displacements of ordered frames

For a fixed frame, allow all eighteen entries to move freely. Send each new
base point through the inverse chart and back, then project the two vectors
onto the new tangent space. This extension agrees with every actual frame
in the patch, so its displacement agrees with ordinary subtraction.
-/

noncomputable section
open Filter
open scoped ContDiff Topology
namespace Hopf.Ambient.Deformation
open Cheeger

def displace (q w : Columns) : Columns :=
  let p := chart q.1 (chartInv q.1 (q.1 + w.1))
  (p, proj p (q.2.1 + w.2.1), proj p (q.2.2 + w.2.2))

def frameBackground (q w : Columns) : ℝ :=
  let y := displace q w
  18 * sectionValue 0 0 y.1 y.2.1 y.2.2

def frameResponse (t : ℝ) (q w : Columns) : ℝ :=
  let y := displace q w
  response t y.1 y.2.1 y.2.2

def usable (q w : Columns) : Prop :=
  chartPatch q.1 (q.1 + w.1) ∧ Independent (displace q w).2.1 (displace q w).2.2

theorem center_patch {p : E} (hp : unitSphereProduct p) : chartPatch p p := by
  simpa only [chart_zero] using chart_mem_patch p 0 hp (by simp [tangentAt, dot])

theorem displace_sub (x y : Frame ℝ) (h : chartPatch x.p y.p) :
    displace (columns x) (columns y - columns x) = columns y := by
  simp only [displace, columns, Prod.fst_sub, Prod.snd_sub, add_sub_cancel,
    chart_chartInv _ _ x.hp y.hp h, proj_eq y.hu, proj_eq y.hv]

theorem displace_zero (x : Frame ℝ) : displace (columns x) 0 = columns x := by
  simpa only [sub_self] using displace_sub x x (center_patch x.hp)

theorem center_usable (x : Frame ℝ) : usable (columns x) 0 := by
  rw [usable, displace_zero, Prod.fst_zero, add_zero]
  exact ⟨center_patch x.hp, x.independent⟩

theorem displace_frame {q w : Columns} (hp : unitSphereProduct q.1) (h : usable q w) :
    ∃ x : Frame ℝ, displace q w = columns x := by
  have ha := chart_unit q.1 _ hp (chartInv_tangent _ (q.1 + w.1) hp)
  exact ⟨⟨_, _, _, ha, proj_tangent ha _, proj_tangent ha _, h.2⟩, rfl⟩

theorem smooth_displace {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {x : X} {q w : X → Columns} (hq : ContDiffAt ℝ ∞ q x) (hw : ContDiffAt ℝ ∞ w x)
    (hp : chartPatch (q x).1 ((q x).1 + (w x).1)) :
    ContDiffAt ℝ ∞ (fun y ↦ displace (q y) (w y)) x := by
  have h := smooth_chart hq.fst (smooth_chartInv hq.fst (hq.fst.add hw.fst) hp)
  exact h.prodMk ((smooth_proj h (hq.snd.fst.add hw.snd.fst)).prodMk
    (smooth_proj h (hq.snd.snd.add hw.snd.snd)))

attribute [local irreducible] displace in
theorem usable_near (x : Frame ℝ) : ∀ᶠ a : Columns × Columns in 𝓝 (columns x,0),
    usable a.1 a.2 := by
  let f := fun a : Columns × Columns ↦ displace a.1 a.2
  have hf : ContDiffAt ℝ ∞ f (columns x,0) :=
    smooth_displace contDiffAt_fst contDiffAt_snd (center_usable x).1
  let a : Columns × Columns := (columns x,0)
  have lhs : ContDiffAt ℝ ∞ (fun b : Columns × Columns ↦ b.1.1) a := contDiffAt_fst.fst
  have rhs : ContDiffAt ℝ ∞ (fun b : Columns × Columns ↦ b.1.1 + b.2.1) a :=
    lhs.add contDiffAt_snd.fst
  have h₁ := (contDiffAt_const (c := (1 : ℝ))).add (smooth_dot lhs.fst rhs.fst)
  have h₂ := (contDiffAt_const (c := (1 : ℝ))).add (smooth_dot lhs.snd rhs.snd)
  have hp := (center_usable x).1
  have k : ∀ᶠ b : Columns × Columns in 𝓝 a, chartPatch b.1.1 (b.1.1 + b.2.1) :=
    (h₁.continuousAt.eventually_ne hp.1).and (h₂.continuousAt.eventually_ne hp.2)
  exact k.and (independent_near_columns (z := x) hf (displace_zero x))

attribute [local irreducible] sec sectionValue response

theorem smooth_frameBackground {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {x : X} {q w : X → Columns} (hq : ContDiffAt ℝ ∞ q x) (hw : ContDiffAt ℝ ∞ w x)
    (hp : unitSphereProduct (q x).1) (h : usable (q x) (w x)) :
    ContDiffAt ℝ ∞ (fun y ↦ frameBackground (q y) (w y)) x := by
  have hd := smooth_displace hq hw h.1
  have ha := chart_unit _ _ hp (chartInv_tangent _ ((q x).1 + (w x).1) hp)
  exact contDiffAt_const.mul (smooth_sectionValue contDiffAt_const contDiffAt_const
    hd.fst hd.snd.fst hd.snd.snd admissible_zero ha h.2)

theorem smooth_frameResponse {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {x : X} {q w : X → Columns} {t : X → ℝ} (ht : ContDiffAt ℝ ∞ t x)
    (hq : ContDiffAt ℝ ∞ q x) (hw : ContDiffAt ℝ ∞ w x) (ha : Admissible (t x) 0)
    (hp : unitSphereProduct (q x).1) (h : usable (q x) (w x)) :
    ContDiffAt ℝ ∞ (fun y ↦ frameResponse (t y) (q y) (w y)) x := by
  have hd := smooth_displace hq hw h.1
  have he := chart_unit _ _ hp (chartInv_tangent _ ((q x).1 + (w x).1) hp)
  exact smooth_response ht hd.fst hd.snd.fst hd.snd.snd he h.2 ha

theorem frameBackground_at {x : Frame ℝ} {q w : Columns} (he : displace q w = columns x) :
    frameBackground q w = 18 * sec 0 0 x := by
  rw [frameBackground, he, sec]
  rfl

theorem displace_time {x : Frame ℝ} {q w : Columns} (he : displace q w = columns x)
    {t : ℝ} (ht : Admissible t 0) :
    18 * sec t 0 x = frameBackground q w + t^2 * frameResponse t q w := by
  rw [section_time ht, frameBackground_at he, frameResponse, he]
  rfl

end Hopf.Ambient.Deformation
