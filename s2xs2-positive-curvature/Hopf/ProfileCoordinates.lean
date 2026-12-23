import Hopf.ProfileProjection

/-!
# Plane coordinates varying with the axis and the normal displacement
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Reduction

open Cheeger Deformation Slope

open Cheeger.Parametric

abbrev Parameters := Four × Four

def locate (e : OpenPartialHomeomorph Axes Four) (p : Parameters) : Points :=
  (e.symm p.1,p.2)

variable {L : Lifts} {b : ℝ} {e : OpenPartialHomeomorph Axes Four}

theorem displaced_continuous (h : NormalDirections L) (hb : Window L b)
    {p : Points} (hp : ‖p.2‖ < b) : ContinuousAt (displaced L) p := by
  let f := fun v : Anchor × Four ↦ shifted v.1 (L v.1 v.2)
  have hf : ContDiffAt ℝ ∞ f (p.1.val,p.2) :=
    h.shift_smooth contDiffAt_fst contDiffAt_snd p.1.property (hb.valid _ _ hp)
  have c : ContinuousAt (fun q : Points ↦ (q.1.val,q.2)) p :=
    (continuous_subtypeVal.comp continuous_fst).continuousAt.prodMk continuousAt_snd
  exact hf.continuousAt.comp (f := fun q : Points ↦ (q.1.val,q.2)) c

theorem project_continuous (h : NormalDirections L) (hb : Window L b)
    {p : Points} (hp : ‖p.2‖ < b) : ContinuousAt (project hb) p := by
  apply plane_continuous.continuousAt.comp
  apply (show Topology.IsInducing columns from ⟨rfl⟩).continuousAt_iff.mpr
  apply (displaced_continuous h hb hp).congr
  have top : ContinuousAt (fun q : Points ↦ ‖q.2‖) p := continuousAt_snd.norm
  filter_upwards [top.eventually_lt continuousAt_const hp] with q hq
  exact (frame_eq hb hq).symm

def localColumns (hb : Window L b) (e : OpenPartialHomeomorph Axes Four) (p : Parameters) :
    Columns := columns (normalFrame hb (locate e p))

theorem local_zero (hb : Window L b) (e : OpenPartialHomeomorph Axes Four) (x : Four) :
    localColumns hb e (x,0) = origin (e.symm x).val := by
  change columns (normalFrame hb (e.symm x,0)) = _
  rw [frame_at_zero, center_columns]

theorem local_smooth (h : NormalDirections L) (hb : Window L b) (he : AxisChart e)
    {x : Four} (hx : x ∈ e.target) : ContDiffAt ℝ ∞ (localColumns hb e) (x,0) := by
  let a : Parameters := (x,0)
  have hs : ContDiffAt ℝ ∞ (fun p : Parameters ↦ (e.symm p.1).val) a :=
    (he.1 x hx).comp a (f := Prod.fst) contDiffAt_fst
  have hv : ‖a.2‖ < b := by simpa [a] using hb.size
  have hw := h.shift_smooth hs contDiffAt_snd (e.symm x).property (hb.valid _ _ hv)
  apply hw.congr_of_eventuallyEq
  have top : ContinuousAt (fun q : Parameters ↦ ‖q.2‖) a := continuousAt_snd.norm
  filter_upwards [top.eventually_lt continuousAt_const hv] with p hp
  exact frame_eq hb (p := locate e p) hp

theorem local_continuous (h : NormalDirections L) (hb : Window L b) {x : Four}
    (hx : x ∈ e.target) : ContinuousAt (project hb ∘ locate e) (x,0) := by
  have hs : ContinuousAt (locate e) (x,0) :=
    ((e.continuousAt_symm hx).comp continuousAt_fst).prodMk continuousAt_snd
  exact (project_continuous h hb (p := locate e (x,0)) (by simpa [locate] using hb.size)).comp hs

theorem local_coordinates (h : NormalDirections L) (hb : Window L b) {x : Four}
    (hx : x ∈ e.target) {l : Probe} (hl : calibrates l (center (e.symm x).val
      (e.symm x).property)) :
    coordinates l ∘ (project hb ∘ locate e) =ᶠ[𝓝 (x,(0 : Four))]
      normalize l ∘ localColumns hb e := by
  have hp : (project hb ∘ locate e) (x,0) ∈ domain l := by
    change plane (normalFrame hb (e.symm x,0)) ∈ domain l
    rw [frame_at_zero]
    exact center_domain hl
  exact ((local_continuous h hb hx).eventually ((domain_open l).eventually_mem hp)).mono
    fun _ hq ↦ coordinates_frame hq

end Hopf.Ambient.Reduction
