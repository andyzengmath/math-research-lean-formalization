import Hopf.ProfileAngles
import Hopf.ProfileLaw

/-!
# Recentering the normal charts at the moving minimum
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Reduction

open Cheeger Deformation Slope

open Tube
open Cheeger.Parametric hiding curvature curvature_continuous

def recenter (u : Four → Four) (p : Parameters) : Parameters := (p.1,p.2 + u p.1)

theorem recenter_smooth {u : Four → Four} {x : Four} (h : SmoothNear u x) (v : Four) :
    SmoothNear (recenter u) (x,v) := by
  filter_upwards [continuousAt_fst.eventually h] with p hp
  exact contDiffAt_fst.prodMk (contDiffAt_snd.add (hp.comp p (f := Prod.fst) contDiffAt_fst))

private theorem near_comp {X Y Z : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {x : X} {f : X → Y} {g : Y → Z}
    (hg : SmoothNear g (f x)) (hf : SmoothNear f x) : SmoothNear (g ∘ f) x := by
  filter_upwards [hf.self_of_nhds.continuousAt.eventually hg,hf] with y h₁ h₂
  exact h₁.comp y h₂

theorem recovered_recenter {f : Parameters → Plane} {x : Four} {l : Probe}
    {R : Columns → Parameters} (h : Recovered f (x,0) l R)
    {u : Four → Four} (h₀ : u x = 0) (hu : SmoothNear u x) :
    Recovered (f ∘ recenter u) (x,0) l (recenter (-u) ∘ R) := by
  obtain ⟨hd,hf,hr,hl,hi⟩ := h
  have eq : recenter u (x,0) = (x,0) := by simp [recenter,h₀]
  have e : R (coordinates l (f (x,0))) = (x,0) := hl.self_of_nhds
  have hs := recenter_smooth hu 0
  have hs' := recenter_smooth (u := -u) (hu.mono fun _ hp ↦ hp.neg) 0
  have ht : Tendsto (recenter u) (𝓝 (x,0)) (𝓝 (x,0)) :=
    by simpa only [eq] using hs.self_of_nhds.continuousAt.tendsto
  refine ⟨by rwa [Function.comp_apply,eq],?_,?_,?_,?_⟩
  · exact near_comp (g := coordinates l ∘ f) (by rwa [eq]) hs
  · rw [Function.comp_apply,eq]
    exact near_comp (by rwa [e]) hr
  · filter_upwards [ht.eventually hl] with p hp
    simp only [Function.comp_apply, hp]
    simp [recenter]
  · rw [Function.comp_apply,eq]
    filter_upwards [hi] with p hp
    simpa [recenter] using hp

variable {b r δ C t : ℝ} {hb : Window directions b} {s : Motion}
  {e : OpenPartialHomeomorph Axes Four} {x : Four}

def centeredMap (hb : Window directions b) (e : OpenPartialHomeomorph Axes Four)
    (s : Motion) (t : ℝ) : Parameters → Plane :=
  (project hb ∘ locate e) ∘ recenter (fun y ↦ s (e.symm y) t)

theorem ProfileLaw.slice_smooth (h : ProfileLaw hb r δ C s) (ht : |t| ≤ δ)
    (he : AxisChart e) (hx : x ∈ e.target) :
    SmoothNear (fun y ↦ s (e.symm y) t) x := by
  filter_upwards [e.open_target.eventually_mem hx] with y hy
  exact (motion_smooth h.section_min he hy (h.inside ht)).comp y
    (f := fun w ↦ (w,t)) (contDiffAt_id.prodMk contDiffAt_const)

theorem ProfileLaw.center_chart (h : ProfileLaw hb r δ C s) (ht : |t| ≤ δ)
    (he : AxisChart e) (hx : x ∈ e.target) (hz : tiltSq (e.symm x).val = 0) :
    centeredMap hb e s t (x,0) = anchorPlane (e.symm x) ∧
      ∃ l R, Recovered (centeredMap hb e s t) (x,0) l R := by
  obtain ⟨l,R,hr⟩ := recover_center directions_normal hb he hx
  have hu := (centered_minimum h.section_min (h.inside ht) hz).1
  refine ⟨?_,l,_,recovered_recenter hr hu (h.slice_smooth ht he hx)⟩
  change project hb (e.symm x,0 + s (e.symm x) t) = _
  rw [hu,zero_add,project_zero]

end Hopf.Ambient.Reduction
