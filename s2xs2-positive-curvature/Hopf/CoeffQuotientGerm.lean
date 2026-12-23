import Hopf.CoeffQuotientJet
import Hopf.RemarkInputs

/-! # A common quadratic coefficient on velocities of frames -/

noncomputable section
open Filter Set
open scoped ContDiff Topology

namespace Hopf.Ambient.Reduction.Auxiliary

open Cheeger Deformation Slope
open Cheeger.Parametric

/-- A smooth extension through corrected frame displacements at the central frame. -/
structure FrameGerm (K : Path) (x : Frame ℝ) (F : Columns × ℝ → ℝ) : Prop where
  smooth : ContDiffAt ℝ ∞ F 0
  agrees : ∀ {w : Columns} {y : Frame ℝ}, displace (columns x) w = columns y →
    ∀ t, F (w,t) = K (plane y) t

theorem Start.frameGerm {K : Path} {b : ℝ} (h : Start K b) (hb : 0 < b) (x : Frame ℝ) :
    ∃ F, FrameGerm K x F := by
  obtain ⟨g,hg,he⟩ := h.smooth x 0 (by simpa using hb)
  let F (p : Columns × ℝ) := g (displace (columns x) p.1,p.2)
  have hd : ContDiffAt ℝ ∞ (fun p : Columns × ℝ ↦ displace (columns x) p.1) 0 :=
    smooth_displace contDiffAt_const contDiffAt_fst (center_usable x).1
  refine ⟨F,?_,?_⟩
  · apply ContDiffAt.comp 0 _ (hd.prodMk contDiffAt_snd)
    simpa only [Prod.fst_zero,Prod.snd_zero,displace_zero] using hg
  · intro w y hw t
    exact (congrArg (fun q : Columns ↦ g (q,t)) hw).trans (he y t)

variable {K : Path} {b : ℝ} {x : Frame ℝ} {F : Columns × ℝ → ℝ}

def frameValue (F : Columns × ℝ → ℝ) : Columns → ℝ :=
  velocityValue (fun w ↦ F (w,0)) (timeSlope F) (deriv (deriv (fun t ↦ F (0,t))) 0 / 2)

theorem FrameGerm.spatial (hf : FrameGerm K x F) :
    ContDiffAt ℝ ∞ (fun w : Columns ↦ F (w,0)) 0 :=
  hf.smooth.comp 0 (f := fun w : Columns ↦ (w,0)) (contDiffAt_id.prodMk contDiffAt_const)

theorem FrameGerm.nonneg (hf : FrameGerm K x F) (h : Start K b) :
    ∀ᶠ w : Columns in 𝓝 0, 0 ≤ F (w,0) := by
  have hc : ContinuousAt (fun w : Columns ↦ (columns x,w)) 0 :=
    continuousAt_const.prodMk continuousAt_id
  filter_upwards [hc.eventually (usable_near x)] with w hw
  obtain ⟨y,hy⟩ := displace_frame (q := columns x) x.hp hw
  exact hf.agrees hy 0 ▸ (h.background (plane y)).1

private theorem at_flat {y : Frame ℝ} (hy : OnTorus y) (h : Start K b)
    (h₁ : ∀ z : Axes, deriv (K (anchorPlane z)) 0 = 0) :
    K (plane y) 0 = 0 ∧ deriv (K (plane y)) 0 = 0 := by
  have flat := (flat_iff _).mpr hy
  obtain ⟨z,hz⟩ := (anchorPlane_iff _).mp flat
  exact ⟨(h.background _).2.mpr flat,hz ▸ h₁ z⟩

theorem FrameGerm.critical (hf : FrameGerm K x F) (hx : OnTorus x) (h : Start K b)
    (h₁ : ∀ z : Axes, deriv (K (anchorPlane z)) 0 = 0) :
    fderiv ℝ (fun w : Columns ↦ F (w,0)) 0 = 0 ∧ timeSlope F 0 = 0 := by
  obtain ⟨hz,ht⟩ := at_flat hx h h₁
  have he := hf.agrees (displace_zero x)
  have hm : IsLocalMin (fun w : Columns ↦ F (w,0)) 0 := by
    change ∀ᶠ w in 𝓝 0, F (0,0) ≤ F (w,0)
    simpa only [he 0,hz] using hf.nonneg h
  exact ⟨hm.fderiv_eq_zero,(congrArg (fun g : ℝ → ℝ ↦ deriv g 0) (funext he)).trans ht⟩

theorem FrameGerm.tangent (hf : FrameGerm K x F) (hx : OnTorus x) (h : Start K b)
    (h₁ : ∀ z : Axes, deriv (K (anchorPlane z)) 0 = 0) (w : Columns) (hw : w ∈ torusSpace x) :
    Tube.hess (fun u : Columns ↦ F (u,0)) 0 w = 0 ∧ fderiv ℝ (timeSlope F) 0 w = 0 := by
  apply Tube.tangent_annihilation_of_curves (K := torusSpace x) (hf.spatial.of_le (by simp))
    (timeSlope_differentiable hf.smooth) _ w hw
  intro k hk
  obtain ⟨y,hy,rfl,rfl,ht⟩ := (mem_torusSpace hx k).mp hk
  obtain ⟨hc,hz,dc⟩ := difference_curve hy
  refine ⟨frameDifference y,hz,dc,?_⟩
  have hn := (hf.nonneg h).eventually_nhds
  rw [← hz] at hn
  filter_upwards [frame_retraction hy,hc.continuousAt.eventually hn] with s he hs
  obtain ⟨hz',ht'⟩ := at_flat (ht s) h h₁
  have eq := hf.agrees he
  constructor
  · change ∀ᶠ u in 𝓝 _, F (frameDifference y s,0) ≤ F (u,0)
    rwa [eq 0,hz']
  · exact (congrArg (fun g : ℝ → ℝ ↦ deriv g 0) (funext eq)).trans ht'

/-- Both slots of the symmetric Hessian and the mixed covector vanish on flat velocities. -/
theorem FrameGerm.value_eq (hf : FrameGerm K x F) (hx : OnTorus x) (h : Start K b)
    (h₁ : ∀ z : Axes, deriv (K (anchorPlane z)) 0 = 0) {u v : Columns}
    (hv : u - v ∈ torusSpace x) : frameValue F u = frameValue F v := by
  obtain ⟨hH,hL⟩ := hf.tangent hx h h₁ _ hv
  let H := Tube.hess (fun w : Columns ↦ F (w,0)) 0
  have sym : H v (u-v) = H (u-v) v := (hf.spatial.isSymmSndFDerivAt (by simp)).eq v (u-v)
  change H (u-v) = 0 at hH
  rw [hH] at sym
  have step : frameValue F (v+(u-v)) = frameValue F v := by
    unfold frameValue velocityValue
    change H (v+(u-v)) (v+(u-v)) / 2 + _ + _ = H v v / 2 + _ + _
    rw [map_add H,hH,add_zero,map_add,sym,map_add,hL]
    simp
  simpa using step

theorem FrameGerm.curve (hf : FrameGerm K x F) (hx : OnTorus x) (h : Start K b)
    (h₁ : ∀ z : Axes, deriv (K (anchorPlane z)) 0 = 0)
    {y : ℝ → Frame ℝ} (hy : FrameCurve y) (hz : y 0 = x) :
    deriv (deriv (fun t ↦ K (plane (y t)) t)) 0 / 2 = frameValue F (frameSpeed y) := by
  subst x
  obtain ⟨hc,hz,dc⟩ := difference_curve hy
  obtain ⟨hsp,ht⟩ := hf.critical hx h h₁
  have eq : (fun s ↦ F (frameDifference y s,s)) =ᶠ[𝓝 0] (fun s ↦ K (plane (y s)) s) :=
    (frame_retraction hy).mono fun s he ↦ hf.agrees he s
  rw [← eq.deriv.deriv_eq,← dc.deriv]
  exact curve_velocityValue hf.smooth hsp ht hc hz

end Hopf.Ambient.Reduction.Auxiliary
