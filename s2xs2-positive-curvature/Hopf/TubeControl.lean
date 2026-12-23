import Hopf.TubeAtlas
import Hopf.TubeIsometry
import Hopf.TubeCoercivity

/-!
# One normal radius for the full zero section
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Tube

open Set

variable {Z B V : Type} [TopologicalSpace Z]
  [NormedAddCommGroup B]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {E : Z → Type} [∀ z, NormedAddCommGroup (E z)] [∀ z, NormedSpace ℝ (E z)]
  {F : Family E} {c : BundleChart B V E}

variable {y : B} {r b : ℝ}

theorem BundleChart.strong {t : ℝ}
    (h : StrongBall r b (fun w ↦ c.value F ((y,t),w))) :
    StrongBall r b (F (c.base.symm y) t) := by
  have e := strongBall_isometry (c.frame (c.base.symm y)).symm h
  simpa [BundleChart.value] using e

theorem BundleChart.root {t : ℝ} {v : V}
    (h : RootIn r (fun w ↦ c.value F ((y,t),w)) v) :
    RootIn r (F (c.base.symm y) t) (c.frame (c.base.symm y) v) := by
  have e := rootIn_isometry (c.frame (c.base.symm y)).symm h
  simpa [BundleChart.value] using e

private theorem pullback_pos {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (e : V ≃ₗᵢ[ℝ] W) {f : W → ℝ} (h : ContDiffAt ℝ ∞ (fun v ↦ f (e v)) 0)
    (hp : PosHess f 0) : PosHess (fun v ↦ f (e v)) 0 := by
  apply posHess_isometry e _ hp
  have hc : ContDiffAt ℝ ∞ (fun v ↦ f (e v)) (e.symm 0) := by simpa using h
  have hi : ContDiffAt ℝ ∞ e.symm 0 := e.symm.contDiff.contDiffAt
  simpa only [Function.comp_def, e.apply_symm_apply] using hc.comp 0 hi

variable [NormedSpace ℝ B] {A : TubeData B V E F}

namespace TubeData

theorem chart_pos (hc : c ∈ A.charts) (hy : y ∈ c.base.target) :
    PosHess (fun w ↦ c.value F ((y,0),w)) 0 := by
  have hs : ContDiffAt ℝ ∞ (c.value F) ((y,0),0) :=
    A.smooth c hc _ (A.patch_center hy)
  exact pullback_pos (c.frame (c.base.symm y)) (f := F (c.base.symm y) 0)
    (fiber_smooth hs) (A.positive _)

def Controlled (A : TubeData B V E F) (r : ℝ) (z : Z) : Prop :=
  ∀ t : ℝ, |t| < r → (∀ w : E z, ‖w‖ < r → (t,w) ∈ A.domain z) ∧
    StrongBall r r (F z t)

theorem Controlled.shrink {z : Z} (h : A.Controlled r z) (hb : b ≤ r) :
    A.Controlled b z := by
  intro t ht
  obtain ⟨hd,hs⟩ := h t (ht.trans_le hb)
  exact ⟨fun w hw ↦ hd w (hw.trans_le hb),hs.shrink hb hb⟩

variable [FiniteDimensional ℝ V]

theorem chart_control (hc : c ∈ A.charts) {x : B} (hx : x ∈ c.base.target) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ y in 𝓝 x, A.Controlled r (c.base.symm y) := by
  obtain ⟨b,hb,hs⟩ := strong_near (smooth_near hc hx) (chart_pos hc hx)
  have ha : ContinuousAt (fun p : B × ℝ × V ↦ ((p.1,p.2.1),p.2.2)) (x,0) := by fun_prop
  obtain ⟨a,h,hg⟩ := prod_radius (ha.eventually
    ((A.isOpen c hc).eventually_mem (A.patch_center hx)))
  refine ⟨min a b,lt_min h hb,?_⟩
  filter_upwards [hs,hg] with y hy hd
  intro t ht
  obtain ⟨hta,htb⟩ := lt_min_iff.mp ht
  refine ⟨?_,(BundleChart.strong (hy t htb)).shrink (min_le_right _ _) (min_le_right _ _)⟩
  intro w hw
  let e := c.frame (c.base.symm y)
  have htw : ‖(t,e.symm w)‖ < a := by
    rw [Prod.norm_def,Real.norm_eq_abs,e.symm.norm_map]
    exact max_lt hta (lt_min_iff.mp hw).1
  have hq : ((y,t),e.symm w) ∈ c.patch A.domain := hd _ htw
  simpa [e] using hq.2

theorem uniform_control [CompactSpace Z] (A : TubeData B V E F) :
    ∃ r : ℝ, 0 < r ∧ ∀ z, A.Controlled r z := by
  suffices ∃ r : ℝ, 0 < r ∧ ∀ z ∈ (univ : Set Z), A.Controlled r z by simpa using this
  apply compact_radius isCompact_univ (P := A.Controlled)
  · exact fun _ h H ↦ H.shrink h
  intro z _
  obtain ⟨c,hc,hz⟩ := A.cover z
  obtain ⟨a,ha,he⟩ := chart_control hc (c.base.map_source hz)
  refine ⟨a,ha,?_⟩
  filter_upwards [(c.base.continuousAt hz).eventually he, c.base.open_source.eventually_mem hz]
    with y hy hm
  rwa [c.base.left_inv hm] at hy

end TubeData

end Hopf.Tube
