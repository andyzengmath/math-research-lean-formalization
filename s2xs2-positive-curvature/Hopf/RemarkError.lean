import Hopf.RemarkBundle
import Hopf.ProfileCritical
import Hopf.ProfileAngles
import Hopf.ProfileChartWeight

/-!
# First derivatives of the reduced error at zero tilt
-/

noncomputable section
open Filter Set
open scoped ContDiff Topology

namespace Hopf.Ambient.Reduction.Auxiliary

open Tube Cheeger Deformation Slope
open Cheeger.Parametric

variable {K : Path} {b r d t a : ℝ} {hb : Window directions b}
  {Q : Axes → ℝ} {s : Motion} {e : OpenPartialHomeomorph Axes Four} {x : Four}

def onChart (hb : Window directions b) (K : Path)
    (e : OpenPartialHomeomorph Axes Four) (t : ℝ) (p : Parameters) : ℝ :=
  K (project hb (locate e p)) t

theorem Smooth.onChart (h : Smooth K b) (hb : Window directions b) (ht : |t| < b)
    (he : AxisChart e) (hx : x ∈ e.target) :
    ContDiffAt ℝ ∞ (Auxiliary.onChart hb K e t) (x,0) := by
  let y (p : Parameters) := normalFrame hb (locate e p)
  obtain ⟨G,hG,hg⟩ := h.slice ht (y (x,0))
  apply (hG.comp (x,0) (f := localColumns hb e)
    (local_smooth directions_normal hb he hx)).congr_of_eventuallyEq
  exact Eventually.of_forall fun p ↦ (hg (y p)).symm

def Stationary (hb : Window directions b) (K : Path) : Prop :=
  ∀ t, |t| < b → (∀ P, Equatorial P → K P t = 0) ∧
    ∀ e, AxisChart e → ∀ x ∈ e.target, tiltSq (e.symm x).val = 0 →
      fderiv ℝ (onChart hb K e t) (x,0) = 0

structure Data (hb : Window directions b) (K : Path) (Q : Axes → ℝ) (a : ℝ) : Prop where
  start : Start K b
  first : ∀ z : Axes, deriv (K (anchorPlane z)) 0 = 0
  formula : schur (normal hb K) = Q
  pos : 0 < a
  bound : ∀ z : Axes, a * tiltSq z.val ≤ Q z
  vanishes : ∀ z : Axes, tiltSq z.val = 0 → Q z = 0
  stationary : Stationary hb K

def err (hb : Window directions b) (K : Path) (Q : Axes → ℝ) (s : Motion)
    (z : Axes) (t : ℝ) : ℝ :=
  reduced (normal hb K) s z t - t^2 * Q z

namespace Data

variable (h : Data hb K Q a) (hm : Minimizer (bundle hb h.start) r d s)

include hm

theorem leading (he : AxisChart e) (hx : x ∈ e.target) :
    Leading ((axisFrame e).minimum (normal hb K) s) 2 (Q ∘ e.symm) x := by
  have h₁ : ∀ z, firstTime (normal hb K) z 0 = 0 := by
    intro z
    simpa only [firstTime,normal,project_zero] using h.first z
  rw [← h.formula]
  exact minimum_leading hm h₁ (c := axisFrame e) ⟨e,he,rfl⟩ hx

theorem slice (ht : |t| < d) (he : AxisChart e) (hx : x ∈ e.target) :
    SmoothNear (fun y ↦ s (e.symm y) t) x := by
  filter_upwards [e.open_target.eventually_mem hx] with y hy
  have hs := hm.smooth (axisFrame e) ⟨e,he,rfl⟩ y hy t ht
  exact hs.comp y (f := fun w ↦ (w,t)) (contDiffAt_id.prodMk contDiffAt_const)

theorem inside (ht : |t| < d) (z : Axes) : |t| < b :=
  (hm.tube z ht (hm.root z t ht).1).1

theorem origin_min (ht : |t| < d) (z : Axes) (hz : tiltSq z.val = 0) :
    s z t = 0 ∧ err hb K Q s z t = 0 := by
  obtain ⟨e,he,hc⟩ := axis_chart z
  have hx := e.map_source he
  have hy := e.left_inv he
  have h₀ := h.inside hm ht z
  have hf := ((h.start.smooth.onChart hb h₀ hc hx).differentiableAt (by simp)).hasFDerivAt
  rw [(h.stationary _ h₀).2 e hc _ hx (by rwa [hy])] at hf
  have hv := hf.comp 0
    ((hasFDerivAt_const (e z) (0 : Four)).prodMk (hasFDerivAt_id (0 : Four)))
  rw [ContinuousLinearMap.zero_comp] at hv
  have heq : ((onChart hb K e t) ∘ Prod.mk (e z)) = normal hb K z t := by
    ext w
    simp only [Function.comp_apply,onChart,locate,normal,hy]
  rw [heq] at hv
  have hs := hm.zero_of_critical ht hv.fderiv
  have hp : Equatorial (anchorPlane z) :=
    (equatorial_iff _).mpr (anchor_height z.property hz)
  refine ⟨hs,?_⟩
  rw [err,reduced,hs,normal,project_zero,(h.stationary _ h₀).1 _ hp,h.vanishes z hz]
  ring


theorem err_critical (ht : |t| < d) (he : AxisChart e) (hx : x ∈ e.target)
    (hz : tiltSq (e.symm x).val = 0) :
    fderiv ℝ (fun y ↦ err hb K Q s (e.symm y) t) x = 0 := by
  let z := e.symm x
  have ht' := h.inside hm ht z
  have h₀ := (h.origin_min hm ht z hz).1
  have hQ : IsLocalMin (Q ∘ e.symm) x := by
    refine Eventually.of_forall fun y ↦ ?_
    change Q z ≤ Q (e.symm y)
    rw [h.vanishes z hz]
    exact (mul_nonneg h.pos.le (tilt_nonneg _)).trans (h.bound _)
  have dq := ((h.leading hm he hx).smooth.differentiableAt (by simp)).hasFDerivAt
  rw [hQ.fderiv_eq_zero] at dq
  have hf := ((h.start.smooth.onChart hb ht' he hx).differentiableAt (by simp)).hasFDerivAt
  rw [(h.stationary t ht').2 e he x hx hz] at hf
  let u (y : Four) := (y,s (e.symm y) t)
  have hu : DifferentiableAt ℝ u x :=
    differentiableAt_id.prodMk
      ((h.slice hm ht he hx).self_of_nhds.differentiableAt (by simp))
  have eq : u x = (x,0) := Prod.ext rfl h₀
  rw [← eq] at hf
  have hc := hf.comp x hu.hasFDerivAt
  have diff := hc.sub (dq.const_mul (t^2))
  rw [ContinuousLinearMap.zero_comp,smul_zero,sub_zero] at diff
  exact diff.fderiv


theorem weighted :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ z : Axes, ∀ t : ℝ, |t| < δ →
      |err hb K Q s z t| ≤ C * |t|^3 * tiltSq z.val := by
  have hc : Continuous tiltSq :=
    continuous_iff_continuousAt.mpr fun z ↦ (tilt_smooth z).continuousAt
  apply weighted_chart_error (B := Four) compact_anchors tiltSq hc
    (fun _ hz ↦ equator_anchor hz) (err hb K Q s) 3
  intro z
  obtain ⟨e,hz,he⟩ := axis_chart z
  obtain ⟨u,hu,hu'⟩ := he.2 z hz
  obtain ⟨R,hR,hr⟩ := (h.leading hm he (e.map_source hz)).remainder
  refine ⟨e,u,R,hz,hu,hu',hR,?_⟩
  have top : ∀ᶠ p : Four × ℝ in 𝓝 (e z,0), |p.2| < d :=
    continuousAt_snd.abs.eventually (Iio_mem_nhds (by simpa using hm.time))
  filter_upwards [hr,top,continuousAt_fst.eventually
    (e.open_target.eventually_mem (e.map_source hz))] with p hp ht hx
  exact ⟨hp,fun hq _ ↦ ⟨(h.origin_min hm ht _ hq).2,h.err_critical hm ht he hx hq⟩⟩

theorem derivatives (he : AxisChart e) {U : Set Four} (hu : IsCompact U)
    (hs : U ⊆ e.target) :
    BaseEstimate (fun p ↦ err hb K Q s (e.symm p.1) p.2) 3 U (d/2) := by
  exact (leading_bounds hm.time hu (fun _ hy ↦ h.leading hm he (hs hy))
    (fun _ hy _ ht ↦ hm.smooth_minimum (c := axisFrame e) ⟨e,he,rfl⟩ (hs hy) ht)).2

end Data

end Hopf.Ambient.Reduction.Auxiliary
