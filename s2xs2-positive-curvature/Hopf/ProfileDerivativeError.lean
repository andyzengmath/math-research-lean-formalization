import Hopf.ProfileEquator
import Hopf.ProfileChartWeight

/-!
# A uniform remainder of order five times squared tilt
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Reduction

open Cheeger Deformation Slope

open Tube

variable {L : Lifts} {b r d t : ℝ} {h : NormalDirections L} {hb : Window L b}
  {s : Motion} {e : OpenPartialHomeomorph Axes Four} {x : Four}

attribute [local irreducible] fixedFactor normalProfile

theorem error_smooth (hm : Minimizer (data h hb) r d s) (ht : |t| < d)
    (he : AxisChart e) (hx : x ∈ e.target) :
    ContDiffAt ℝ ∞ (fun y ↦ error L s (e.symm y) t) x := by
  have hr := hm.smooth_minimum (axis_member h hb he) (x := x) hx ht
  have hp := (profile_smooth (e.symm x).property).comp x (he.1 x hx)
  exact (hr.comp x (f := fun y ↦ (y,t)) (contDiffAt_id.prodMk contDiffAt_const)).sub
    (contDiffAt_const.mul hp)

/-- The error touches the fixed-plane upper bound, whose differential vanishes. -/
theorem error_critical (hm : Minimizer (data h hb) r d s) (ht : |t| < d)
    (he : AxisChart e) (hx : x ∈ e.target) (hz : tiltSq (e.symm x).val = 0) :
    fderiv ℝ (fun y ↦ error L s (e.symm y) t) x = 0 := by
  let z := e.symm x
  let f (y : Four) := error L s (e.symm y) t
  let g (y : Four) := t^4 / 9 * fixedFactor t (e.symm y).val
  have ha := time_valid hm z ht
  have h₀ := fixedFactor_equator ha z.property hz
  have df : HasFDerivAt f (fderiv ℝ f x) x :=
    ((error_smooth hm ht he hx).differentiableAt (by simp)).hasFDerivAt
  have dg : HasFDerivAt g (0 : Four →L[ℝ] ℝ) x := by
    have hu : ContDiffAt ℝ ∞ (fixedFactor t) z.val :=
      (smooth_fixedFactor ha z.property).comp z.val (f := fun y ↦ (t,y))
        (contDiffAt_const.prodMk contDiffAt_id)
    have hF := (hu.differentiableAt (by simp)).hasFDerivAt
    rw [h₀.2] at hF
    have hd := (hF.comp x ((he.1 x hx).differentiableAt (by simp)).hasFDerivAt).const_mul (t^4 / 9)
    simp only [ContinuousLinearMap.zero_comp, smul_zero] at hd
    exact hd
  have hm' : IsLocalMax (f - g) x := by
    apply IsMaxOn.isLocalMax (s := Set.univ) _ (Filter.univ_mem)
    intro y _
    change f y - g y ≤ error L s z t - t^4 / 9 * fixedFactor t z.val
    rw [(centered_minimum hm ht hz).2.2, h₀.1, mul_zero, sub_zero]
    exact sub_nonpos.mpr (error_upper hm ht _)
  have eq := hm'.fderiv_eq_zero
  rw [(df.sub dg).fderiv, sub_zero] at eq
  exact eq

theorem weighted_remainder (hm : Minimizer (data h hb) r d s) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ z : Axes, ∀ t : ℝ, |t| < δ →
      |error L s z t| ≤ C * |t| ^ 5 * tiltSq z.val := by
  have hc : Continuous tiltSq :=
    continuous_iff_continuousAt.mpr fun z ↦ (tilt_smooth z).continuousAt
  apply weighted_chart_error (B := Four) compact_anchors tiltSq hc
    (fun _ hz ↦ equator_anchor hz) (error L s) 5
  intro z
  obtain ⟨e,hz,he⟩ := axis_chart z
  obtain ⟨u,hu,hu'⟩ := he.2 z hz
  obtain ⟨R,hR,hr⟩ := reduced_factor hm he (e.map_source hz)
  refine ⟨e,u,R,hz,hu,hu',hR,?_⟩
  have top : ∀ᶠ p : Four × ℝ in 𝓝 (e z,0), |p.2| < d :=
    continuousAt_snd.abs.eventually (Iio_mem_nhds (by simpa using hm.time))
  filter_upwards [hr,top,continuousAt_fst.eventually
    (e.open_target.eventually_mem (e.map_source hz))] with p hp ht hx
  exact ⟨hp,fun heq _ ↦ ⟨(centered_minimum hm ht heq).2.2, error_critical hm ht he hx heq⟩⟩

end Hopf.Ambient.Reduction
