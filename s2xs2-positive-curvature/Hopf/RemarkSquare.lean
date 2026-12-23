import Hopf.UniformTaylor
import Hopf.TubeLeading
import Hopf.TubeExpansion

/-!
# Using the even-time reduction for a linear perturbation
-/

noncomputable section
open Filter Set
open scoped ContDiff Topology

namespace Hopf.Ambient.Reduction.Auxiliary

open Tube

/-- The rescaled parameter is used only to identify a coefficient at zero. -/
theorem square_expansion {g : ℝ → ℝ} (h : ContDiffAt ℝ ∞ g 0) :
    TimeExpansion (fun t ↦ g (t^2)) (deriv g 0) 0 (deriv (deriv g) 0 / 2) := by
  obtain ⟨M,d,hM,hd,he⟩ := uniform_taylor ({0} : Set ℝ) isCompact_singleton
    (fun _ s _ ↦ g s) (fun x _ ↦
      h.comp ((0,0),x) (f := fun p : (ℝ × ℝ) × ℝ ↦ p.1.2) (by fun_prop))
  refine ⟨M,?_⟩
  have hs : ContinuousAt (fun t : ℝ ↦ |t^2|) 0 := by fun_prop
  filter_upwards [hs.eventually_lt continuousAt_const (by simpa using hd : |(0:ℝ)^2| < d),
    continuousAt_id.abs.eventually_lt continuousAt_const (by simp : |(0:ℝ)| < 1)] with t ht hu
  have hb := (he 0 (mem_singleton 0) 0 (t^2) (by rwa [abs_zero]) ht).2
  have hm : M * |t^2|^3 ≤ M * |t|^5 := by
    rw [abs_pow, ← pow_mul]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (abs_nonneg t) hu.le (by decide)) hM.le
  have hp : (t^2)^2 = t^4 := by ring
  simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), hp, mul_zero, add_zero]
    using hb.trans hm

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
  {g R : B × ℝ → ℝ} {x : B}

private theorem divide_square (hg : SmoothNear g (x,0)) (hR : ContinuousAt R (x,0))
    (he : ∀ᶠ t : ℝ in 𝓝 0, g (x,t^2) = t^4 * R (x,t)) :
    g (x,0) = 0 ∧ timeStep g (x,0) = 0 ∧ timeStep (timeStep g) (x,0) = R (x,0) := by
  have h₀ : g (x,0) = 0 := by simpa using he.self_of_nhds
  have hs : Tendsto (fun t : ℝ ↦ (x,t^2)) (𝓝 0) (𝓝 (x,0)) := by
    simpa using (continuous_const.prodMk (continuous_id.pow 2)).tendsto (0 : ℝ)
  have hl : Tendsto (fun t : ℝ ↦ (x,t)) (𝓝 0) (𝓝 (x,0)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have h₁ := smooth_timeStep hg
  have h₂ := smooth_timeStep h₁
  have hq : ∀ᶠ t : ℝ in 𝓝[≠] 0, timeStep g (x,t^2) = t^2 * R (x,t) := by
    filter_upwards [self_mem_nhdsWithin, he.filter_mono nhdsWithin_le_nhds,
      (hs.eventually (timeStep_eq hg)).filter_mono nhdsWithin_le_nhds] with t ht h hr
    change g (x,t^2) = g (x,0) + t^2 * timeStep g (x,t^2) at hr
    rw [h₀,zero_add] at hr
    apply mul_left_cancel₀ (pow_ne_zero 2 (show t ≠ 0 from ht))
    rw [← hr,h]
    ring
  have hn : 𝓝[≠] (0 : ℝ) ≤ 𝓝 0 := nhdsWithin_le_nhds
  have ha : timeStep g (x,0) = 0 := by
    have e := tendsto_nhds_unique_of_eventuallyEq
      ((h₁.self_of_nhds.continuousAt.tendsto.comp hs).mono_left hn)
      (((tendsto_id.pow 2).mul (hR.tendsto.comp hl)).mono_left hn) hq
    simpa using e
  refine ⟨h₀,ha,tendsto_nhds_unique_of_eventuallyEq
    ((h₂.self_of_nhds.continuousAt.tendsto.comp hs).mono_left hn)
    ((hR.tendsto.comp hl).mono_left hn) ?_⟩
  filter_upwards [self_mem_nhdsWithin,hq,
    (hs.eventually (timeStep_eq h₁)).filter_mono nhdsWithin_le_nhds] with t ht h hr
  change timeStep g (x,t^2) = timeStep g (x,0) + t^2 * timeStep (timeStep g) (x,t^2) at hr
  rw [ha,zero_add,h] at hr
  exact mul_left_cancel₀ (pow_ne_zero 2 (show t ≠ 0 from ht)) hr.symm

/-- Identify the leading term on both sides of zero in the original parameter.
Smooth division takes place before any restriction to squares. -/
theorem quadratic_leading {a : B → ℝ} (hg : SmoothNear g (x,0))
    (h : Leading (fun p : B × ℝ ↦ g (p.1,p.2^2)) 4 a x) : Leading g 2 a x := by
  obtain ⟨R,hR,he,ha⟩ := h
  have hj : ∀ᶠ y in 𝓝 x, g (y,0) = 0 ∧ timeStep g (y,0) = 0 ∧
      timeStep (timeStep g) (y,0) = a y := by
    have hl : Tendsto (fun y ↦ (y,(0 : ℝ))) (𝓝 x) (𝓝 (x,0)) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    filter_upwards [hl.eventually (Eventually.eventually_nhds hg),
      hl.eventually hR,hl.eventually he.eventuallyEq_nhds,ha] with y hy hr hy' hay
    rw [← hay]
    apply divide_square hy hr.continuousAt
    have hv : Tendsto (fun t : ℝ ↦ (y,t)) (𝓝 0) (𝓝 (y,0)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    exact hv.eventually hy'
  refine ⟨_,smooth_timeStep (smooth_timeStep hg),?_,hj.mono fun _ e ↦ e.2.2⟩
  filter_upwards [timeStep_eq hg,timeStep_eq (smooth_timeStep hg),
    (continuous_fst.tendsto (x,(0 : ℝ))).eventually hj] with p hp hq hz
  rw [hp,hq,hz.1,hz.2.1,zero_add,zero_add,sq,mul_smul]

end Hopf.Ambient.Reduction.Auxiliary
