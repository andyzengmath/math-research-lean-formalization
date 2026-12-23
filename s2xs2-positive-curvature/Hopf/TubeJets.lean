import Hopf.TubeExpansion
import Hopf.TubeLeading

/-!
# Recovering smooth factors from the pointwise time expansion

All time quotients are jointly smooth. The input remainder estimate is only on values
along each fixed time line. Its derivatives never enter the argument.
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Tube

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
  {f : B × ℝ → ℝ} {a b c : B → ℝ} {x : B}

/-- A scalar Taylor comparison at each base point fixes the smooth quotient values. -/
theorem jets_near (h : SmoothNear f (x,0))
    (ht : ∀ᶠ y in 𝓝 x, TimeExpansion (fun t ↦ f (y,t)) (a y) (b y) (c y)) :
    ∀ᶠ y in 𝓝 x, timeStep f (y,0) = 0 ∧ timeStep (timeStep f) (y,0) = a y ∧
      timeStep (timeStep (timeStep f)) (y,0) = b y ∧
      timeStep (timeStep (timeStep (timeStep f))) (y,0) = c y := by
  have he : ∀ᶠ q in 𝓝 (x,(0 : ℝ)), SmoothNear f q := by
    unfold SmoothNear at *
    exact h.eventually_nhds
  have hi : ContinuousAt (fun y : B ↦ (y,(0 : ℝ))) x := by fun_prop
  filter_upwards [ht,hi.eventually he] with y hy hm
  exact time_coefficients hm hy

theorem second_factor (h : SmoothNear f (x,0))
    (ht : ∀ᶠ y in 𝓝 x, TimeExpansion (fun t ↦ f (y,t)) (a y) (b y) (c y)) :
    ∀ᶠ p in 𝓝 (x,(0 : ℝ)), f p = f (p.1,0) + p.2^2 * timeStep (timeStep f) p := by
  have hj := jets_near h ht
  filter_upwards [timeStep_eq h, timeStep_eq (smooth_timeStep h),
    (continuous_fst.tendsto (x,(0 : ℝ))).eventually hj] with p hp hq hr
  rw [hp,hq,hr.1]
  simp only [smul_eq_mul]
  ring

theorem fourth_factor (h : SmoothNear f (x,0))
    (ht : ∀ᶠ y in 𝓝 x, TimeExpansion (fun t ↦ f (y,t)) (a y) (b y) (c y))
    (hz : ∀ᶠ y in 𝓝 x, f (y,0) = 0 ∧ a y = 0 ∧ b y = 0) :
    Leading f 4 c x := by
  have h₂ := smooth_timeStep (smooth_timeStep h)
  have h₃ := smooth_timeStep h₂
  have hj := jets_near h ht
  refine ⟨_,smooth_timeStep h₃,?_,hj.mono fun _ e ↦ e.2.2.2⟩
  filter_upwards [second_factor h ht, timeStep_eq h₂, timeStep_eq h₃,
    (continuous_fst.tendsto (x,(0 : ℝ))).eventually (hj.and hz)] with p he h2 h3 hp
  obtain ⟨⟨_,ha,hb,_⟩,hv,hz2,hz3⟩ := hp
  rw [he,h2,h3,hv,ha,hb,hz2,hz3]
  simp only [smul_eq_mul]
  ring

end Hopf.Tube
