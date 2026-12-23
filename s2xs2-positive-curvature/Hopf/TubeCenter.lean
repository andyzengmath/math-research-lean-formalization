import Hopf.TubeJets

/-!
# Time coefficients before taking the fiber derivative

First vary time with both the base and the normal vector fixed. The second time
quotient stays smooth in all variables, including the normal coordinate.
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Tube

variable {B V : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {f : (B × ℝ) × V → ℝ} {x : B} {a b c : B × V → ℝ}

theorem fiber_factor (hf : SmoothNear f ((x,0),0))
    (h : ∀ᶠ y in 𝓝 (x,(0 : V)),
      TimeExpansion (fun t ↦ f ((y.1,t),y.2)) (a y) (b y) (c y)) :
    ∃ R : (B × ℝ) × V → ℝ, SmoothNear R ((x,0),0) ∧
      (∀ᶠ q in 𝓝 ((x,(0 : ℝ)),(0 : V)), f q = f ((q.1.1,0),q.2) + q.1.2^2 * R q) ∧
      ∀ᶠ y in 𝓝 (x,(0 : V)), R ((y.1,0),y.2) = a y := by
  let T := fun q : (B × V) × ℝ ↦ ((q.1.1,q.2),q.1.2)
  let U := fun q : (B × ℝ) × V ↦ ((q.1.1,q.2),q.1.2)
  have ht : ContDiff ℝ ∞ T := by dsimp [T]; fun_prop
  have hu : ContDiff ℝ ∞ U := by dsimp [U]; fun_prop
  let g := f ∘ T
  have hg : SmoothNear g ((x,0),0) := by
    filter_upwards [(ht.continuous.tendsto ((x,0),0)).eventually hf] with y hy
    exact hy.comp y ht.contDiffAt
  have hr := smooth_timeStep (smooth_timeStep hg)
  refine ⟨timeStep (timeStep g) ∘ U,?_,?_,?_⟩
  · filter_upwards [(hu.continuous.tendsto ((x,0),0)).eventually hr] with y hy
    exact hy.comp y hu.contDiffAt
  · exact (hu.continuous.tendsto ((x,0),0)).eventually (second_factor hg h)
  · exact (jets_near hg h).mono fun _ e ↦ e.2.1

theorem center_factor (hf : SmoothNear f ((x,0),0))
    (h : ∀ᶠ y in 𝓝 (x,(0 : V)),
      TimeExpansion (fun t ↦ f ((y.1,t),y.2)) (a y) (b y) (c y))
    (hz : ∀ᶠ y in 𝓝 x, f ((y,0),0) = 0 ∧ a (y,0) = 0 ∧ b (y,0) = 0) :
    Leading (fun p ↦ f (p,0)) 4 (fun y ↦ c (y,0)) x := by
  have h₁ : SmoothNear (fun p ↦ f (p,0)) (x,0) := by
    have hi : ContDiff ℝ ∞ (fun p : B × ℝ ↦ (p,(0 : V))) := by fun_prop
    filter_upwards [(hi.continuous.tendsto (x,0)).eventually hf] with p hp
    exact hp.comp p hi.contDiffAt
  have hi : Continuous (fun y : B ↦ (y,(0 : V))) := by fun_prop
  exact fourth_factor (a := fun y ↦ a (y,0)) (b := fun y ↦ b (y,0)) h₁
    ((hi.tendsto x).eventually h) hz

end Hopf.Tube
