import Hopf.RemarkSquare
import Hopf.TubeBundle

/-!
# The quadratic Schur coefficient of the normal minimum
-/

noncomputable section
open Filter Set
open scoped ContDiff Topology

namespace Hopf.Ambient.Reduction.Auxiliary

open Tube

variable {Z B V : Type} [TopologicalSpace Z]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {E : Z → Type} [∀ z, NormedAddCommGroup (E z)] [∀ z, NormedSpace ℝ (E z)]
  {F : Family E} {A : TubeData B V E F} {c : BundleChart B V E}
  {s : Section E} {r d : ℝ}

def firstTime (F : Family E) : Scalar E :=
  fun z w ↦ deriv (fun t ↦ F z t w) 0

def secondTime (F : Family E) : Scalar E :=
  fun z w ↦ deriv (deriv (fun t ↦ F z t w)) 0 / 2

/-- The value at the fixed center corrected by the inverse normal Hessian. -/
def schur (F : Family E) (z : Z) : ℝ :=
  coefficient (F z 0) (firstTime F z) (secondTime F z 0)

private theorem expansion_near (hc : c ∈ A.charts) {x : B} (hx : x ∈ c.base.target) :
    ∀ᶠ y in 𝓝 (x,(0 : V)), TimeExpansion (fun t ↦ c.value F ((y.1,t^2),y.2))
      (c.scalar (firstTime F) y) 0 (c.scalar (secondTime F) y) := by
  have hi : Continuous (fun q : B × V ↦ ((q.1,(0 : ℝ)),q.2)) := by fun_prop
  filter_upwards [(hi.tendsto (x,0)).eventually (TubeData.smooth_near hc hx)] with y hy
  apply square_expansion (g := fun t ↦ c.value F ((y.1,t),y.2))
  exact hy.comp 0 (f := fun t ↦ ((y.1,t),y.2)) (by fun_prop)

variable [FiniteDimensional ℝ V]

theorem minimum_leading (h : Minimizer A r d s) (h₁ : ∀ z, firstTime F z 0 = 0)
    (hc : c ∈ A.charts) {x : B} (hx : x ∈ c.base.target) :
    Leading (c.minimum F s) 2 (schur F ∘ c.base.symm) x := by
  let p (v : B × ℝ) := (v.1,v.2^2)
  let u (v : (B × ℝ) × V) := (p v.1,v.2)
  have he : ∀ᶠ v : B × ℝ in 𝓝 (x,0), v.1 ∈ c.base.target ∧ |v.2| < d := by
    have hd : |(0 : ℝ)| < d := by simpa using h.time
    exact ((continuous_fst.tendsto (x,(0 : ℝ))).eventually
      (c.base.open_target.eventually_mem hx)).and
      ((continuous_snd.abs.tendsto (x,(0 : ℝ))).eventually (Iio_mem_nhds hd))
  apply quadratic_leading (he.mono fun _ e ↦ h.smooth_minimum hc e.1 e.2)
  have cp : ContDiff ℝ ∞ p := by unfold p; fun_prop
  have cu : ContDiff ℝ ∞ u := by unfold u; fun_prop
  have hp : Tendsto p (𝓝 (x,0)) (𝓝 (x,0)) := by
    simpa [p] using cp.continuous.tendsto (x,0)
  have hu : Tendsto u (𝓝 ((x,0),0)) (𝓝 ((x,0),0)) := by
    simpa [u,p] using cu.continuous.tendsto ((x,0),0)
  have hf : SmoothNear (c.value F ∘ u) ((x,0),0) :=
    (hu.eventually (TubeData.smooth_near hc hx)).mono fun v hv ↦
      hv.comp v cu.contDiffAt
  have hs : SmoothNear (c.motion s ∘ p) (x,0) :=
    (hp.eventually he).mono fun v hv ↦ (h.smooth c hc _ hv.1 _ hv.2).comp v cp.contDiffAt
  have hz : ∀ᶠ y in 𝓝 x, (c.motion s ∘ p) (y,0) = 0 :=
    Eventually.of_forall fun y ↦ by simp [p,BundleChart.motion,h.center]
  have hr : ∀ᶠ y in 𝓝 (x,(0:ℝ)), gradient (c.value F ∘ u) (y,(c.motion s ∘ p) y) = 0 :=
    (hp.eventually he).mono fun _ hv ↦ (h.chart_root c hv.2).2
  have hl := local_reduction (a := c.scalar (firstTime F)) (b := fun _ ↦ 0)
    (c := c.scalar (secondTime F)) hf (expansion_near hc hx) ?_ hs hz hr
  · have eq : (fun y ↦ c.value F (u (y,c.motion s (p y)))) =
        fun y ↦ c.minimum F s (y.1,y.2^2) :=
      funext fun y ↦ c.value_motion F s (p y)
    have e := hl.2
    simp only [Function.comp_apply] at e
    rw [eq] at e
    convert e using 1
    funext y
    simpa [u,p,schur,fourth] using
      (h.component_coefficient c (firstTime F) (secondTime F) y).symm
  · filter_upwards [c.base.open_target.eventually_mem hx] with y hy
    have ee (w : V) : (c.value F ∘ u) ((y,0),w) = c.value F ((y,0),w) := by
      simp [p,u]
    refine ⟨by simp [u,p,BundleChart.value,A.zero],?_,?_,?_,rfl⟩
    · simpa only [gradient,ee] using (TubeData.chart_min hc hy).fderiv_eq_zero
    · simpa only [ee] using TubeData.chart_pos hc hy
    · simp [BundleChart.scalar,h₁]

end Hopf.Ambient.Reduction.Auxiliary
