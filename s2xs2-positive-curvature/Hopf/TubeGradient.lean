import Hopf.TubeLeading

/-!
# Leading term of the normal gradient
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Tube

variable {B V : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem eventually_fiber_eq {P W Z : Type} [TopologicalSpace P] [TopologicalSpace W]
    [Zero W]
    {g h : P × W → Z} {p : P} (he : g =ᶠ[𝓝 (p, 0)] h) :
    ∀ᶠ y in 𝓝 p, (fun w ↦ g (y, w)) =ᶠ[𝓝 0] fun w ↦ h (y, w) := by
  have hc : Continuous (fun y : P ↦ (y, (0 : W))) := continuous_id.prodMk continuous_const
  filter_upwards [(hc.tendsto p).eventually he.eventuallyEq_nhds] with y hy
  exact hy.comp_tendsto (continuous_const.prodMk continuous_id).continuousAt

/-- Differentiate the time factorization in the normal variable at the zero section. -/
theorem gradient_leading {f R : (B × ℝ) × V → ℝ} {a : B × V → ℝ} {x : B}
    (hf : SmoothNear f ((x, 0), 0)) (hr : SmoothNear R ((x, 0), 0))
    (h : ∀ᶠ q in 𝓝 ((x, (0 : ℝ)), (0 : V)), f q = f ((q.1.1, 0), q.2) + q.1.2 ^ 2 * R q)
    (ha : ∀ᶠ y in 𝓝 (x, (0 : V)), R ((y.1, 0), y.2) = a y)
    (hz : ∀ᶠ y in 𝓝 x, gradient f ((y, 0), 0) = 0) :
    Leading (fun p ↦ gradient f (p, 0)) 2 (fun y ↦ fderiv ℝ (fun w ↦ a (y, w)) 0) x := by
  have hc : Continuous (fun p : B × ℝ ↦ (p, (0 : V))) := continuous_id.prodMk continuous_const
  have hR := (hc.tendsto (x, 0)).eventually hr
  refine ⟨fun p ↦ gradient R (p, 0), ?_, ?_, ?_⟩
  · filter_upwards [hR] with p hp
    exact (smooth_gradient hp).comp p (contDiffAt_id.prodMk contDiffAt_const)
  · have hc₀ : Continuous (fun p : B × ℝ ↦ ((p.1, (0 : ℝ)), (0 : V))) := by fun_prop
    have he := eventually_fiber_eq (g := f)
      (h := fun q ↦ f ((q.1.1, 0), q.2) + q.1.2 ^ 2 * R q) h
    filter_upwards [he, hR, (hc₀.tendsto (x, 0)).eventually hf,
      (continuous_fst.tendsto (x, (0 : ℝ))).eventually hz] with p hep hRp hfp hzp
    have hdf : HasFDerivAt (fun w ↦ f ((p.1, 0), w)) (gradient f ((p.1, 0), 0)) 0 :=
      ((fiber_smooth hfp).differentiableAt (by simp)).hasFDerivAt
    have hdR : HasFDerivAt (fun w ↦ R (p, w)) (gradient R (p, 0)) 0 :=
      ((fiber_smooth hRp).differentiableAt (by simp)).hasFDerivAt
    rw [hzp] at hdf
    simpa only [gradient, zero_add] using
      ((hdf.add (hdR.const_mul (p.2 ^ 2))).congr_of_eventuallyEq hep).fderiv
  · filter_upwards [eventually_fiber_eq (g := fun y ↦ R ((y.1, 0), y.2)) (h := a) ha] with y hy
    exact hy.fderiv_eq

end Hopf.Tube
