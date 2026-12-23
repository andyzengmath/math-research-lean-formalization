import Hopf.TubeAverage
import Hopf.TubeDifferential
import Hopf.TubeMoments

/-!
# The two Hessian integrals on a stationary graph
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Tube

variable {P V : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

def meanForm (f : P × V → ℝ) (s : P → V) (g : ℝ → ℝ) (p : P) : Form V :=
  radialMean (fiberHessian f) g (p,s p)

variable {f : P × V → ℝ} {s : P → V} {p : P}

theorem meanForm_smooth (hf : SmoothNear f (p,0)) (hs : SmoothNear s p)
    (hz : s p = 0) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    SmoothNear (meanForm f s g) p := by
  have h : SmoothNear (fiberHessian f) (p,0) :=
    hf.mono fun _ hq ↦ smooth_fiberHessian hq
  have ht : Tendsto (fun q ↦ (q,s q)) (𝓝 p) (𝓝 (p,0)) := by
    rw [← hz]
    exact (continuousAt_id.prodMk hs.self_of_nhds.continuousAt).tendsto
  filter_upwards [hs,ht.eventually (smooth_radialMean h hg)] with q hs' hq
  exact hq.comp q (contDiffAt_id.prodMk hs')

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem meanForm_center (f : P × V → ℝ) (hz : s p = 0) :
    meanForm f s (fun _ ↦ 1) p = fiberHessian f (p,0) := by
  rw [meanForm,hz,radialMean_zero]

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem meanForm_half (f : P × V → ℝ) (hz : s p = 0) :
    meanForm f s id p = (1/2 : ℝ) • fiberHessian f (p,0) := by
  rw [meanForm,hz,radialMean_id_zero]

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
private theorem meanForm_one (f : P × V → ℝ) (s : P → V) (q : P) :
    meanForm f s (fun _ ↦ 1) q =
      ∫ t in (0 : ℝ)..1, hess (fun w ↦ f (q,w)) (t • s q) := by
  simp only [meanForm, radialMean, one_smul, fiberHessian]

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
private theorem meanForm_weighted (f : P × V → ℝ) (s : P → V) (q : P) :
    meanForm f s id q =
      ∫ t in (0 : ℝ)..1, t • hess (fun w ↦ f (q,w)) (t • s q) := rfl

/-- The first integral controls the displacement. The weight in the second
comes from stationarity at the far endpoint. -/
theorem stationary_identities (hf : SmoothNear f (p,0)) (hs : ContinuousAt s p)
    (hz : s p = 0) (hc : ∀ᶠ q in 𝓝 p, gradient f (q,s q) = 0) :
    ∀ᶠ q in 𝓝 p,
      meanForm f s (fun _ ↦ 1) q (s q) = -gradient f (q,0) ∧
      f (q,s q) = f (q,0) - meanForm f s id q (s q) (s q) := by
  have ht : Tendsto (fun q ↦ (q,s q)) (𝓝 p) (𝓝 (p,0)) := by
    rw [← hz]
    exact (continuousAt_id.prodMk hs).tendsto
  filter_upwards [hc, ht.eventually (eventually_contDiffAt_radial hf)] with q hq hd
  let F := fun w ↦ f (q,w)
  have he : fderiv ℝ F (s q) = 0 := hq
  have hv : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ F (t • s q) :=
    fun t ht ↦ fiber_smooth (hd t ht)
  rw [meanForm_one, meanForm_weighted]
  have e := gradient_moment (f := F) (w := s q) hv
  rw [he, zero_sub] at e
  exact ⟨e.symm, stationary_moment (f := F) (w := s q) hv he⟩

end Hopf.Tube
