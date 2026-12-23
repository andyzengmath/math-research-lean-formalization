import Hopf.TubeCalculus
import Hopf.TubeDifferential
import Hopf.TubeGrowth

/-!
# Implicit critical points of the vertical restriction
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Tube

variable {P V : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {f : P × V → ℝ} {p : P} {v : V} {r b : ℝ}

theorem implicit_root (hf : ContDiffAt ℝ ∞ f (p,v))
    (hpos : PosHess (fun w ↦ f (p,w)) v) (hv : RootIn r (fun w ↦ f (p,w)) v) :
    ∃ s : P → V, ContDiffAt ℝ ∞ s p ∧ s p = v ∧
      ∀ᶠ x in 𝓝 p, RootIn r (fun w ↦ f (x,w)) (s x) := by
  have hg := smooth_gradient hf
  have hi : (fderiv ℝ (gradient f) (p,v) ∘L .inr ℝ P V).IsInvertible := by
    rw [← verticalD_eq (hg.differentiableAt (by simp))]
    exact hpos.invertible
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  let s := hg.implicitFunction hn hi
  have hs : ContDiffAt ℝ ∞ s p := hg.contDiffAt_implicitFunction hn hi
  have he : s p = v := hg.implicitFunction_apply_self hn hi
  refine ⟨s,hs,he,?_⟩
  have hl : ‖s p‖ < r := by rw [he]; exact hv.1
  filter_upwards [hs.continuousAt.norm.eventually (Iio_mem_nhds hl),
    hg.eventually_apply_implicitFunction hn hi] with x hx hgx
  exact ⟨hx,hgx.trans hv.2⟩

/-- Any choice of critical points in a uniformly convex ball agrees locally
with the implicit branch. In particular its regularity requires no choice of coordinates. -/
theorem smooth_root {s : P → V} (hf : ContDiffAt ℝ ∞ f (p,s p)) (hb : 0 < b)
    (h : ∀ᶠ x in 𝓝 p, StrongBall r b (fun w ↦ f (x,w)) ∧
      RootIn r (fun w ↦ f (x,w)) (s x)) :
    ContDiffAt ℝ ∞ s p := by
  obtain ⟨hg,hs⟩ := h.self_of_nhds
  obtain ⟨u,hu,_,he⟩ := implicit_root hf (hg.positive hb hs.1) hs
  apply hu.congr_of_eventuallyEq
  filter_upwards [h,he] with x hx hr
  exact root_unique hb hx.1 hx.2 hr

end Hopf.Tube
