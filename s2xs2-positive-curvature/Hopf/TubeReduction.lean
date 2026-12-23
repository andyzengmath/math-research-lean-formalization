import Hopf.TubeCenter
import Hopf.TubeGradient
import Hopf.TubeMotion

/-!
# Reduction in a single tubular chart
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Tube

variable {B V : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- A pointwise Taylor hypothesis, with no differentiation of the estimated error.
The two resulting factorizations are smooth in both the base and time. -/
theorem local_reduction {f : (B × ℝ) × V → ℝ} {a b c : B × V → ℝ}
    {s : B × ℝ → V} {x : B}
    (hf : SmoothNear f ((x,0),0))
    (ht : ∀ᶠ y in 𝓝 (x,(0 : V)),
      TimeExpansion (fun t ↦ f ((y.1,t),y.2)) (a y) (b y) (c y))
    (h0 : ∀ᶠ y in 𝓝 x, f ((y,0),0) = 0 ∧ gradient f ((y,0),0) = 0 ∧
      PosHess (fun w ↦ f ((y,0),w)) 0 ∧ a (y,0) = 0 ∧ b (y,0) = 0)
    (hs : SmoothNear s (x,0)) (hz : ∀ᶠ y in 𝓝 x, s (y,0) = 0)
    (hc : ∀ᶠ q in 𝓝 (x,(0 : ℝ)), gradient f (q,s q) = 0) :
    Leading s 2 (fun y ↦ response (fun w ↦ f ((y,0),w)) (fun w ↦ a (y,w))) x ∧
      Leading (fun p ↦ f (p,s p)) 4 (fun y ↦
        coefficient (fun w ↦ f ((y,0),w)) (fun w ↦ a (y,w)) (c (y,0))) x := by
  obtain ⟨R,hR,he,hA⟩ := fiber_factor hf ht
  have hg := gradient_leading hf hR he hA (h0.mono fun _ e ↦ e.2.1)
  have hp := h0.mono fun _ e ↦ e.2.2.1
  have ha := center_factor hf ht (h0.mono fun _ e ↦ ⟨e.1,e.2.2.2⟩)
  have hu := motion_leading (a := fun y w ↦ a (y,w)) hf hs hz hp.self_of_nhds hc hg
  exact ⟨hu,reduced_leading hf hs hz hp hc ha hu⟩

end Hopf.Tube
