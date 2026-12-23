import Hopf.ProfileActual
import Hopf.ProfilePatch

/-!
# Curvature on a normal chart
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Reduction

open Cheeger Deformation Slope

open Tube
open Cheeger.Parametric hiding curvature curvature_continuous

variable {f : Parameters → Plane} {a : Parameters} {l : Probe} {R : Columns → Parameters}

theorem Recovered.domain_near (h : Recovered f a l R) :
    ∀ᶠ p in 𝓝 a, f p ∈ domain l := by
  have hn : minor l (coordinates l (f a)) ≠ 0 := by
    obtain ⟨x,_,hc,hx⟩ := coordinates_spec h.1
    rw [← hx,calibrated_minor hc]
    exact one_ne_zero
  have hc := (minor_smooth l).continuous.continuousAt.comp h.2.1.self_of_nhds.continuousAt
  filter_upwards [hc.eventually_ne hn] with p hp
  by_contra he
  apply hp
  have hz : minor l (columns (representative (f p))) = 0 := not_ne_iff.mp he
  change minor l (normalize l (columns (representative (f p)))) = 0
  unfold Cheeger.Parametric.normalize
  rw [hz]
  simp [minor]

theorem Recovered.curvature_smooth (h : Recovered f a l R) {t : ℝ}
    (ht : Admissible t 0) : ContDiffAt ℝ ∞ (fun p ↦ curvature (f p) t) a := by
  have hs := family_smooth ht (coordinates_mem h.1)
  have hf := h.2.1.self_of_nhds
  have he := hs.comp a (f := fun p ↦ (t,(0 : ℝ),coordinates l (f p)))
    (contDiffAt_const.prodMk (contDiffAt_const.prodMk hf))
  apply (contDiffAt_const.mul he).congr_of_eventuallyEq
  filter_upwards [h.domain_near] with p hp
  exact congrArg (2 * ·) (family_coordinates t 0 hp)

end Hopf.Ambient.Reduction
