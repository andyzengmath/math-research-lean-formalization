import Hopf.ProfileDerivative
import Hopf.ProfileImmersion
import Hopf.ProfileNormalization
import Hopf.ProfilePlaneIFT
import Hopf.ProfileChartTransfer

/-!
# Local plane coordinates for a general transverse choice
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Reduction

open Cheeger Deformation Slope

open Cheeger.Parametric

variable {L : Lifts} {b : ℝ} {e : OpenPartialHomeomorph Axes Four} {x : Four}

private theorem split_velocity {z : Anchor} (hz : z ∈ anchors)
    {c : ℝ → Anchor} (hc : ContDiffAt ℝ ∞ c 0) (ha : ∀ᶠ s in 𝓝 0, c s ∈ anchors)
    (he : c 0 = z) (h : NormalDirections L) (v a : Four)
    (hv : deriv (origin ∘ c) 0 + L z v = basisRate (center z hz) a) :
    deriv c 0 = 0 ∧ v = 0 := by
  subst z
  have ht := basisRate_mem_torusSpace (center_flat hz) a
  rw [← hv] at ht
  have h₀ := (h.transverse _ hz).inject v
    (((torusSpace _).add_mem_iff_right (anchor_velocity hc ha)).mp ht)
  rw [h₀, map_zero, add_zero] at hv
  exact ⟨anchor_immersion hc ha a hv,h₀⟩

/-- The flat directions and the chosen normal directions are independent even
after passing to the plane. -/
theorem local_kernel (h : NormalDirections L) (hb : Window L b)
    (he : AxisChart e) (hx : x ∈ e.target) (v : Parameters) (a : Four)
    (hv : fderiv ℝ (localColumns hb e) (x,0) v =
      basisRate (center (e.symm x).val (e.symm x).property) a) : v = 0 := by
  rw [local_derivative h hb he hx] at hv
  obtain ⟨hd,h₀⟩ := split_velocity (e.symm x).property (baseLine_smooth he hx v.1)
    (baseLine_anchors _ _ _) (baseLine_zero _ _ _) h v.2 a hv
  exact Prod.ext (baseLine_injective he hx hd) h₀

theorem local_regular (h : NormalDirections L) (hb : Window L b)
    (he : AxisChart e) (hx : x ∈ e.target) {l : Probe}
    (hl : calibrates l (center (e.symm x).val (e.symm x).property)) :
    let f := coordinates l ∘ (project hb ∘ locate e)
    ContDiffAt ℝ ∞ f (x,0) ∧ Function.Injective (fderiv ℝ f (x,0)) := by
  have hi := local_coordinates h hb hx hl
  have hc := local_smooth h hb he hx
  have hn : ContDiffAt ℝ ∞ (normalize l) (localColumns hb e (x,0)) := by
    rw [local_zero]
    exact normalize_smooth (ne_zero_of_eq_one (calibrated_minor hl))
  refine ⟨(hn.comp _ hc).congr_of_eventuallyEq hi, ?_⟩
  rw [hi.fderiv_eq, fderiv_comp _ (hn.differentiableAt (by simp))
    (hc.differentiableAt (by simp)), local_zero]
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro v hv
  obtain ⟨a,ha⟩ := normalize_kernel hl (w := fderiv ℝ (localColumns hb e) (x,0) v) hv
  exact local_kernel h hb he hx v a ha

theorem project_local (h : NormalDirections L) (hb : Window L b) (z : Axes) :
    (∀ᶠ p : Points × Points in 𝓝 ((z,0),(z,0)), project hb p.1 = project hb p.2 → p.1 = p.2) ∧
      ∀ᶠ p : Points in 𝓝 (z,0), 𝓝 (project hb p) ≤ map (project hb) (𝓝 p) := by
  obtain ⟨e,hz,he⟩ := axis_chart z
  obtain ⟨l,hl⟩ := exists_probe (center (e.symm (e z)).val (e.symm (e z)).property)
  obtain ⟨hs,hi⟩ := local_regular h hb he (e.map_source hz) hl
  have dim : Module.finrank ℝ Parameters = 8 := by
    norm_num [Parameters,Four,Module.finrank_prod]
  apply chart_transfer hz (project hb) (0 : Four)
  exact plane_local hl dim (project hb ∘ locate e) (e z,0) (project_zero _ _)
    (local_continuous h hb (e.map_source hz)) hs hi

end Hopf.Ambient.Reduction
