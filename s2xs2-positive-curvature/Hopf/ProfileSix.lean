import Hopf.ProfileRecenter

/-!
# A positive quadratic lower bound in all six normal coordinates
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Reduction

open Cheeger Deformation Slope

open Tube
open Cheeger.Parametric hiding curvature curvature_continuous

def sixSquares (p : Parameters) : ℝ :=
  p.1.2.2.1^2 + p.1.2.2.2^2 + p.2.1^2 + p.2.2.1^2 + p.2.2.2.1^2 + p.2.2.2.2^2

theorem sixSquares_zero (p : Parameters) :
    sixSquares p = 0 ↔ p.1.2.2 = 0 ∧ p.2 = 0 := by
  simp (disch := positivity) only [sixSquares, add_eq_zero_iff_of_nonneg,
    sq_eq_zero_iff,Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, and_assoc]

theorem sixSquares_le (p : Parameters) (t : ℝ) :
    min (1/4) (t^4) * sixSquares p ≤ ‖p.2‖^2 + t^4 * (p.1.2.2.1^2 + p.1.2.2.2^2) := by
  have h : p.2.1^2 + p.2.2.1^2 + p.2.2.2.1^2 + p.2.2.2.2^2 ≤ 4 * ‖p.2‖^2 := by
    have hm := (le_refl (‖p.2‖^2))
    conv_lhs at hm => simp only [prod_norm_sq, Real.norm_eq_abs, sq_abs]
    simp only [max_le_iff] at hm
    linarith only [hm.1,hm.2.1,hm.2.2.1,hm.2.2.2]
  have a := mul_le_mul_of_nonneg_right (min_le_left (1/4 : ℝ) (t^4))
    (show 0 ≤ p.2.1^2 + p.2.2.1^2 + p.2.2.2.1^2 + p.2.2.2.2^2 by positivity)
  have c := mul_le_mul_of_nonneg_right (min_le_right (1/4 : ℝ) (t^4))
    (show 0 ≤ p.1.2.2.1^2 + p.1.2.2.2^2 by positivity)
  unfold sixSquares
  linarith only [h,a,c]

variable {b r δ C t : ℝ} {hb : Window directions b} {s : Motion}
  {e : OpenPartialHomeomorph Axes Four} {x : Four}

theorem ProfileLaw.shifted_lower (h : ProfileLaw hb r δ C s) (ht : |t| ≤ δ)
    (he : AxisChart e) (hx : x ∈ e.target) :
    ∀ᶠ p : Parameters in 𝓝 (x,0),
      min r (4/63) * (‖p.2‖^2 + t^4 * tiltSq (e.symm p.1).val) ≤
        curvature (centeredMap hb e s t p) t ∧
      (p.2 = 0 → tiltSq (e.symm p.1).val = 0 →
        curvature (centeredMap hb e s t p) t = 0) := by
  let u (y : Four) := s (e.symm y) t
  have ht' := h.inside ht
  have hv : ‖(recenter u (x,0)).2‖ < r := by
    simpa [recenter,u] using (h.section_min.root (e.symm x) t ht').1
  have hc := (recenter_smooth (h.slice_smooth ht he hx) 0).self_of_nhds.continuousAt
  filter_upwards [hc.snd.norm.eventually_lt continuousAt_const hv] with p hp
  have hl := h.lower ht (e.symm p.1) (v := p.2 + s (e.symm p.1) t) hp
  rw [add_sub_cancel_right] at hl
  refine ⟨hl,?_⟩
  intro hw hz
  have hm := centered_minimum h.section_min ht' hz
  change curvature (project hb (e.symm p.1,p.2 + s (e.symm p.1) t)) t = 0
  rw [hw, zero_add]
  exact (at_minimum h.section_min ht' (e.symm p.1)).symm.trans hm.2.1

end Hopf.Ambient.Reduction
