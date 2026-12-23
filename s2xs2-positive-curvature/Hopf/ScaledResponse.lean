import Hopf.GraphReflection
import Hopf.SlopeMean
import Hopf.SlopeRegion
import Hopf.ScaledBackground

/-!
# A smooth expression for the contribution from moving the plane

At time h*k and slope h²*b, subtract the value on the fixed plane.
After factoring h⁴, evaluate the slope differential at an intermediate
point of the segment. Keep its parameter free on the entire closed interval.
-/

noncomputable section
open scoped ContDiff
namespace Hopf.Ambient.Deformation
open Cheeger Slope Set

def scaledResponse (h : ℝ) (x : SlopeData) : ℝ :=
  let z := x.1
  let b := x.2.1
  let k := x.2.2.1
  let r := x.2.2.2
  baseQuot h (dot z.1.1 z.1.2) b + k^2 * slopeCovector (h*k) z ((r*h^2) • b) b

attribute [local irreducible] baseQuot slopeCovector sec graphL graphQ fixedFactor

theorem scaledResponse_exact {z : Anchor} (hz : z ∈ anchors) {h k : ℝ}
    (ht : Admissible (h*k) 0) (b : Four) :
    ∃ r ∈ Icc (0 : ℝ) 1, 18 * sec (h*k) 0 (graphPlane z hz (h^2 • b)) =
      (h*k)^4 * fixedFactor (h*k) z + h^4 * scaledResponse h (z,b,k,r) := by
  obtain ⟨r, hr, e⟩ := slope_mean hz ht (h^2) b
  have a : 18 * sec 0 0 (graphPlane z hz (h^2 • b)) =
      h^4 * baseQuot h (dot z.1.1 z.1.2) b := baseQuot_exact hz h b
  refine ⟨r, hr, ?_⟩
  rw [e, a]
  dsimp only [scaledResponse]
  ring

theorem scaledResponse_zero {z : Anchor} (hz : z ∈ anchors) (b : Four) (k r : ℝ) :
    scaledResponse 0 (z,b,k,r) = 4 * graphQ z b + 4 * k^2 * graphL z b := by
  simp only [scaledResponse, baseQuot_zero, zero_mul, zero_pow (by decide : 2 ≠ 0),
    mul_zero, zero_smul, slopeCovector_zero hz, graphQ]
  ring

theorem smooth_scaledResponse (x : SlopeData) (hx : x ∈ slopeRegion) :
    ContDiffAt ℝ ∞ (fun y : ℝ × SlopeData ↦ scaledResponse y.1 y.2) (0,x) := by
  have hh : ContDiffAt ℝ ∞ (fun y : ℝ × SlopeData ↦ y.1) (0,x) := contDiffAt_fst
  have hz : ContDiffAt ℝ ∞ (fun y : ℝ × SlopeData ↦ y.2.1) (0,x) := contDiffAt_snd.fst
  have hb : ContDiffAt ℝ ∞ (fun y : ℝ × SlopeData ↦ y.2.2.1) (0,x) := contDiffAt_snd.snd.fst
  have hk : ContDiffAt ℝ ∞ (fun y : ℝ × SlopeData ↦ y.2.2.2.1) (0,x) :=
    contDiffAt_snd.snd.snd.fst
  have hr : ContDiffAt ℝ ∞ (fun y : ℝ × SlopeData ↦ y.2.2.2.2) (0,x) :=
    contDiffAt_snd.snd.snd.snd
  obtain ⟨lo, hi⟩ := bounds (z := x.1) hx.1
  have hC := smooth_dot hz.fst.fst hz.fst.snd
  have a := (baseQuot_smooth lo hi x.2.1).comp (0,x) (hh.prodMk (hC.prodMk hb))
  have m := smooth_slopeCovector (hh.mul hk) hz ((hr.mul (hh.pow 2)).smul hb)
    (by simpa using admissible_zero) hx.1
  exact a.add ((hk.pow 2).mul (m.clm_apply hb))

private theorem zero_pairing {x : SlopeData} {g : SlopeData → Four →L[ℝ] ℝ}
    (hg : ContDiffAt ℝ ∞ g x) (he : g x = 0) (hb : x.2.1 = 0) :
    HasFDerivAt (fun y : SlopeData ↦ y.2.2.1^2 * g y y.2.1) (0 : SlopeData →L[ℝ] ℝ) x := by
  have d : DifferentiableAt ℝ (fun y : SlopeData ↦ y.2.1) x := by fun_prop
  have a : HasFDerivAt (fun y : SlopeData ↦ g y y.2.1) (0 : SlopeData →L[ℝ] ℝ) x := by
    simpa [he, hb] using (hg.differentiableAt (by simp)).hasFDerivAt.clm_apply d.hasFDerivAt
  have k : DifferentiableAt ℝ (fun y : SlopeData ↦ y.2.2.1^2) x := by fun_prop
  simpa [he] using k.hasFDerivAt.fun_mul a

theorem scaledResponse_vanish {h : ℝ} {x : SlopeData} (hx : x ∈ slopeRegion)
    (hw : slopeWeight x = 0) (ht : Admissible (h*x.2.2.1) 0) :
    scaledResponse h x = 0 ∧ fderiv ℝ (scaledResponse h) x = 0 := by
  obtain ⟨he, hb⟩ := slopeWeight_zero hw
  obtain ⟨lo, hi⟩ := bounds (z := x.1) hx.1
  obtain ⟨ha, hd⟩ := baseQuot_vanish h lo hi
  let v := fun y : SlopeData ↦ (dot y.1.1.1 y.1.1.2, y.2.1)
  let g := fun y : SlopeData ↦ slopeCovector (h*y.2.2.1) y.1 ((y.2.2.2*h^2) • y.2.1)
  have hv : DifferentiableAt ℝ v x :=
    ((smooth_dot contDiffAt_fst.fst.fst contDiffAt_fst.fst.snd).prodMk
      contDiffAt_snd.fst).differentiableAt (by simp)
  have e : v x = (dot x.1.1.1 x.1.1.2, 0) := by simp only [v, hb]
  have d : HasFDerivAt (fun y : SlopeData ↦ baseQuot h (v y).1 (v y).2)
      (0 : SlopeData →L[ℝ] ℝ) x := by
    rw [← e] at hd
    simpa only [Function.comp_def, ContinuousLinearMap.zero_comp] using hd.comp x hv.hasFDerivAt
  have st : ContDiffAt ℝ ∞ (fun y : SlopeData ↦ h*y.2.2.1) x :=
    contDiffAt_const.mul contDiffAt_snd.snd.fst
  have sv : ContDiffAt ℝ ∞ (fun y : SlopeData ↦ (y.2.2.2*h^2) • y.2.1) x :=
    (contDiffAt_snd.snd.snd.mul contDiffAt_const).smul contDiffAt_snd.fst
  have hg : ContDiffAt ℝ ∞ g x := smooth_slopeCovector st contDiffAt_fst sv ht hx.1
  have eg : g x = 0 := by
    simp only [g, hb, smul_zero]
    exact slopeCovector_equator hx.1 he ht
  constructor
  · simp only [scaledResponse, hb, ha, map_zero, mul_zero, add_zero]
  · have k := d.add (zero_pairing hg eg hb)
    rw [zero_add] at k
    exact k.fderiv

end Hopf.Ambient.Deformation
