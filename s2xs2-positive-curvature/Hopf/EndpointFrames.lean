import Hopf.TorusBound

/-!
# Limitation of the comparison using the normal to the base points

Approach either collinear locus while the common normal of the two base
points stays horizontal. The limiting two-plane is nevertheless tangent
to the distinguished equatorial torus.
-/

noncomputable section
open scoped ContDiff Topology
namespace Hopf.Ambient.Deformation
open Cheeger Filter

private def ends (a s : ℝ) : E :=
  (eB, (0, a * ((1-s^2)/(1+s^2)), 2*s/(1+s^2)))

private theorem unit_ends {a : ℝ} (ha : a^2 = 1) (s : ℝ) : unitSphereProduct (ends a s) := by
  constructor
  · norm_num [ends, dot, eB]
  · change dot (0, a * ((1-s^2)/(1+s^2)), 2*s/(1+s^2))
      (0, a * ((1-s^2)/(1+s^2)), 2*s/(1+s^2)) = (1 : ℝ)
    simp only [dot, ← sq, mul_pow, ha, one_mul]
    field_simp
    ring

private def endFrame (a : ℝ) (ha : a^2 = 1) (s : ℝ) : Frame ℝ where
  p := ends a s
  u := axisFrame.u
  v := axisFrame.v
  hp := unit_ends ha s
  hu := by simp [axisFrame, equatorFrame, torusFrame, tangentAt, ends, torusU, cross,
    dot, eB, eC, zero3]
  hv := by simp [axisFrame, equatorFrame, torusFrame, tangentAt, ends, torusV, cross,
    dot, eB, eC, zero3]
  independent := axisFrame.independent

private theorem end_cosine (a s : ℝ) :
    dot (ends a s).1 (ends a s).2 = a * ((1-s^2)/(1+s^2)) := by
  simp [ends, dot, eB]

private theorem end_interior {a : ℝ} (ha : a^2 = 1) {s : ℝ} (hs : 0 < s) :
    |dot (ends a s).1 (ends a s).2| < 1 := by
  have e : |a| = 1 := by nlinarith [sq_abs a, abs_nonneg a]
  rw [end_cosine, abs_mul, e, one_mul, abs_div, abs_of_pos (by positivity : 0 < 1+s^2),
    div_lt_one (by positivity), abs_lt]
  constructor <;> nlinarith [sq_pos_of_pos hs]

attribute [local irreducible] sec sectionValue

private theorem end_zero {a : ℝ} (ha : a^2 = 1) {t : ℝ} (ht : Admissible t 0) :
    sec t 0 (endFrame a ha 0) = 0 := by
  let x := endFrame a ha 0
  have hc : dot (eC : Vec) eC = 1 := by norm_num [eC, dot]
  have p : aligned eC x.p := by simp [aligned, x, endFrame, ends, eB, eC, dot]
  have u : aligned eC x.u := by
    simp [aligned, x, endFrame, axisFrame, equatorFrame, torusFrame, torusU, eB, eC,
      zero3, cross, dot]
  have v : aligned eC x.v := by
    simp [aligned, x, endFrame, axisFrame, equatorFrame, torusFrame, torusV, eB, eC,
      zero3, cross, dot]
  have he : tiltSq (x.p, eC) = 0 := by simp [tiltSq, dot, eA, eB, eC]
  have e := torus_factor (x := x) t hc p u v
  rw [(fixedFactor_equator (z := (x.p,eC)) ht ⟨x.hp, hc, p⟩ he).1, mul_zero] at e
  exact (mul_eq_zero.mp e).resolve_left (by norm_num)

/-- At every fixed admissible time the absolute curvature can be arbitrarily small
over noncollinear pairs near either endpoint, even with squared tilt one. -/
theorem endpoint_frames {a : ℝ} (ha : a^2 = 1) {t : ℝ} (ht : Admissible t 0)
    {d ε : ℝ} (hd : 0 < d) (he : 0 < ε) :
    ∃ x : Frame ℝ, |dot x.p.1 x.p.2| < 1 ∧ |dot x.p.1 x.p.2 - a| < d ∧
      (x.p,eA) ∈ anchors ∧ tiltSq (x.p,eA) = 1 ∧ |18 * sec t 0 x| < ε := by
  have hp : ContDiffAt ℝ ∞ (ends a) 0 := by
    unfold ends
    fun_prop (disch := norm_num)
  have hc := (smooth_dot hp.fst hp.snd).continuousAt
  have e : dot (ends a 0).1 (ends a 0).2 = a := by simp [end_cosine]
  have hnear : ∀ᶠ s in 𝓝 (0 : ℝ), |dot (ends a s).1 (ends a s).2 - a| < d :=
    (hc.sub continuousAt_const).abs.eventually_lt continuousAt_const (by simpa [e] using hd)
  have hf : ContDiffAt ℝ ∞ (fun s ↦ sec t 0 (endFrame a ha s)) 0 := by
    unfold sec
    exact smooth_sectionValue contDiffAt_const contDiffAt_const hp contDiffAt_const
      contDiffAt_const ht (unit_ends ha 0) axisFrame.independent
  have hsmall : ∀ᶠ s in 𝓝 (0 : ℝ), |18 * sec t 0 (endFrame a ha s)| < ε :=
    (continuousAt_const.mul hf.continuousAt).abs.eventually_lt continuousAt_const
      (by simpa [end_zero ha ht] using he)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (hnear.and hsmall)
  obtain ⟨near, small⟩ := hball (y := δ/2)
    (by simpa only [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)] using half_lt_self hδ)
  refine ⟨endFrame a ha (δ/2), end_interior ha (half_pos hδ), near,
    ⟨unit_ends ha _, ?_, ?_, ?_⟩, ?_, small⟩ <;>
    norm_num [endFrame, ends, eA, eB, dot, tiltSq]

end Hopf.Ambient.Deformation
