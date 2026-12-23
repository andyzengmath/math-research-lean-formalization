import Hopf.FirstDeformation
import Hopf.TorusCriterion

/-!
# The remaining coefficient estimates can be tested at just the equator

The common positive height coefficient excludes every other limiting
frame from the low-curvature test, including limits with collinear base.
-/

open Filter
open scoped Topology
namespace Hopf.Ambient.Deformation
open Cheeger

attribute [local irreducible] baseValue sec heightSq scaledAt

/-- The two sheared coefficient bounds near normalized tangent frames of the
distinguished torus. The nearby frame need not itself be equatorial. -/
def EquatorialControl : Prop :=
  ∀ q ∈ normalFrames, heightSq q = 0 → ∃ M a : ℝ, 0 < M ∧ 0 < a ∧
    ∀ᶠ p : ℝ × FrameData in 𝓝 (0,q),
      0 < p.1 → p.2 ∈ normalFrames → offDiagonal p.2.1 →
        baseValue p.1 p.2 < a*p.1^4 → scaledAt M p.1 p.2

theorem base_height :
    ∃ β δ : ℝ, 0 < β ∧ 0 < δ ∧ ∀ t, |t| < δ → ∀ q ∈ normalFrames,
      baseValue 0 q / 4096 + β * t^4 * heightSq q ≤ baseValue t q := by
  obtain ⟨β, δ, hβ, hd, bound⟩ := global_height
  refine ⟨β, δ, hβ, hd, fun t ht q hq ↦ ?_⟩
  let x : Frame ℝ := ⟨q.1,q.2.1,q.2.2,hq.1,hq.2.1,hq.2.2.1,normal_frame _ hq⟩
  have e (s : ℝ) : baseValue s q = 18 * sec s 0 x := by
    rw [baseValue]
    exact curve_zero s x
  rw [e 0, e t]
  exact (bound t ht).2 x hq

theorem equatorial_control_iff_low : EquatorialControl ↔ LowControl := by
  constructor
  · intro h q hq _
    by_cases e : heightSq q = 0
    · exact h q hq e
    obtain ⟨β, δ, hβ, hd, bound⟩ := base_height
    have hp : 0 < heightSq q := (heightSq_nonneg q).lt_of_ne (Ne.symm e)
    have c : ContinuousAt (fun p : ℝ × FrameData ↦ heightSq p.2) (0,q) :=
      (heightSq_continuous.comp continuous_snd).continuousAt
    have ct : ContinuousAt (fun p : ℝ × FrameData ↦ |p.1|) (0,q) := continuousAt_fst.abs
    refine ⟨1, β * (heightSq q/2), zero_lt_one, by positivity, ?_⟩
    filter_upwards [continuousAt_const.eventually_lt c (half_lt_self hp),
      ct.eventually_lt continuousAt_const (by simpa using hd)] with p he ht
    intro _ hn _ hl
    let x : Frame ℝ := ⟨p.2.1,p.2.2.1,p.2.2.2,hn.1,hn.2.1,hn.2.2.1,normal_frame _ hn⟩
    have h₀ : 0 ≤ baseValue 0 p.2 := by
      have heq : baseValue 0 p.2 = 18 * sec 0 0 x := by
        rw [baseValue]
        exact curve_zero 0 x
      rw [heq]
      exact mul_nonneg (by norm_num) (background_nonneg x)
    have step := bound p.1 ht p.2 hn
    have hg := mul_le_mul_of_nonneg_left he.le (show 0 ≤ β * p.1^4 by positivity)
    exfalso
    linarith only [h₀, hl, step, hg]
  · intro h q hq he
    let x : Frame ℝ := ⟨q.1,q.2.1,q.2.2,hq.1,hq.2.1,hq.2.2.1,normal_frame _ hq⟩
    exact h q hq ((background_limit x).mpr
      ⟨eC, by norm_num [dot, eC], (heightSq_zero q).mp he⟩)

theorem equatorial_control_iff_spatial :
    EquatorialControl ↔ ∃ a m δ : ℝ, Constants a m ∧ 0 < δ ∧ SpatialBounds a m δ :=
  equatorial_control_iff_low.trans low_control_iff_spatial

theorem theoremI_of_equatorial_control (h : EquatorialControl) : CurvatureConclusion :=
  theoremI_of_low_control (equatorial_control_iff_low.mp h)

end Hopf.Ambient.Deformation
