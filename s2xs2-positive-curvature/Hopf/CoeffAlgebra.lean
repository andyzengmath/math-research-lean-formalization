import Hopf.CoeffBend
import Hopf.CoeffBlock

/-!
# Scalar coefficients of the intrinsic and bending terms
-/

noncomputable section

namespace Hopf.Ambient.Reduction.Auxiliary

open Cheeger Surface

private def bendCenter (c s : ℝ) : ℝ :=
  (2-c) * shapeUV c s ^ 2 - (2+c) * shapeU c * shapeV c

private def bendX (c s : ℝ) : ℝ :=
  2 * ((2+c) * shapeU c * s * nWeight c ^ 2 - (2-c) * shapeUV c s * spinWeight c s)

private def bendY (c s : ℝ) : ℝ :=
  2 * ((2-c) * shapeUV c s * s * nWeight (-c) ^ 2 - (2+c) * shapeV c * spinWeight c s)

private def bendMode (c s d X Y : ℝ) : ℝ :=
  d^2 * bendCenter c s + d * (bendX c s * X + bendY c s * Y)

/-- The two normal indices separate the quadratic and the slope-linear contributions. -/
private theorem jetBend_split (c s a b : ℝ) (v : Four) :
    jetBend c s a b v =
      bendMode c s a (-v.2.2.1) v.2.2.2 + bendMode (-c) (-s) b (-v.1) v.2.1 := by
  have hspin : spinWeight (-c) (-s) = -spinWeight c s := by
    simp only [spinWeight, neg_neg]
    ring
  simp only [jetBend, raisedShape, shapePair, shapeEntry, tiltPair, connectionEntry,
    graphTilt, eU, eV, Prod.fst_swap, Prod.snd_swap, bendMode, bendCenter, bendX, bendY,
    neg_neg, hspin, mul_one, one_mul, zero_mul, mul_zero, add_zero, zero_add, sub_zero,
    zero_sub]
  ring

private theorem jet_center {c s : ℝ} (hp : 2+c ≠ 0) (hm : 2-c ≠ 0) (h : s^2 = 1-c^2) :
    3 * (bendCenter c s - correctionSecond c s / 12) = slopeCenter c := by
  simp only [bendCenter, shapeUV, shapeU, shapeV, correctionSecond, slopeCenter,
    nWeight, ← sub_eq_add_neg, h]
  field_simp
  ring

private theorem jet_x {c s : ℝ} (hp : 2+c ≠ 0) (hm : 2-c ≠ 0) (h : s^2 = 1-c^2) :
    3 * (s*nWeight (-c)^2/3 + bendX c s) =
      s*(c^3 - 3*c^2 + 26*c + 24) / (6*(2-c)^2*(2+c)^2) := by
  simp only [bendX, shapeU, shapeUV, spinWeight, nWeight, ← sub_eq_add_neg, h]
  field_simp
  ring

private theorem jet_y {c s : ℝ} (hp : 2+c ≠ 0) (hm : 2-c ≠ 0) (h : s^2 = 1-c^2) :
    3 * (alphaRate c s - 8*s*(1+c)*nWeight (-c)^3/12 + bendY c s) =
      -(s*(11*c + 14) / (2*(2-c)^3*(2+c))) := by
  simp only [alphaRate, bendY, shapeUV, shapeV, spinWeight, nWeight, ← sub_eq_add_neg,
    pow_succ s 2, h]
  field_simp
  ring

private theorem jet_mode {c s : ℝ} (hc : |c| ≤ 1) (hs : c^2+s^2 = 1) (d X Y : ℝ) :
    3 * (intrinsicPart c s d X Y + bendMode c s d X Y) =
      d * slopeLinear c s X Y + d^2 * slopeCenter c := by
  obtain ⟨hl, hu⟩ := abs_le.mp hc
  have hp : 2+c ≠ 0 := by linarith
  have hm : 2-c ≠ 0 := by linarith
  have h : s^2 = 1-c^2 := by linarith
  unfold intrinsicPart bendMode slopeLinear
  linear_combination d^2 * jet_center hp hm h +
    d * X * jet_x hp hm h + d * Y * jet_y hp hm h

theorem jet_algebra {c s : ℝ} (hc : |c| ≤ 1) (hs : c^2+s^2 = 1) (a b : ℝ) (v : Four) :
    3 * (intrinsicPart c s a (-v.2.2.1) v.2.2.2 +
      intrinsicPart (-c) (-s) b (-v.1) v.2.1 + jetBend c s a b v) =
      a * slopeLinear c s (-v.2.2.1) v.2.2.2 + a^2 * slopeCenter c +
      (b * slopeLinear (-c) (-s) (-v.1) v.2.1 + b^2 * slopeCenter (-c)) := by
  rw [jetBend_split, ← jet_mode hc hs a]
  have hc' : |-c| ≤ 1 := by simpa only [abs_neg] using hc
  have hs' : (-c)^2 + (-s)^2 = 1 := by simpa only [neg_sq] using hs
  rw [← jet_mode hc' hs' b]
  ring

end Hopf.Ambient.Reduction.Auxiliary
