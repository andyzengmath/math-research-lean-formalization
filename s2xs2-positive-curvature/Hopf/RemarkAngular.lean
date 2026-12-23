import Hopf.RemarkMetrics

/-!
# Angular restriction of the auxiliary tensors

The two bending terms vanish on pairs of angular vectors, including the terms pulled back by
a factor antipode. The diagonal rotation one-forms supply the entire quadratic term.
-/

noncomputable section
namespace Hopf.Ambient.Reduction.Auxiliary

open Cheeger Deformation Cheeger.Parametric

def angularVector (z : Anchor) (i : ℝ × ℝ) : E := torusVector z.1 z.2 i.1 i.2

def angularBase (i j : ℝ × ℝ) : ℝ :=
  (2 * (i.1 * j.1 + i.2 * j.2) - (i.1 * j.2 + i.2 * j.1)) / 6

theorem half_angular {z : Anchor} (hz : z ∈ anchors) (i j : ℝ × ℝ) :
    half z.1 (angularVector z i) (angularVector z j) = angularBase i j := by
  change 1/2 * metric 1 z.1 (torusVector _ _ _ _) (torusVector _ _ _ _) = _
  rw [metric_torusVector (by norm_num) hz.1 hz.2.1 hz.2.2]
  unfold angularBase
  ring

private theorem angular_cross_dot (a m x : Vec) (hx : dot x x = 1) (hmx : dot m x = 0)
    (r : ℝ) : dot (scale3 r (cross m x)) (cross a x) = r * dot a m := by
  have h : dot (cross a x) (cross m x) = dot a m * dot x x - dot a x * dot m x := by
    dsimp [dot, cross]
    ring
  rw [dot_comm, dot_scale_right, h, hx, hmx]
  ring

private theorem half_rotations_angular {z : Anchor} (hz : z ∈ anchors) (a b : Vec)
    (i : ℝ × ℝ) :
    half z.1 (cross a z.1.1, cross b z.1.2) (angularVector z i) =
      ((2*i.1 - i.2) * dot a z.2 + (2*i.2 - i.1) * dot b z.2) / 6 := by
  change 1/2 * metric 1 z.1 _ (torusVector _ _ _ _) = _
  rw [metric_symm (by norm_num) _ _ _, metric_apply, primal_torusVector (by norm_num) hz.1 hz.2.2]
  change 1/2 * (dot (scale3 _ _) _ + dot (scale3 _ _) _) = _
  rw [angular_cross_dot _ _ _ hz.1.1 hz.2.2.1, angular_cross_dot _ _ _ hz.1.2 hz.2.2.2]
  ring

/-- Pair the lowered diagonal rotation with any tangent vector of the common torus. -/
theorem half_orbit_angular {z : Anchor} (hz : z ∈ anchors) (a : Vec) (i : ℝ × ℝ) :
    half z.1 (orbit z.1 a) (angularVector z i) = angularAlpha a z.2 i := by
  rw [orbit, half_rotations_angular hz]
  change _ = dot a z.2 * (i.1 + i.2) / 6
  ring

private theorem half_cross_rotations {z : Anchor} (hz : z ∈ anchors) (i : ℝ × ℝ) :
    half z.1 (rotateX z.1 z.1.2) (angularVector z i) = 0 ∧
      half z.1 (rotateY z.1 z.1.1) (angularVector z i) = 0 := by
  have hc (x : Vec) : cross (0 : Vec) x = 0 := by simp [cross]
  have hd : dot (0 : Vec) z.2 = 0 := by simp [dot]
  constructor
  · simpa [rotateX, hc, hd, dot_comm z.1.2 z.2, hz.2.2.2] using
      half_rotations_angular hz z.1.2 0 i
  · simpa [rotateY, hc, hd, dot_comm z.1.1 z.2, hz.2.2.1] using
      half_rotations_angular hz 0 z.1.1 i

theorem mode_angular {z : Anchor} (hz : z ∈ anchors) (a : Vec) (i j : ℝ × ℝ) :
    mode a z.1 (angularVector z i) (angularVector z j) = 0 := by
  simp [mode, symProd_apply, (half_cross_rotations hz i).1, (half_cross_rotations hz i).2,
    (half_cross_rotations hz j).1, (half_cross_rotations hz j).2]

private theorem bendModes_angular {z : Anchor} (hz : z ∈ anchors) (J : E →L[ℝ] E)
    (hJ : (J z.1, z.2) ∈ anchors)
    (hvec : ∀ i, J (angularVector z i) = angularVector (J z.1, z.2) i) (i j : ℝ × ℝ) :
    bendModes J z.1 (angularVector z i) (angularVector z j) = 0 := by
  change mode eA z.1 _ _ + mode eB (J z.1) (J _) (J _) = 0
  rw [mode_angular hz, hvec, hvec, mode_angular hJ, add_zero]

private theorem dot_neg_both (x : Vec) : dot (-x) (-x) = dot x x := by simp [dot]

private theorem dot_neg_second (m x : Vec) : dot m (-x) = -dot m x := by
  dsimp [dot]
  ring

private theorem angular_neg (m x : Vec) (r : ℝ) :
    -scale3 r (cross m x) = scale3 r (cross m (-x)) := by
  ext <;> dsimp [scale3, cross] <;> ring

theorem bendModes_antipodeX_angular {z : Anchor} (hz : z ∈ anchors) (i j : ℝ × ℝ) :
    bendModes antipodeX z.1 (angularVector z i) (angularVector z j) = 0 := by
  apply bendModes_angular hz
  · exact ⟨⟨(dot_neg_both _).trans hz.1.1, hz.1.2⟩, hz.2.1,
      (dot_neg_second z.2 z.1.1).trans (by rw [hz.2.2.1, neg_zero]), hz.2.2.2⟩
  · intro k
    exact Prod.ext (angular_neg _ _ _) rfl

theorem bendModes_antipodeY_angular {z : Anchor} (hz : z ∈ anchors) (i j : ℝ × ℝ) :
    bendModes antipodeY z.1 (angularVector z i) (angularVector z j) = 0 := by
  apply bendModes_angular hz
  · exact ⟨⟨hz.1.1, (dot_neg_both _).trans hz.1.2⟩, hz.2.1, hz.2.2.1,
      (dot_neg_second z.2 z.1.2).trans (by rw [hz.2.2.2, neg_zero])⟩
  · intro k
    exact Prod.ext rfl (angular_neg _ _ _)

theorem correction_angular {z : Anchor} (hz : z ∈ anchors) (f : ℝ → ℝ) (i j : ℝ × ℝ) :
    correction f z.1 (angularVector z i) (angularVector z j) =
      paired f z * (i.1 + i.2) * (j.1 + j.2) / 36 := by
  simp [correction, rotationSq_apply, half_orbit_angular hz, angularAlpha, paired]
  ring

theorem direct_angular {z : Anchor} (hz : z ∈ anchors) (s : ℝ) (i j : ℝ × ℝ) :
    direct s z.1 (angularVector z i) (angularVector z j) =
      angularBase i j + s^2 * directTensor z i j := by
  simp [direct, half_angular hz, bendModes_antipodeX_angular hz, correction_angular hz,
    directTensor_apply]
  ring

theorem wulle_angular {z : Anchor} (hz : z ∈ anchors) (s : ℝ) (i j : ℝ × ℝ) :
    wulle s z.1 (angularVector z i) (angularVector z j) =
      angularBase i j + s^2 * (paired wulleCorrection z * (i.1+i.2) * (j.1+j.2) / 24) := by
  simp [wulle, half_angular hz, bendModes_antipodeY_angular hz, correction_angular hz]
  ring

private theorem quadratic_zero_rate (a b : ℝ) :
    HasDerivAt (fun s : ℝ ↦ a + s^2 * b) 0 0 := by
  simpa [Pi.add_def] using (hasDerivAt_const (0 : ℝ) a).add ((hasDerivAt_pow 2 0).mul_const b)

theorem direct_angular_zero_rate {z : Anchor} (hz : z ∈ anchors) (i j : ℝ × ℝ) :
    HasDerivAt (fun s ↦ direct s z.1 (angularVector z i) (angularVector z j)) 0 0 := by
  simp_rw [direct_angular hz]
  exact quadratic_zero_rate _ _

theorem wulle_angular_zero_rate {z : Anchor} (hz : z ∈ anchors) (i j : ℝ × ℝ) :
    HasDerivAt (fun s ↦ wulle s z.1 (angularVector z i) (angularVector z j)) 0 0 := by
  simp_rw [wulle_angular hz]
  exact quadratic_zero_rate _ _

theorem direct_angular_zero_tilt {z : Anchor} (hz : z ∈ anchors) (h : tiltSq z = 0)
    (s : ℝ) (i j : ℝ × ℝ) :
    direct s z.1 (angularVector z i) (angularVector z j) = angularBase i j := by
  simp [direct_angular hz, directTensor_apply, paired_zero _ h]

theorem wulle_angular_zero_tilt {z : Anchor} (hz : z ∈ anchors) (h : tiltSq z = 0)
    (s : ℝ) (i j : ℝ × ℝ) :
    wulle s z.1 (angularVector z i) (angularVector z j) = angularBase i j := by
  simp [wulle_angular hz, paired_zero _ h]

end Hopf.Ambient.Reduction.Auxiliary
