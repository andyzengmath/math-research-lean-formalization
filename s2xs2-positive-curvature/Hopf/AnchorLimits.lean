import Hopf.InteriorAxis

/-!
# Limits along anchors

The squared tilt descends to noncollinear bases. At either collinear locus, rotating
the second sphere point approaches each chosen anchor with its oriented axis fixed.
-/

noncomputable section

open scoped Topology
namespace Hopf.Ambient.Deformation

open Cheeger Filter

/-- Squared tilt computed from the cross product of the base points. -/
def baseTilt (p : E) : ℝ :=
  tiltSq (p, cross p.1 p.2) / (1 - (dot p.1 p.2)^2)

/-- Over a noncollinear base the oriented anchor has the base's squared tilt. -/
theorem baseTilt_eq {z : Anchor} (hz : z ∈ anchors)
    (h : |dot z.1.1 z.1.2| < 1) : baseTilt z.1 = tiltSq z := by
  obtain ⟨p, m⟩ := z
  obtain ⟨hp, hm, hx, hy⟩ := hz
  have hphase := phase_unit hp hm hx hy
  have hden : 0 < 1 - (dot p.1 p.2)^2 := sub_pos.mpr ((sq_lt_one_iff_abs_lt_one _).mpr h)
  have he := cross_along_anchor (p := p) hm ⟨hx, hy⟩
  have scale (u : Vec) : dot u (cross p.1 p.2) = dot m (cross p.1 p.2) * dot u m :=
    (congrArg (dot u) he).trans (dot_scale_right _ _ _)
  have hs : (dot m (cross p.1 p.2))^2 = 1 - (dot p.1 p.2)^2 := by linarith
  apply (div_eq_iff hden.ne').mpr
  change (dot eA (cross p.1 p.2))^2 + (dot eB (cross p.1 p.2))^2 = _
  rw [scale eA, scale eB, mul_pow, mul_pow, hs]
  unfold tiltSq
  ring

/-- The denominator of the base tilt is positive at each noncollinear base. -/
theorem baseTilt_continuous {p : E} (h : |dot p.1 p.2| < 1) : ContinuousAt baseTilt p := by
  have hd : 1 - (dot p.1 p.2)^2 ≠ 0 := (sub_pos.mpr ((sq_lt_one_iff_abs_lt_one _).mpr h)).ne'
  have hc : ContinuousAt (fun q : E ↦ cross q.1 q.2) p :=
    (smooth_cross contDiffAt_fst contDiffAt_snd).continuousAt
  have hdot : ContinuousAt (fun q : E ↦ dot q.1 q.2) p :=
    (smooth_dot contDiffAt_fst contDiffAt_snd).continuousAt
  exact ((tilt_smooth _).continuousAt.comp (continuousAt_id.prodMk hc)).div
    (continuousAt_const.sub (hdot.pow 2)) hd

private def turnAnchor (z : Anchor) (s : ℝ) : Anchor :=
  ((z.1.1, ((1-s^2)/(1+s^2)) • z.1.2 + (2*s/(1+s^2)) • cross z.2 z.1.2), z.2)

private theorem dot_combination (u v w : Vec) (a b : ℝ) :
    dot u (a • v + b • w) = a * dot u v + b * dot u w := by
  simp [dot]
  ring

private theorem turnAnchor_mem {z : Anchor} (hz : z ∈ anchors) (s : ℝ) :
    turnAnchor z s ∈ anchors := by
  obtain ⟨⟨x, y⟩, m⟩ := z
  obtain ⟨⟨hx, hy⟩, hm, hmx, hmy⟩ := hz
  have hor : dot y (cross m y) = 0 := by dsimp [dot, cross]; ring
  have hperp : dot m (cross m y) = 0 := by dsimp [dot, cross]; ring
  have hnorm : dot (cross m y) (cross m y) = 1 := calc
    _ = dot m m * dot y y - (dot m y)^2 := by dsimp [dot, cross]; ring
    _ = 1 := by rw [hm, hy, hmy]; norm_num
  have unit (a b : ℝ) : dot (a • y + b • cross m y) (a • y + b • cross m y) = a^2 + b^2 := by
    rw [dot_combination, dot_comm _ y, dot_comm _ (cross m y), dot_combination, dot_combination,
      dot_comm (cross m y) y, hor, hnorm, hy]
    ring
  refine ⟨⟨hx, ?_⟩, hm, hmx, ?_⟩
  · dsimp only [turnAnchor]
    rw [unit]
    field_simp
    ring
  · change dot m (_ • y + _ • cross m y) = 0
    rw [dot_combination, hmy, hperp]
    ring

private theorem turnAnchor_interior {z : Anchor} (hz : z ∈ anchors)
    (hend : ¬ |dot z.1.1 z.1.2| < 1) {s : ℝ} (hs : s ≠ 0) :
    |dot (turnAnchor z s).1.1 (turnAnchor z s).1.2| < 1 := by
  obtain ⟨⟨x, y⟩, m⟩ := z
  obtain ⟨hp, hm, hx, hy⟩ := hz
  have phaseEq := phase_unit hp hm hx hy
  change (dot x y)^2 + (dot m (cross x y))^2 = 1 at phaseEq
  change ¬ |dot x y| < 1 at hend
  have hsq : 1 ≤ (dot x y)^2 := le_of_not_gt (fun lt ↦ hend ((sq_lt_one_iff_abs_lt_one _).mp lt))
  have hsine : dot m (cross x y) = 0 := by nlinarith [sq_nonneg (dot m (cross x y))]
  have hcos : |dot x y| = 1 := by nlinarith [sq_abs (dot x y), abs_nonneg (dot x y)]
  have he : dot x (cross m y) = 0 := calc
    _ = -dot m (cross x y) := by dsimp [dot, cross]; ring
    _ = 0 := by rw [hsine, neg_zero]
  change |dot x (_ • y + _ • cross m y)| < 1
  rw [dot_combination, he, mul_zero, add_zero, abs_mul, hcos, mul_one, abs_div,
    abs_of_pos (by positivity : 0 < 1+s^2), div_lt_one (by positivity), abs_lt]
  constructor <;> nlinarith [sq_pos_of_ne_zero hs]

/-- Nonnegativity on the noncollinear anchors extends to each point of continuity on the
anchor set. The approximating curve keeps the oriented normal of the chosen anchor fixed. -/
theorem extend_anchors {f : Anchor → ℝ} (z : Anchor) (hz : z ∈ anchors)
    (h : ContinuousAt f z)
    (pos : ∀ q ∈ anchors, |dot q.1.1 q.1.2| < 1 → 0 ≤ f q) : 0 ≤ f z := by
  by_cases hinterior : |dot z.1.1 z.1.2| < 1
  · exact pos z hz hinterior
  have hzero : turnAnchor z 0 = z := by simp [turnAnchor]
  have hc : ContinuousAt (turnAnchor z) 0 := by
    unfold turnAnchor
    fun_prop (disch := norm_num)
  have ht : Tendsto (turnAnchor z) (𝓝[>] 0) (𝓝 z) := by
    simpa only [hzero] using (hc.continuousWithinAt (s := Set.Ioi 0)).tendsto
  apply ge_of_tendsto (h.tendsto.comp ht)
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact pos _ (turnAnchor_mem hz s) (turnAnchor_interior hz hinterior (ne_of_gt hs))

end Hopf.Ambient.Deformation
