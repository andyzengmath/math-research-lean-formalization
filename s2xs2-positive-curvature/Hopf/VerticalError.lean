import Hopf.FrameVelocity
import Hopf.TorusFamily
import Hopf.EquatorDistance
import Hopf.LiftSplitting
import Hopf.Normalized

/-!
# Vertical coordinates near aligned frames

The six squared vertical coordinates are controlled by the product-norm displacement
from an aligned frame and the squared tilt of its common unit axis.
-/

noncomputable section

namespace Hopf.Ambient.Deformation

open Cheeger Filter
open scoped Topology

/-- Sum of the squared vertical coordinates of both sphere components. -/
def verticalSq (u : E) : ℝ := (zs u) ^ 2 + (zt u) ^ 2

/-- Sum of the vertical squares of the base point and the two frame columns. -/
def heightSq (q : Columns) : ℝ := verticalSq q.1 + verticalSq q.2.1 + verticalSq q.2.2

private theorem verticalSq_nonneg (u : E) : 0 ≤ verticalSq u :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem heightSq_nonneg (q : Columns) : 0 ≤ heightSq q :=
  add_nonneg (add_nonneg (verticalSq_nonneg _) (verticalSq_nonneg _)) (verticalSq_nonneg _)

private theorem verticalSq_zero (u : E) : verticalSq u = 0 ↔ aligned eC u := by
  change zs u ^ 2 + zt u ^ 2 = 0 ↔ zs u = 0 ∧ zt u = 0
  rw [add_eq_zero_iff_of_nonneg (sq_nonneg (zs u)) (sq_nonneg (zt u))]
  simp only [sq_eq_zero_iff]

theorem heightSq_zero (q : Columns) :
    heightSq q = 0 ↔ aligned eC q.1 ∧ aligned eC q.2.1 ∧ aligned eC q.2.2 := by
  rw [heightSq,
    add_eq_zero_iff_of_nonneg (add_nonneg (verticalSq_nonneg _) (verticalSq_nonneg _))
      (verticalSq_nonneg _),
    add_eq_zero_iff_of_nonneg (verticalSq_nonneg _) (verticalSq_nonneg _)]
  simp only [verticalSq_zero, and_assoc]

theorem heightSq_continuous : Continuous heightSq := by
  unfold heightSq verticalSq zs zt dot
  fun_prop

/-- The projection of the vertical axis onto the plane normal to `m` has squared length
`tiltSq (p, m)` and the same pairing with `r` as the vertical axis. -/
private theorem vertical_component_le {p : E} {m r : Vec} (hm : dot m m = 1) (hr : dot m r = 0) :
    dot eC r ^ 2 ≤ tiltSq (p, m) * dot r r := by
  let w := (eC : Vec) - dot eC m • m
  have hw : dot w w = tiltSq (p, m) := by
    calc
      dot w w = 1 - 2 * dot eC m ^ 2 + dot eC m ^ 2 * dot m m := by
        simp [w, dot, eC]
        ring
      _ = tiltSq (p, m) := by
        rw [hm]
        simp [tiltSq, dot, eA, eB, eC]
        nlinarith [show m.1 ^ 2 + m.2.1 ^ 2 + m.2.2 ^ 2 = 1 by simpa [dot, sq] using hm]
  have hwr : dot w r = dot eC r := by
    calc
      dot w r = dot eC r - dot eC m * dot m r := by simp [w, dot]; ring
      _ = dot eC r := by simp [hr]
  have hc : 0 ≤ crossSq w r := dot_self_nonneg (cross w r)
  rw [Cheeger.lagrange, hwr, hw] at hc
  linarith

private theorem vertical_tilt {p u : E} {m : Vec} (hm : dot m m = 1) (hu : aligned m u) :
    verticalSq u ≤ tiltSq (p, m) * dot6 u u := by
  unfold verticalSq zs zt dot6
  rw [mul_add]
  exact add_le_add (vertical_component_le hm hu.1) (vertical_component_le hm hu.2)

private theorem perturbed_vertical {p x y : E} {m : Vec} {D : ℝ}
    (hd : ‖x - y‖ ≤ D) (hm : dot m m = 1) (ha : aligned m y) (hy : dot6 y y ≤ 2) :
    verticalSq x ≤ 4 * (D ^ 2 + tiltSq (p, m)) := by
  have coord (r s : Vec) (h : ‖r - s‖ ≤ D) :
      dot eC r ^ 2 ≤ 2 * D ^ 2 + 2 * dot eC s ^ 2 := by
    have habs : |r.2.2 - s.2.2| ≤ D :=
      (norm_snd_le (r - s).2).trans ((norm_snd_le (r - s)).trans h)
    have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
    rw [sq_abs] at hsq
    simp [eC, dot]
    nlinarith [sq_nonneg (r.2.2 - 2 * s.2.2)]
  have hs := coord x.1 y.1 ((norm_fst_le (x - y)).trans hd)
  have ht := coord x.2 y.2 ((norm_snd_le (x - y)).trans hd)
  have hy' := (vertical_tilt (p := p) hm ha).trans
    (mul_le_mul_of_nonneg_left hy (tilt_nonneg _))
  unfold verticalSq zs zt at hy' ⊢
  linarith

/-- Around a normalized frame, one neighborhood works for every aligned anchor and every
test triple `x`, even when the two sphere points are collinear. -/
theorem heightSq_near {q : Columns} (hq : q ∈ normalFrames) :
    ∀ᶠ y in 𝓝 q, ∀ m : Vec, (y.1, m) ∈ anchors → aligned m y.2.1 → aligned m y.2.2 →
      ∀ x : Columns, heightSq x ≤ 24 * (‖x - y‖ ^ 2 + tiltSq (y.1, m)) := by
  have small (f : Columns → E) (hf : Continuous f) (hn : dot6 (f q) (f q) = 1) :
      ∀ᶠ y in 𝓝 q, dot6 (f y) (f y) < 2 := by
    have hc : Continuous (fun y ↦ dot6 (f y) (f y)) := by unfold dot6 dot; fun_prop
    exact hc.continuousAt.eventually_lt continuousAt_const (by simp [hn])
  obtain ⟨_, _, _, hu, _, hv⟩ := hq
  filter_upwards [small _ (continuous_fst.comp continuous_snd) hu,
    small _ (continuous_snd.comp continuous_snd) hv] with y hu' hv'
  intro m ha hau hav x
  have hp : dot6 y.1 y.1 ≤ 2 := by rw [dot6, ha.1.1, ha.1.2]; norm_num
  have a := perturbed_vertical (p := y.1) (x := x.1) (norm_fst_le (x - y)) ha.2.1 ha.2.2 hp
  have b := perturbed_vertical (p := y.1) (x := x.2.1)
    ((norm_fst_le (x - y).2).trans (norm_snd_le (x - y))) ha.2.1 hau hu'.le
  have c := perturbed_vertical (p := y.1) (x := x.2.2)
    ((norm_snd_le (x - y).2).trans (norm_snd_le (x - y))) ha.2.1 hav hv'.le
  unfold heightSq
  linarith only [a, b, c, sq_nonneg ‖x - y‖, tilt_nonneg (y.1, m)]

end Hopf.Ambient.Deformation
