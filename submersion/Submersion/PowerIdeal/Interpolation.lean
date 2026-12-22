module

public import Submersion.PowerIdeal.Envelope
public import Submersion.Evaluation

/-!
# Encoding countably many relations in a single fiber variable

A bijection with the natural numbers assigns one scalar bump to each
column. At its center the slice homomorphism recovers the original column.
Global smoothness follows from the separation of the supports.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric
open scoped ContDiff

namespace Submersion.PowerIdeal

def enumerate : Label ≃ ℕ := by
  let _ : Infinite Label := Infinite.of_injective
    (fun n : ℕ ↦ (⟨n, ⟨0, by unfold order; omega⟩⟩ : Label))
    (fun _ _ h ↦ congrArg Sigma.fst h)
  let _ := Encodable.ofCountable Label
  let _ := Denumerable.ofEncodableOfInfinite Label
  exact Denumerable.eqv Label

def point (j : Label) : ℝ := enumerate j

def chi (j : Label) : ContDiffBump (point j) :=
  ⟨1/8, 1/4, by norm_num, by norm_num⟩

theorem point_separation {j k : Label} (h : k ≠ j) : 1 ≤ dist (point k) (point j) := by
  have ne : enumerate k ≠ enumerate j := fun e ↦ h (enumerate.injective e)
  rw [Real.dist_eq, point, point]
  rcases lt_or_gt_of_ne ne with l | l
  · have e : (enumerate k:ℝ)+1 ≤ enumerate j := by exact_mod_cast Nat.succ_le_of_lt l
    linarith [neg_le_abs ((enumerate k:ℝ) - enumerate j)]
  · have e : (enumerate j:ℝ)+1 ≤ enumerate k := by exact_mod_cast Nat.succ_le_of_lt l
    linarith [le_abs_self ((enumerate k:ℝ) - enumerate j)]

variable (u : Label → Fin 4 → Ring)

def interpolant (i : Fin 4) (y : Space × ℝ) :=
  ∑' j, chi j y.2 * (u j i).val y.1

theorem interpolate_one (i : Fin 4) {j : Label} {y : Space × ℝ}
    (h : dist y.2 (point j) < 1/2) : interpolant u i y = chi j y.2 * (u j i).val y.1 := by
  unfold interpolant
  refine tsum_eq_single j fun k hk ↦ mul_eq_zero_of_left ((chi k).zero_of_le_dist ?_) _
  have a := (point_separation hk).trans (dist_triangle_left _ _ y.2)
  change 1/4 ≤ dist y.2 (point k)
  linarith

theorem interpolate_zero (i : Fin 4) {y : Space × ℝ}
    (h : ∀ j, 1/4 ≤ dist y.2 (point j)) : interpolant u i y = 0 := by
  simp only [interpolant, fun j ↦ (chi j).zero_of_le_dist (h j), zero_mul, tsum_zero]

theorem interpolant_smooth (i : Fin 4) : ContDiff ℝ ∞ (interpolant u i) := by
  apply contDiff_iff_contDiffAt.mpr
  intro y
  by_cases h : ∃ j, dist y.2 (point j) < 1/2
  · obtain ⟨j, hj⟩ := h
    have c : ContDiff ℝ ∞ (fun t : Space × ℝ ↦ chi j t.2 * (u j i).val t.1) :=
      ((chi j).contDiff.comp contDiff_snd).mul ((reg _).comp contDiff_fst)
    refine c.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [continuous_snd.continuousAt.eventually (isOpen_ball.eventually_mem
      (show y.2 ∈ ball (point j) (1/2) from hj))] with x hx
    exact interpolate_one u i hx
  · push Not at h
    refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [continuous_snd.continuousAt.eventually (ball_mem_nhds y.2
      (by norm_num : (0:ℝ) < 1/4))] with t ht
    refine interpolate_zero u i fun j ↦ ?_
    have lt : dist t.2 y.2 < 1/4 := ht
    linarith [h j, dist_triangle_left y.2 (point j) t.2]

def family (i : Fin 4) : Smooth (Space × ℝ) :=
  ⟨interpolant u i, interpolant_smooth u i⟩

theorem slice_family (j : Label) (i : Fin 4) : slice (point j) (family u i) = u j i := by
  apply Subtype.ext
  funext x
  change interpolant u i (x, point j) = (u j i).val x
  rw [interpolate_one u i (j := j) (by simp)]
  exact (show chi j (point j) = 1 from (chi j).eventuallyEq_one.eq_of_nhds) ▸
    one_mul ((u j i).val x)

theorem family_relation (h : Unbounded u) :
    ∑ i, projection Space ℝ (row i) * family u i = 0 := by
  apply Subtype.ext
  funext y
  rw [eval_sum]
  change ∑ i, (row i).val y.1 * interpolant u i y = 0
  by_cases near : ∃ j, dist y.2 (point j) < 1/2
  · obtain ⟨j, hj⟩ := near
    have e := congrArg (fun f : Ring ↦ f.val y.1) (h.1 j)
    change (∑ i, row i * u j i).val y.1 = 0 at e
    rw [eval_sum] at e
    change ∑ i, (row i).val y.1 * (u j i).val y.1 = 0 at e
    simp only [fun i ↦ interpolate_one u i hj, mul_left_comm _ (chi j y.2), ← Finset.mul_sum,
      e, mul_zero]
  · push Not at near
    simp only [fun i ↦ interpolate_zero u i (y := y) (fun j ↦ by linarith [near j]),
      mul_zero, Finset.sum_const_zero]

theorem family_obstructed (h : Unbounded u) : ¬ Factors (projection Space ℝ) row (family u) := by
  rintro ⟨q, c, v, eq, syz⟩
  apply h.2 q c syz
  intro j
  refine ⟨fun k ↦ slice (point j) (v k), fun i ↦ ?_⟩
  rw [← slice_family u j i, eq, map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ map_mul _ _ _

end Submersion.PowerIdeal
