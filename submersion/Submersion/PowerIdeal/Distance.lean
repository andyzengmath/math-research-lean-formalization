module

public import Submersion.PowerIdeal.Row
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Compactwise Łojasiewicz estimates

Near a center use the largest Euclidean coordinate. Away from all the
central unit balls the distance power divided by the energy is continuous.
One coordinate ray detects the failure of every proposed global exponent.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric
open scoped ContDiff

namespace Submersion.PowerIdeal

private theorem large_coord (x : Space) : ∃ i, ‖x‖ / 3 ≤ ‖x i‖ := by
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun i ↦ ‖x i‖)
    Finset.univ_nonempty
  have bound : ‖x‖ ^ 2 ≤ 3 * ‖x i‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have e := Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin 3))
      (fun j ↦ ‖x j‖ ^ 2) (‖x i‖ ^ 2) fun j hj ↦
        pow_le_pow_left₀ (norm_nonneg _) (hi j hj) 2
    simpa [nsmul_eq_mul] using e
  refine ⟨i, (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp ?_⟩
  nlinarith [sq_nonneg ‖x i‖]

theorem local_estimate {n : ℕ} {x : Space} (hx : dist x (center n) < 2) :
    (dist x (center n)/3) ^ (order n * 2) ≤ energy x := by
  obtain ⟨i, hi⟩ := large_coord (x - center n)
  have le := Finset.single_le_sum (f := fun j ↦ (row j).val x ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i.castSucc)
  rw [normal_coord hx, ← pow_mul] at le
  rw [dist_eq_norm]
  refine (pow_le_pow_left₀ (by positivity) hi _).trans ?_
  rw [PiLp.sub_apply, Real.norm_eq_abs, pow_mul, ← abs_pow, sq_abs, ← pow_mul]
  exact le

theorem compact_inequality {K : Set Space} (c : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∃ D : ℕ, 0 < D ∧
      ∀ x ∈ K, C * infDist x centers ^ D ≤ energy x := by
  obtain ⟨R, bound⟩ := c.isBounded.exists_norm_le
  obtain ⟨N, hn⟩ := exists_nat_ge (R+1)
  let D := (N+1)*2
  let U := ⋃ n, ball (center n) 1
  have away (x) (hx : x ∈ K \ U) : 0 < energy x := by
    apply energy_pos
    rintro ⟨n, rfl⟩
    exact hx.2 (mem_iUnion.mpr ⟨n, mem_ball_self zero_lt_one⟩)
  have ratio : ContinuousOn (fun x ↦ infDist x centers ^ D / energy x) (K \ U) :=
    ((continuous_infDist_pt centers).pow D).continuousOn.div
      energy_smooth.continuous.continuousOn (fun x hx ↦ (away x hx).ne')
  obtain ⟨B, b⟩ := (c.diff (isOpen_iUnion fun _ ↦ isOpen_ball)).exists_bound_of_continuousOn ratio
  let M := max B 1
  have pm : 0 < M := zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨min ((1/3:ℝ)^D) M⁻¹, lt_min (by positivity) (inv_pos.mpr pm), D,
    by unfold D; omega, ?_⟩
  intro x hx
  by_cases hu : x ∈ U
  · obtain ⟨n, h⟩ := mem_iUnion.mp hu
    have d := mem_ball.mp h
    have lower : ‖center n‖ ≤ dist x (center n) + ‖x‖ := by
      rw [dist_comm, dist_eq_norm]
      linarith [norm_sub_norm_le (center n) x]
    rw [center_norm] at lower
    have le : order n ≤ N := by
      have q : (order n:ℝ) ≤ N := by
        linarith [bound x hx, (Nat.cast_nonneg (order n) : (0:ℝ) ≤ order n)]
      exact_mod_cast q
    refine (mul_le_mul_of_nonneg_right (min_le_left _ _)
      (pow_nonneg infDist_nonneg _)).trans ?_
    rw [nearest (n := n) (by linarith), ← mul_pow, one_div, inv_mul_eq_div]
    exact (pow_le_pow_of_le_one (by positivity) (by linarith)
      (show order n * 2 ≤ D by unfold D; omega)).trans (local_estimate (by linarith))
  · have off : x ∈ K \ U := ⟨hx, hu⟩
    have q : infDist x centers ^ D / energy x ≤ M :=
      (Real.le_norm_self _).trans ((b x off).trans (le_max_left _ _))
    refine (mul_le_mul_of_nonneg_right (min_le_right _ _)
      (pow_nonneg infDist_nonneg _)).trans ?_
    exact (inv_mul_le_iff₀ pm).mpr ((div_le_iff₀ (away x off)).mp q)

theorem ray_value (n : ℕ) {t : ℝ} (pt : 0 < t) (ht : t < 1) :
    energy (center n + axis t) = 2 * t ^ (order n * 2) ∧
      infDist (center n + axis t) centers = t := by
  have e : dist (center n + axis t) (center n) = t := by
    rw [dist_self_add_left, axis_norm, abs_of_pos pt]
  have d : dist (center n + axis t) (center n) < 2 := by linarith
  refine ⟨?_, (nearest (n := n) (by linarith)).trans e⟩
  rw [energy, Fin.sum_univ_castSucc]
  simp only [normal d, form_coord, show Fin.last 3 = 3 by rfl, form_last,
    Fin.sum_univ_three, coord, PiLp.add_apply, add_sub_cancel_left, axis_apply]
  norm_num [zero_pow (by unfold order; omega : order n ≠ 0), pow_mul]
  ring

theorem no_uniform_exponent (α : ℝ) :
    ∃ n, ∀ C : ℝ, 0 < C →
      ∃ᶠ x in 𝓝 (center n), energy x < C * infDist x centers ^ α := by
  obtain ⟨n, le⟩ := exists_nat_ge α
  refine ⟨n, fun C p ↦ frequently_iff.mpr ?_⟩
  intro S hS
  obtain ⟨r, pr, sub⟩ := Metric.mem_nhds_iff.mp hS
  obtain ⟨t, pt, small⟩ := exists_between (lt_min pr (lt_min zero_lt_one (half_pos p)))
  obtain ⟨tr, t1⟩ := lt_min_iff.mp small
  obtain ⟨ht, tc⟩ := lt_min_iff.mp t1
  refine ⟨center n + axis t, sub ?_, ?_⟩
  · rwa [mem_ball, dist_self_add_left, axis_norm, abs_of_pos pt]
  rw [(ray_value n pt ht).1, (ray_value n pt ht).2]
  have pow : t^n ≤ t^α := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge pt ht.le le
  calc
    _ ≤ 2 * t^(n+1) := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one pt.le ht.le
      (by unfold order; omega)) (by norm_num)
    _ = (2*t) * t^n := by rw [pow_succ']; ring
    _ < C * t^n := mul_lt_mul_of_pos_right (by linarith) (pow_pos pt _)
    _ ≤ _ := mul_le_mul_of_nonneg_left pow p.le

end Submersion.PowerIdeal
