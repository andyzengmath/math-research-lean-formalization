module

public import Submersion.Factorization.Obstruction.Spikes
public import Submersion.Factorization.Compatibility.Automatic

/-!
# The two rapid gauge products
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Factorization.Obstruction

theorem Centers.lower {a : ℕ → ℝ} (c : Centers a) (x : ℝ) : 1 ≤ gauge a x := by
  by_cases h : ∃ k, Band k x
  · obtain ⟨k, b⟩ := h
    rw [c.single b]
    exact le_add_of_nonneg_right (spike_bound a k x).1
  exact (c.outside h).ge

theorem disjoint (k : ℕ) (x : ℝ) : spike radius k x = 0 ∨ spike other k x = 0 := by
  by_cases p : width k ≤ |x-radius k|
  · exact Or.inl (spike_zero p)
  right
  apply spike_zero
  rw [other]
  have w := width_pos k
  linarith only [neg_le_abs (x-(radius k + 4 * width k)), w,
    (abs_lt.mp (not_le.mp p)).2]

theorem Band.gauges {k : ℕ} {x : ℝ} (b : Band k x) :
    (U x = 1 ∨ V x = 1) ∧ U x * V x ≤ peak k := by
  rw [U, V, first_centers.single b, second_centers.single b]
  rcases disjoint k x with l | r
  · simp only [l, add_zero, one_mul, true_or, true_and]
    linarith only [(spike_bound other k x).2]
  simp only [r, add_zero, mul_one, or_true, true_and]
  linarith only [(spike_bound radius k x).2]

theorem gauges (x : ℝ) : 1 ≤ U x ∧ 1 ≤ V x ∧ min (U x) (V x) = 1 := by
  have p : 1 ≤ U x := first_centers.lower _
  have q : 1 ≤ V x := second_centers.lower _
  refine ⟨p, q, le_antisymm ?_ (le_min p q)⟩
  by_cases h : ∃ k, Band k x
  · obtain ⟨k, b⟩ := h
    exact min_le_iff.mpr (b.gauges.1.imp Eq.le Eq.le)
  exact (min_le_left _ _).trans (first_centers.outside h).le

theorem product_bound (x : ℝ) : height x * U x * V x ≤ cap x := by
  by_cases h : ∃ k, Band k x
  · obtain ⟨k, b⟩ := h
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left b.gauges.2 (height_pos b.pos).le).trans b.damped
  rw [U, V, first_centers.outside h, second_centers.outside h, mul_one, mul_one]
  exact height_cap _

theorem product_rapid : Rapid (fun x ↦ height x * U x * V x) := by
  intro N
  filter_upwards [cap_rapid N] with x hx
  have ep : 0 ≤ height x := pow_nonneg (expNegInvGlue.nonneg _) _
  have up : 0 ≤ U x := zero_le_one.trans (gauges x).1
  have vp : 0 ≤ V x := zero_le_one.trans (gauges x).2.1
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ height x * U x * V x)]
  exact (product_bound x).trans ((le_abs_self _).trans hx)

theorem radial_rapid : Rapid (fun x ↦ |deriv height x| * min (U x) (V x)) := by
  intro N
  filter_upwards [height_jet 1 N] with x hx
  simpa [(gauges x).2.2, Real.norm_eq_abs] using hx

end Submersion.Factorization.Obstruction
