module

public import Submersion.Factorization.Obstruction.Gauges

/-!
# The scalar amplitude obstruction

The two center bounds force a slope of at least 1/(8 C E³)
between them, where E = exp(-1/r²). Signed amplitudes suffice.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Factorization.Obstruction

variable {A B : ℝ → ℝ} {C : ℝ}

def Bounds (A B : ℝ → ℝ) (C x : ℝ) :=
  A x * B x = height x ∧ |A x| * U x ≤ C ∧ |B x| * V x ≤ C ∧ DifferentiableAt ℝ A x

theorem center_bounds (k : ℕ) (a : Bounds A B C (radius k)) (b : Bounds A B C (other k)) :
    |A (radius k)| ≤ C * level k ^ 2 ∧ level k ≤ |A (other k)| * C := by
  have l := a.2.1
  have r := b.2.2.1
  rw [U, first_centers.peak, peak, mul_inv_le_iff₀ (pow_pos (level_pos k) _)] at l
  rw [V, second_centers.peak] at r
  refine ⟨l, ?_⟩
  calc
    level k = height (radius k) * peak k := (peak_mass k).symm
    _ ≤ height (other k) * peak k :=
      mul_le_mul_of_nonneg_right (height_mono (radius_pos k) (radius_lt k).le)
        (zero_le_one.trans (peak_gt k).le)
    _ = |A (other k)| * (|B (other k)| * peak k) := by
      rw [← mul_assoc, ← abs_mul, b.1, abs_of_pos
        (height_pos ((radius_pos k).trans (radius_lt k)))]
    _ ≤ _ := mul_le_mul_of_nonneg_left r (abs_nonneg _)

theorem slope_lower (k : ℕ) (p : 0 < C) (small : 2 * C^2 * level k ≤ 1)
    (h : ∀ x ∈ Icc (radius k) (other k), Bounds A B C x) :
    ∃ t ∈ Ioo (radius k) (other k), 1 / (8 * C * level k ^ 3) ≤ |deriv A t| := by
  have ne := radius_lt k
  obtain ⟨l,r⟩ := center_bounds _ (h _ (left_mem_Icc.mpr ne.le))
    (h _ (right_mem_Icc.mpr ne.le))
  have d (x) (hx : x ∈ Icc (radius k) (other k)) := (h x hx).2.2.2
  obtain ⟨t, ht, e⟩ := exists_deriv_eq_slope A ne
    (fun x hx ↦ (d x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (d x (Ioo_subset_Icc_self hx)).differentiableWithinAt)
  refine ⟨t, ht, ?_⟩
  have hp := level_pos k
  have shift : level k ≤ 2*C * |A (other k) - A (radius k)| := by
    have b := abs_add_le (A (other k) - A (radius k)) (A (radius k))
    rw [sub_add_cancel] at b
    linarith only [r, mul_le_mul_of_nonneg_left l p.le,
      mul_le_mul_of_nonneg_left b p.le, mul_le_mul_of_nonneg_right small hp.le]
  rw [e, abs_div, abs_of_pos (sub_pos.mpr ne), show other k - radius k = 4 * level k ^ 4
    by rw [other, add_sub_cancel_left, width]]
  field_simp
  linarith only [shift]

theorem no_bounded_pair (p : 0 < C)
    (h : ∀ᶠ x in 𝓝[>] (0:ℝ), Bounds A B C x ∧ |deriv A x| ≤ C) : False := by
  obtain ⟨δ, hδ, sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  have a : Tendsto (fun k ↦ 2*C^2 * level k) atTop (𝓝 0) := by
    simpa using level_zero.const_mul (2*C^2)
  have b : Tendsto (fun k ↦ 8*C^2 * level k^3) atTop (𝓝 0) := by
    simpa using (level_zero.pow 3).const_mul (8*C^2)
  obtain ⟨k, top, sm, lt⟩ := ((other_zero.eventually (gt_mem_nhds (show 0 < δ from hδ))).and
    ((a.eventually (gt_mem_nhds zero_lt_one)).and (b.eventually
      (gt_mem_nhds zero_lt_one)))).exists
  have inc := Icc_subset_Ioo (radius_pos k) top
  obtain ⟨t, ht, bound⟩ := slope_lower k p sm.le (fun x hx ↦ (sub (inc hx)).1)
  have le := bound.trans (sub (inc (Ioo_subset_Icc_self ht))).2
  have := level_pos k
  rw [div_le_iff₀ (by positivity)] at le
  linarith only [le, lt]

theorem no_amplitude (p : 0 < C) (h : ∀ᶠ x in 𝓝[>] (0:ℝ),
    0 < A x ∧ DifferentiableAt ℝ A x ∧ A x * U x ≤ C ∧
    height x / A x * V x ≤ C ∧ |deriv A x| ≤ C) : False := by
  apply no_bounded_pair (A := A) (B := fun x ↦ height x / A x) p
  filter_upwards [h, self_mem_nhdsWithin] with x b hx
  obtain ⟨pa, da, l, r, e⟩ := b
  have u := height_pos (show 0 < x from hx)
  exact ⟨⟨mul_div_cancel₀ _ pa.ne', by rwa [abs_of_pos pa],
    by rwa [abs_of_pos (div_pos u pa)], da⟩, e⟩

end Submersion.Factorization.Obstruction
