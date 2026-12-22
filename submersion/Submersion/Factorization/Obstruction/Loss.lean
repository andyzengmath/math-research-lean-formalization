module

public import Submersion.Factorization.Obstruction.Gauges

/-!
# Every realization of these gauges loses second-order regularity

The axial second derivative forces unbounded Frobenius norm along
the first centers. Only the first prescribed gauge is needed.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Factorization.Obstruction

open Compatibility

variable {p q : ℕ} {F : Fin p → Fin q → ℝ → ℝ} {δ : ℝ}
  {n : Fin p → ℝ → ℝ} {m : Fin q → ℝ → ℝ}

theorem peak_loss (k : ℕ) : height (radius k) * peak k ^ 2 = (level k)⁻¹ := by
  rw [sq, ← mul_assoc, peak_mass]
  have := (level_pos k).ne'
  unfold peak
  field_simp

theorem cost_lower (d : Form F δ height n m) (k : ℕ) (hx : radius k ∈ Ioo 0 δ)
    (e : Compatibility.gauge n (radius k) = U (radius k)) :
    (level k)⁻¹ ≤ |iteratedDeriv 2 height (radius k)| + cost F 2 (radius k) := by
  rw [Compatibility.gauge, U, first_centers.peak] at e
  have s : speed n (radius k) = peak k := by
    have big : 1 ≤ speed n (radius k) := by
      by_contra! lt
      rw [max_eq_left lt.le] at e
      exact (peak_gt k).ne e
    rwa [max_eq_right big] at e
  have le := test_bound 2 (fun i j ↦ (d.entry hx i j).of_le (by simp))
    (d.left.axis_bound hx) (d.right.axis_bound hx)
  rw [d.acceleration hx, s, abs_le] at le
  have nn := mul_nonneg (height_pos (radius_pos k)).le (sq_nonneg (speed m (radius k)))
  linarith only [le.1, nn, peak_loss k, le_abs_self (iteratedDeriv 2 height (radius k))]

theorem unbounded_acceleration (d : Form F δ height n m) (pδ : 0 < δ)
    (e : ∀ x ∈ Ioo 0 δ, Compatibility.gauge n x = U x) (C : ℝ) :
    ∀ᶠ k in atTop, C < cost F 2 (radius k) := by
  have small : Tendsto (fun k ↦ (C+1)*level k) atTop (𝓝 0) := by
    simpa using level_zero.const_mul (C+1)
  filter_upwards [radius_zero.eventually (gt_mem_nhds pδ),
    radius_zero.eventually (height_jet 2 0), small.eventually (gt_mem_nhds zero_lt_one)]
    with k lt h sm
  rw [Real.norm_eq_abs, pow_zero] at h
  have hx : radius k ∈ Ioo 0 δ := ⟨radius_pos k, lt⟩
  have unit := cost_lower d k hx (e _ hx)
  have b : C+1 < (level k)⁻¹ := by rwa [← one_div, lt_div_iff₀ (level_pos k)]
  linarith

theorem norm_jet_continuous {f : ℝ → ℝ} {i : ℕ} (s : ContDiffAt ℝ i f 0) :
    ContinuousAt (fun x ↦ |iteratedDeriv i f x|) 0 := by
  simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
    using (s.continuousAt_iteratedFDeriv (k := i) le_rfl).norm

theorem no_second_order (d : Form F δ height n m) (pδ : 0 < δ)
    (e : ∀ x ∈ Ioo 0 δ, Compatibility.gauge n x = U x) :
    ¬ ∀ i j, ContDiffAt ℝ 2 (F i j) 0 := by
  intro s
  have c (i j) : ContinuousAt (fun x ↦ iteratedDeriv 2 (F i j) x ^ 2) 0 := by
    simpa only [sq_abs] using (norm_jet_continuous
      (i := 2) (f := F i j) (by simpa using s i j)).fun_pow 2
  have ct : ContinuousAt (cost F 2) 0 := by
    apply ContinuousAt.sqrt
    exact tendsto_finsetSum _ fun i _ ↦ tendsto_finsetSum _ fun j _ ↦ c i j
  obtain ⟨k, low, high⟩ := ((unbounded_acceleration d pδ e (cost F 2 0 + 1)).and
    ((ct.tendsto.comp radius_zero).eventually (gt_mem_nhds (lt_add_one _)))).exists
  exact low.not_ge high.le

end Submersion.Factorization.Obstruction
