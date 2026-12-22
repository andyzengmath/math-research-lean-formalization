module

public import Submersion.Factorization.GramJets.Window

/-!
# Rapid decay of the exact window energy

A single neighborhood controls all input derivatives through order 2m.
On that neighborhood the entire shifted window sits within twice the
distance to zero. One extra decay power absorbs the fixed constants.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Factorization.GramJets

open Submersion.Interval Interval.Local Interval.Fractions

variable {p k : ℕ} {G : ℝ → Op p} {ε x r B : ℝ} {d : ℕ}

theorem factorial_one (n : ℕ) : (1:ℝ) ≤ n.factorial :=
  Nat.one_le_cast.mpr (Nat.factorial_pos n)

theorem energy_bound (pr : 0 < r) (r1 : r ≤ 1) (s : SmoothWindow G x r)
    (b : ∀ j ≤ d, ∀ t ∈ window r, ‖iteratedDeriv j G (x+t)‖ ≤ B) :
    energy G x r d ≤ ((d:ℝ)+1)*B := by
  have u : size G x r d ≤ d * B := by
    have l (j) (hj : j ∈ Finset.range d) :
        ‖iteratedDeriv j G x‖ / (j.factorial : ℝ) * r^j ≤ B := by
      apply le_trans (mul_le_of_le_one_right (by positivity) (pow_le_one₀ pr.le r1))
      apply le_trans (div_le_self (norm_nonneg _) (factorial_one j))
      simpa using b j (Finset.mem_range.mp hj).le 0 ⟨by linarith, pr.le⟩
    simpa [size] using Finset.sum_le_card_nsmul (Finset.range d)
      (fun j ↦ ‖iteratedDeriv j G x‖ / (j.factorial : ℝ) * r^j) B l
  obtain ⟨t, ht, top, _⟩ := peak_last pr s d
  rw [energy, top, add_mul, one_mul]
  have h : r^d / (d.factorial : ℝ) ≤ 1 :=
    (div_le_self (by positivity) (factorial_one _)).trans (pow_le_one₀ pr.le r1)
  exact add_le_add u ((mul_le_of_le_one_left (norm_nonneg _) h).trans (b d le_rfl t ht))

theorem small_center {δ : ℝ} (p : 0 < δ) : ∀ᶠ x in 𝓝 (0:ℝ), |x| < δ := by
  exact continuousAt_id.abs.eventually (gt_mem_nhds (by simpa))

theorem Curve.energy_decay (h : Curve ε k G) (d N : ℕ) :
    ∀ᶠ x in 𝓝[≠] (0:ℝ), energy G x (radiusAt x) d ≤ ((d:ℝ)+1) * (2*|x|)^N := by
  have pe := h.radius
  have mem : (0:ℝ) ∈ box ε := ⟨by linarith, pe⟩
  have near : ∀ᶠ y in 𝓝 (0:ℝ), ∀ j ∈ Finset.range (d+1), ‖iteratedDeriv j G y‖ ≤ |y|^N :=
    (eventually_all_finset _).mpr fun j _ ↦ by
      simpa only [Real.norm_eq_abs] using rapid_jet isOpen_Ioo mem h.smooth h.flat j N
  obtain ⟨δ, pd, all⟩ := Metric.eventually_nhds_iff.mp near
  have l := (small_center (show 0 < ε/2 by positivity)).and
    ((small_center (show 0 < δ/2 by positivity)).and (small_center zero_lt_one))
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds l]
    with x ne hx
  have px := abs_pos.mpr (show x ≠ 0 from ne)
  have pr : 0 < radiusAt x := by unfold radiusAt; positivity
  have r1 : radiusAt x ≤ 1 := by unfold radiusAt; linarith [hx.2.2]
  apply energy_bound pr r1 (h.window px hx.1).smooth
  intro j hj t ht
  have a : |t| ≤ |x|/4 := abs_le.mpr ht
  have b : |x+t| ≤ 2*|x| := (abs_add_le x t).trans (by linarith)
  have c : dist (x+t) 0 < δ := by rw [Real.dist_eq, sub_zero]; linarith [hx.2.1]
  exact (all c j (Finset.mem_range.mpr (by omega))).trans
    (pow_le_pow_left₀ (abs_nonneg _) b _)

theorem Curve.scaled_decay (h : Curve ε k G) (d j N : ℕ) {K : ℝ} (pk : 0 < K) :
    ∀ᶠ x in 𝓝[≠] (0:ℝ),
      K * (radiusAt x ^ j)⁻¹ * √(energy G x (radiusAt x) d) ≤ |x|^N := by
  let l := (N+1)+j
  let C := K * 4^j * √((d:ℝ)+1) * 2^l
  have pc : 0 < C := by unfold C; positivity
  filter_upwards [self_mem_nhdsWithin, h.energy_decay d (l*2),
    eventually_nhdsWithin_of_eventually_nhds (small_center (inv_pos.mpr pc))] with x ne e u
  have px := abs_pos.mpr (show x ≠ 0 from ne)
  have pr : 0 < radiusAt x := by unfold radiusAt; positivity
  apply (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt e)
    (by positivity : 0 ≤ K * (radiusAt x ^ j)⁻¹)).trans
  rw [pow_mul, Real.sqrt_mul (by positivity : 0 ≤ (d:ℝ)+1),
    Real.sqrt_sq (by positivity), mul_pow]
  have bound : C*|x| ≤ 1 := (mul_le_mul_of_nonneg_left u.le pc.le).trans_eq
    (mul_inv_cancel₀ pc.ne')
  calc
    _ = C * |x| * |x|^N := by
      unfold C radiusAt l
      rw [pow_add |x|, pow_succ |x|, div_pow]
      field_simp
    _ ≤ _ := mul_le_of_le_one_left (by positivity) bound

end Submersion.Factorization.GramJets
