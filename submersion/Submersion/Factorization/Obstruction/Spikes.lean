module

public import Submersion.Factorization.Obstruction.Bands
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Locally finite smooth gauges with disjoint spikes
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Factorization.Obstruction

def cutoff : ContDiffBump (0:ℝ) := ⟨1/4, 1/2, by norm_num, by norm_num⟩

def spike (a : ℕ → ℝ) (k : ℕ) (x : ℝ) :=
  (peak k - 1) * cutoff ((x-a k)/width k)

def gauge (a : ℕ → ℝ) (x : ℝ) := 1 + ∑' k, spike a k x

def U := gauge radius
def V := gauge other

variable {a : ℕ → ℝ} {t : ℝ} {k : ℕ}

theorem spike_smooth (a : ℕ → ℝ) (k : ℕ) : ContDiff ℝ ∞ (spike a k) :=
  contDiff_const.mul (cutoff.contDiff.comp
    (by fun_prop : ContDiff ℝ ∞ (fun x ↦ (x-a k)/width k)))

theorem spike_zero (h : width k ≤ |t-a k|) : spike a k t = 0 := by
  have le : cutoff.rOut ≤ dist ((t-a k)/width k) 0 := by
    rw [dist_zero_right, Real.norm_eq_abs, abs_div, abs_of_pos (width_pos k)]
    exact (by norm_num : (1:ℝ)/2 ≤ 1).trans ((one_le_div (width_pos k)).mpr h)
  rw [spike, cutoff.zero_of_le_dist le, mul_zero]

theorem spike_bound (a : ℕ → ℝ) (k : ℕ) (t : ℝ) : 0 ≤ spike a k t ∧ spike a k t ≤ peak k - 1 :=
  ⟨mul_nonneg (sub_nonneg.mpr (peak_gt k).le) cutoff.nonneg,
    mul_le_of_le_one_right (sub_nonneg.mpr (peak_gt k).le) cutoff.le_one⟩

theorem Centers.support (c : Centers a) (ne : spike a k t ≠ 0) : Band k t :=
  c.band (le_of_not_ge fun h ↦ ne (spike_zero h))

theorem Centers.single (c : Centers a) (h : Band k t) : gauge a t = 1 + spike a k t := by
  rw [gauge, tsum_eq_single k]
  exact fun j ne ↦ by_contra fun z ↦ ne ((c.support z).unique h)

theorem Centers.peak (c : Centers a) (k : ℕ) : gauge a (a k) = peak k := by
  have h := c.band (k := k) (t := a k) (by simpa using (width_pos k).le)
  have e : cutoff (0:ℝ) = 1 := cutoff.one_of_mem_closedBall
    (Metric.mem_closedBall_self (by norm_num : (0:ℝ) ≤ 1/4))
  rw [c.single h, spike, sub_self, zero_div, e, mul_one, add_sub_cancel]

theorem Centers.outside (c : Centers a) (h : ¬ ∃ k, Band k t) : gauge a t = 1 := by
  have z : ∀ k, spike a k t = 0 := fun k ↦ by_contra fun ne ↦ h ⟨k, c.support ne⟩
  simp [gauge, z]

theorem Centers.smooth (c : Centers a) (ne : t ≠ 0) : ContDiffAt ℝ ∞ (gauge a) t := by
  have p := abs_pos.mpr ne
  obtain ⟨N, hN⟩ := eventually_atTop.1 (radius_zero.eventually
    (gt_mem_nhds (by positivity : 0 < |t|/4)))
  let F (x : ℝ) := 1 + ∑ k ∈ Finset.range N, spike a k x
  have s : ContDiff ℝ ∞ F :=
    contDiff_const.add (ContDiff.sum fun k _ ↦ spike_smooth a k)
  apply s.contDiffAt.congr_of_eventuallyEq
  have small : ∀ᶠ x in 𝓝 t, |t|/2 < |x| :=
    continuous_id.abs.continuousAt.eventually (lt_mem_nhds (half_lt_self p))
  filter_upwards [small] with x hx
  unfold gauge F
  rw [tsum_eq_sum (s := Finset.range N)]
  intro k hk
  by_contra nz
  have b := c.support nz
  rw [abs_of_pos b.pos] at hx
  linarith only [b.bounds.2, hx, p, hN k (by simpa using hk)]

end Submersion.Factorization.Obstruction
