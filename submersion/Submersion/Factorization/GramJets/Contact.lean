module

public import Submersion.Factorization.GramJets.Continuation
public import Submersion.Interval.Local.LinearDivision

/-!
# Recovering the top center jet from a contact estimate

Each divided difference lowers the contact order by one. At zero the
integral quotient has the next derivative divided by its order, giving
the factorial in the final estimate.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Factorization.GramJets

open Submersion.Interval Interval.Local

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : ℝ → V}
  {m : ℕ} {B : ℝ}

theorem germ_bound (s : ∀ᶠ t in 𝓝 (0:ℝ), ContDiffAt ℝ ∞ f t) (m : ℕ) :
    ∃ r > 0, ∃ K, Bound (box r) m f K := by
  obtain ⟨ε, p, u⟩ := Metric.eventually_nhds_iff.mp s
  let r := ε/2
  have hr : 0 < r := by unfold r; positivity
  have sm (x) (hx : x ∈ Fractions.window r) : ContDiffAt ℝ ∞ f x := by
    apply u
    rw [Real.dist_eq, sub_zero]
    exact (abs_le.mpr hx).trans_lt (by unfold r; linarith)
  obtain ⟨i, x, _, b⟩ := Fractions.peak hr
    (f := fun i : Fin (m+1) ↦ fun t ↦ ‖iteratedDeriv i.val f t‖)
    (fun i y hy ↦ (Fractions.jet_smooth (sm y hy) _).continuousAt.norm.continuousWithinAt)
  exact ⟨r, hr, ‖iteratedDeriv i.val f x‖, fun y hy ↦ sm y (Ioo_subset_Icc_self hy),
    norm_nonneg _, fun y hy j hj ↦ b ⟨j, by omega⟩ y (Ioo_subset_Icc_self hy)⟩

theorem center_value (s : ∀ᶠ t in 𝓝 (0:ℝ), ContDiffAt ℝ ∞ f t)
    (b : ∀ᶠ t in 𝓝[≠] (0:ℝ), ‖f t‖ ≤ B * |t|^m) : ‖f 0‖ ≤ B * |(0:ℝ)|^m :=
  le_of_tendsto_of_tendsto s.self_of_nhds.continuousAt.norm.continuousWithinAt
    (show ContinuousAt (fun t : ℝ ↦ B * |t|^m) 0 by fun_prop).continuousWithinAt b

theorem contact [CompleteSpace V] (s : ∀ᶠ t in 𝓝 (0:ℝ), ContDiffAt ℝ ∞ f t)
    (b : ∀ᶠ t in 𝓝[≠] (0:ℝ), ‖f t‖ ≤ B * |t|^m) (j : ℕ) (l : j ≤ m) :
    ‖iteratedDeriv j f 0‖ ≤ j.factorial * B := by
  induction m generalizing f j with
  | zero =>
    rw [show j = 0 by omega, iteratedDeriv_zero]
    simpa using center_value s b
  | succ m ih =>
    have z : f 0 = 0 := norm_le_zero_iff.mp (by simpa using center_value s b)
    obtain ⟨r, p, K, h⟩ := germ_bound s (m+1)
    have hz : (0:ℝ) ∈ box r := ⟨by linarith, p⟩
    have open_zero := isOpen_Ioo.eventually_mem hz
    have eq (t) (ht : t ∈ box r) : f t = t • divided 0 f t := by
      simpa [z] using sub_eq_smul h.on hz ht
    have small : ∀ᶠ t in 𝓝[≠] (0:ℝ), ‖divided 0 f t‖ ≤ B * |t|^m := by
      filter_upwards [b, self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds open_zero]
        with t ht ne inside
      rw [eq t inside, norm_smul, Real.norm_eq_abs, pow_succ', mul_left_comm B] at ht
      exact (mul_le_mul_iff_of_pos_left (abs_pos.mpr (show t ≠ 0 from ne))).mp ht
    cases j with
    | zero =>
      obtain ⟨t, le, ne⟩ := (b.and self_mem_nhdsWithin).exists
      have t0 : t ≠ 0 := ne
      have pos := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans le)
        (pow_pos (abs_pos.mpr t0) _)
      simpa [z] using pos
    | succ j =>
      have l' : j ≤ m := by omega
      have reg := open_zero.mono fun _ ht ↦ (h.divided_bound hz).smooth _ ht
      have v := ih reg small j l'
      rw [divided_at h hz j l, norm_smul, Real.norm_of_nonneg (by positivity),
        inv_mul_le_iff₀ (by positivity)] at v
      simpa [Nat.factorial_succ, mul_assoc] using v

end Submersion.Factorization.GramJets
