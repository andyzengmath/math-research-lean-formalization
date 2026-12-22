module

public import Submersion.Factorization.GramJets.Contact

/-!
# Center-jet control for a smooth constant-rank Gram curve

An order-2m error in the Gram matrix is enough. The correction has
order-m contact with the approximate factor and extends to the entire
closed window in the original column space.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Factorization.GramJets

open Submersion.Interval Interval.Fractions

variable {p n k m : ℕ} {G : ℝ → Mat p p} {Q : ℝ → Mat p n} {B : ℝ}

theorem correctionCost_mono : Monotone correctionCost := by
  apply monotone_nat_of_le_succ
  intro j
  rw [correctionCost]
  linarith [correctionCost_pos j]

theorem local_correction (s : ∀ᶠ t in 𝓝 (0:ℝ), Stable G k t)
    (q : ContDiff ℝ ∞ Q) (e : gram (Q 0) = G 0) (pb : 0 ≤ B)
    (h : ∀ᶠ t in 𝓝 (0:ℝ), Error (B * |t|^m) (G t) (gram (Q t))) :
    ∃ R, Around G R 0 ∧
      ∀ᶠ t in 𝓝 (0:ℝ), ‖R t - Q t‖ ≤ (correctionCost p * B) * |t|^m := by
  have hs := s.self_of_nhds
  have kp : k ≤ p := by
    rw [← hs.2.2]
    simpa using (Matrix.of (G 0)).rank_le_card_width
  obtain ⟨U, u, T, c⟩ := correction n hs.2.1 hs.2.2
  have gu : ∀ᶠ t in 𝓝 (0:ℝ), G t ∈ U := hs.1.continuousAt u
  have qu : ∀ᶠ t in 𝓝 (0:ℝ), gram (Q t) ∈ U :=
    (gram_smooth q.contDiffAt).continuousAt (show U ∈ 𝓝 (gram (Q 0)) by rwa [e])
  refine ⟨fun t ↦ T (G t) (Q t), ?_, ?_⟩
  · filter_upwards [s, gu, qu] with t ht l r
    exact ⟨c.compose l r ht.1 q.contDiffAt, (c.exact_factor _ l ht.2.1 ht.2.2.le _ r).1⟩
  filter_upwards [s, gu, qu, h] with t ht l r err
  have b := (c.exact_factor _ l ht.2.1 ht.2.2.le _ r).2.2 _ (by positivity) err
  rw [mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_right (correctionCost_mono kp) (by positivity))
  have pos := correctionCost_pos k
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j ↦ ?_
  rw [Real.norm_eq_abs]
  exact b i j

theorem center_lift (s : ∀ t ∈ window 1, ∀ᶠ u in 𝓝 t, Stable G k u)
    (q : ContDiff ℝ ∞ Q) (e : gram (Q 0) = G 0) (pb : 0 ≤ B)
    (h : ∀ᶠ t in 𝓝 (0:ℝ), Error (B * |t|^m) (G t) (gram (Q t))) :
    ∃ C : ℝ → Mat p n, (∀ t ∈ window 1, LiftAt G C t) ∧
      ∀ j ≤ m, ‖iteratedDeriv j C 0‖ ≤ ‖iteratedDeriv j Q 0‖ +
        m.factorial * (correctionCost p * B) := by
  have mem : (0:ℝ) ∈ window 1 := by simp [window]
  obtain ⟨R, seed, cost⟩ := local_correction (s 0 mem) q e pb h
  obtain ⟨C, near, all⟩ := continuation s seed
  have l : ∀ᶠ t in 𝓝 (0:ℝ), ContDiffAt ℝ ∞ C t :=
    (all 0 mem).mono fun _ ht ↦ ht.1
  have diff : ∀ᶠ t in 𝓝[≠] (0:ℝ), ‖C t-Q t‖ ≤ (correctionCost p * B) * |t|^m := by
    apply eventually_nhdsWithin_of_eventually_nhds
    filter_upwards [cost, near] with t ht eq using by rwa [eq]
  refine ⟨C, fun t ht ↦ (all t ht).self_of_nhds, fun j hj ↦ ?_⟩
  have b := contact (f := fun t ↦ C t - Q t)
    (l.mono fun t ht ↦ ht.sub q.contDiffAt) diff j hj
  rw [iteratedDeriv_fun_sub (l.self_of_nhds.of_le (by simp))
    (q.contDiffAt.of_le (by simp))] at b
  have pos := correctionCost_pos p
  have fact : (j.factorial : ℝ) ≤ m.factorial := by exact_mod_cast Nat.factorial_le hj
  exact (norm_le_norm_add_norm_sub' _ _).trans
    (add_le_add le_rfl (b.trans (mul_le_mul_of_nonneg_right fact (by positivity))))

end Submersion.Factorization.GramJets
