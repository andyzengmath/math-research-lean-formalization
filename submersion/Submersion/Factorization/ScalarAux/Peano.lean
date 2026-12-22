module

public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Zero jets and Peano remainders on the line

The quantitative bound for the transition regions uses derivatives of
the remainder. Vanishing of the polynomial part forces every lower jet
to vanish, so we can differentiate with one order of loss.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Factorization.ScalarAux

open Asymptotics

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {R : ℝ → V} {m : ℕ} {z : ℝ}

def Vanishes (m : ℕ) (z : ℝ) (R : ℝ → V) : Prop :=
  R =o[𝓝 z] (fun t ↦ (t-z)^m)

omit [NormedSpace ℝ V] in
theorem Vanishes.lower (h : Vanishes m z R) {j : ℕ} (hj : j ≤ m) : Vanishes j z R := by
  apply IsLittleO.trans_isBigO h
  apply IsBigO.of_bound 1
  have c : Continuous (fun t : ℝ ↦ ‖t-z‖) := by fun_prop
  filter_upwards [c.continuousAt.eventually (gt_mem_nhds
    (show ‖z-z‖ < 1 by simp))] with t ht
  simpa only [norm_pow, one_mul] using
    (pow_le_pow_of_le_one (norm_nonneg _) ht.le hj)

theorem Vanishes.jets (h : Vanishes m z R) (s : ContDiff ℝ m R) (j : ℕ) (hj : j ≤ m) :
    iteratedDeriv j R z = 0 := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    have sj : ContDiff ℝ j R := s.of_le (by exact_mod_cast hj)
    have eq (t : ℝ) : taylorWithinEval R j univ z t =
        ((j.factorial : ℝ)⁻¹ * (t-z)^j) • iteratedDeriv j R z := by
      rw [taylor_within_apply, Finset.sum_eq_single_of_mem j (by simp),
        iteratedDerivWithin_univ]
      intro k hk ne
      have lt := lt_of_le_of_ne (Finset.mem_range_succ_iff.mp hk) ne
      rw [iteratedDerivWithin_univ, ih k lt (lt.le.trans hj), smul_zero]
    have r := IsLittleO.sub (h.lower hj) (taylor_isLittleO_univ sj)
    by_contra ne
    have pos : 0 < (j.factorial : ℝ)⁻¹ * ‖iteratedDeriv j R z‖ :=
      mul_pos (by positivity) (norm_pos_iff.mpr ne)
    have puncture : ∀ᶠ t in 𝓝[≠] z, t ≠ z := self_mem_nhdsWithin
    obtain ⟨t, nt, e⟩ := (puncture.and
      (eventually_nhdsWithin_of_eventually_nhds (r.def (half_pos pos)))).exists
    rw [sub_sub_cancel, eq, norm_smul, norm_mul, Real.norm_of_nonneg (by positivity),
      mul_right_comm] at e
    exact (half_lt_self pos).not_ge ((mul_le_mul_iff_left₀
      (norm_pos_iff.mpr (pow_ne_zero j (sub_ne_zero.mpr (show t ≠ z from nt))))).mp e)

theorem vanishes_of_jets (s : ContDiff ℝ m R) (v : ∀ i ≤ m, iteratedDeriv i R z = 0) :
    Vanishes m z R := by
  apply (taylor_isLittleO_univ s).congr' _ EventuallyEq.rfl
  filter_upwards with t
  rw [taylor_within_apply, Finset.sum_eq_zero, sub_zero]
  intro k hk
  rw [iteratedDerivWithin_univ, v k (Finset.mem_range_succ_iff.mp hk), smul_zero]

theorem Vanishes.derivative (h : Vanishes (m+1) z R) (s : ContDiff ℝ (↑(m+1)) R) :
    Vanishes m z (deriv R) := by
  refine vanishes_of_jets (ContDiff.deriv' (by simpa using s)) ?_
  intro i hi
  rw [← iteratedDeriv_succ']
  exact h.jets s _ (Nat.succ_le_succ hi)

end Submersion.Factorization.ScalarAux
