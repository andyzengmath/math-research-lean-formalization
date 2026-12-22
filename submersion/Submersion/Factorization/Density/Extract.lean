module

public import Submersion.Factorization.Density.Linear

/-!
# Removing one finite zero from a pair

Both components lose at most one derivative at each division. Their squared
norm stays smooth by two applications of scalar cancellation.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Factorization.Density

abbrev Two := Fin 2 → ℝ → ℝ

def energy (v : Two) (x : ℝ) := ∑ i, v i x ^ 2

def Deep (f : ℝ → ℝ) (M : ℕ) (z : ℝ) :=
  ∀ j ≤ M+M, iteratedDeriv j f z = 0

theorem energy_zero {v : Two} {x : ℝ} (h : energy v x = 0) (i : Fin 2) : v i x = 0 :=
  sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ ↦ sq_nonneg (v j x))).mp h i (Finset.mem_univ i))

theorem energy_scale {v w : Two} {x c : ℝ} (e : ∀ i, v i x = c * w i x) :
    energy v x = c^2 * energy w x := by
  unfold energy
  simp_rw [e, mul_pow, Finset.mul_sum]

theorem energy_continuous {v : Two} (c : ∀ i, Continuous (v i)) : Continuous (energy v) :=
  continuous_finsetSum _ fun i _ ↦ (c i).pow 2

theorem extract (M m : ℕ) {v : Two} (s : ∀ i, ContDiff ℝ (↑(m+M)) (v i))
    (sm : ContDiff ℝ ∞ (energy v)) {z : ℝ} (nz : ¬ Deep (energy v) M z) :
    ∃ (l : ℕ) (w : Two), l ≤ M ∧ (∀ i, ContDiff ℝ m (w i)) ∧
      ContDiff ℝ ∞ (energy w) ∧ energy w z ≠ 0 ∧
      ∀ i x, v i x = (x-z)^l * w i x := by
  induction M generalizing v with
  | zero =>
    refine ⟨0, v, le_rfl, s, sm, ?_, by simp⟩
    intro h
    apply nz
    intro j hj
    simpa [show j = 0 by omega] using h
  | succ M ih =>
    by_cases zero : energy v z = 0
    · let u (i : Fin 2) := divide z (v i)
      have reg (i) : ContDiff ℝ (↑(m+M)) (u i) := divide_finite (s i) z
      have eq (i x) : v i x = (x-z) * u i x := by
        have one : ContDiff ℝ 1 (v i) := (s i).of_le (by
          exact_mod_cast (by omega : 1 ≤ m + (M+1)))
        unfold u
        rw [mul_divide one, energy_zero zero, sub_zero]
      have e : energy v = (fun x ↦ (x-z) * ((x-z) * energy u x)) := by
        funext x
        rw [energy_scale (w := u) (c := x-z) (fun i ↦ eq i x), sq, mul_assoc]
      have c := energy_continuous (v := u) (fun i ↦ (reg i).continuous)
      have su : ContDiff ℝ ∞ (energy u) := by
        rw [e] at sm
        exact smooth_cancel z c
          (smooth_cancel z ((continuous_id.sub continuous_const).mul c) sm)
      have nu : ¬ Deep (energy u) M z := by
        intro deep
        apply nz
        rw [e]
        have sx : ContDiff ℝ ∞ (fun x : ℝ ↦ (x-z) * energy u x) :=
          (contDiff_id.sub contDiff_const).mul su
        exact fun j hj ↦ shift_vanish sx (shift_vanish su deep) j (by omega)
      obtain ⟨l, w, hl, sw, ew, nw, hw⟩ := ih reg su nu
      refine ⟨l+1, w, by omega, sw, ew, nw, fun i x ↦ ?_⟩
      rw [eq, hw, pow_succ', mul_assoc]
    · refine ⟨0, v, by omega, fun i ↦ (s i).of_le ?_, sm, zero, by simp⟩
      exact_mod_cast (by omega : m ≤ m + (M+1))

end Submersion.Factorization.Density
