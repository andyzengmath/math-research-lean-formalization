module

public import Submersion.Factorization.GramJets.Operators

/-!
# A globally positive semidefinite repaired Taylor polynomial

In unit coordinates the correction is 2 E t^(2m) times the identity.
Inside the window it covers Taylor's remainder. Outside it dominates
all the lower terms combined.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Factorization.GramJets

open Polynomial Submersion.Interval Interval.Local Interval.Fractions Interval.Local.Rational

variable {p d m : ℕ} {r x t : ℝ} {G : ℝ → Op p}

def repair (G : ℝ → Op p) (x r : ℝ) (d : ℕ) (t : ℝ) :=
  jetSum G x r d t + (2*energy G x r d*t^d) • ContinuousLinearMap.id ℝ (Euclid p)

theorem polynomial_entry (G : ℝ → Op p) (x r : ℝ) (d : ℕ) (i j) :
    ∃ P : ℝ[X], P.natDegree ≤ d ∧ ∀ t, entries (repair G x r d t) i j = P.eval t := by
  let term (l : ℕ) := C ((l.factorial : ℝ)⁻¹ * r^l * entries (iteratedDeriv l G x) i j) * X^l
  let top := C (2*energy G x r d * entries (ContinuousLinearMap.id ℝ (Euclid p)) i j) * X^d
  refine ⟨(∑ l ∈ Finset.range d, term l) + top, ?_, ?_⟩
  · apply (natDegree_add_le ..).trans
    refine max_le (natDegree_sum_le_of_forall_le _ _ ?_)
      ((natDegree_C_mul_le ..).trans (natDegree_X_pow _).le)
    intro l hl
    exact (natDegree_C_mul_le ..).trans
      ((natDegree_X_pow _).trans_le (Finset.mem_range.mp hl).le)
  intro t
  change entries (jetSum G x r d t) i j +
    2 * energy G x r d * t^d * entries (ContinuousLinearMap.id ℝ (Euclid p)) i j = _
  rw [entries_jetSum, eval_add, eval_finsetSum]
  congr 1
  · apply Finset.sum_congr rfl
    intro l _
    simp only [term, eval_mul, eval_C, eval_pow, eval_X, mul_pow]
    ring
  simp only [top, eval_mul, eval_C, eval_pow, eval_X]
  ring

theorem repair_zero (G : ℝ → Op p) (x r : ℝ) (hd : 0 < d) : repair G x r d 0 = G x := by
  rw [repair, jetSum_zero _ _ _ hd, zero_pow hd.ne', mul_zero]
  ext v
  simp

theorem repair_psd (pr : 0 < r) (s : SmoothWindow G x r)
    (h : ∀ᶠ y in 𝓝 x, PSD (entries (G y)))
    (pos : ∀ t ∈ window 1, PSD (entries (G (x+r*t)))) (md : 0 < m) (t : ℝ) :
    PSD (entries (repair G x r (2*m) t)) := by
  let d := 2*m
  have pd : 0 < d := by unfold d; omega
  have a : |t|^d = t^d := (even_two_mul _).pow_abs t
  have le : energy G x r d * |t|^d ≤ 2*energy G x r d*t^d := by
    rw [← a, mul_assoc]
    have e := (size_nonneg G x pr d).trans (size_le pr s d)
    linarith [mul_nonneg e (pow_nonneg (abs_nonneg t) d)]
  rcases le_total |t| 1 with ht | ht
  · have u : t ∈ window 1 := abs_le.mp ht
    exact jetSum_psd (s.center pr) h r d t (pos t u) ((operator_error pr s u pd).trans le)
  have zero : PSD (entries (0 : Op p)) := by
    change (0 : Matrix (Fin p) (Fin p) ℝ).PosSemidef
    exact Matrix.PosSemidef.zero
  apply jetSum_psd (s.center pr) h r d t zero
  rw [zero_sub, norm_neg]
  exact (jetSum_bound pr s (fun _ l ↦ pow_le_pow_right₀ ht l.le) (by positivity)).trans le

theorem repair_term (pr : 0 < r) (s : SmoothWindow G x r) (d : ℕ) (t : ℝ) :
    ‖(2*energy G x r d*t^d) • ContinuousLinearMap.id ℝ (Euclid p)‖ ≤
      2*energy G x r d*|t|^d := by
  have e := (size_nonneg G x pr d).trans (size_le pr s d)
  rw [norm_smul, norm_mul, norm_pow, Real.norm_eq_abs t, Real.norm_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (by positivity) ContinuousLinearMap.norm_id_le

theorem repair_bound (pr : 0 < r) (s : SmoothWindow G x r) (d : ℕ) (ht : t ∈ window 1) :
    ‖repair G x r d t‖ ≤ 3*energy G x r d := by
  have b : |t| ≤ 1 := abs_le.mpr ht
  have e := (size_nonneg G x pr d).trans (size_le pr s d)
  have l : ‖jetSum G x r d t‖ ≤ energy G x r d * 1 :=
    jetSum_bound pr s (fun _ _ ↦ pow_le_one₀ (abs_nonneg _) b) zero_le_one
  have k := (repair_term pr s d t).trans
    (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (abs_nonneg _) b))
  exact (norm_add_le _ _).trans (by linarith only [k, l])

theorem repair_error (pr : 0 < r) (s : SmoothWindow G x r) (ht : t ∈ window 1) (md : 0 < m) :
    Error (2*√(energy G x r (2*m))*|t|^m)
      (entries (G (x+r*t))) (entries (repair G x r (2*m) t)) := by
  let d := 2*m
  have e := (size_nonneg G x pr d).trans (size_le pr s d)
  have k : ‖G (x+r*t) - repair G x r d t‖ ≤ 3*energy G x r d*|t|^d := by
    rw [repair, ← sub_sub]
    apply (norm_sub_le _ _).trans
    have u := operator_error pr s ht (show 0 < d by unfold d; omega)
    linarith only [u, repair_term pr s d t]
  intro i j
  apply (entry_le (G (x+r*t) - repair G x r d t) i j).trans
  apply k.trans
  rw [mul_pow, mul_pow, Real.sq_sqrt e, ← pow_mul, Nat.mul_comm m 2]
  have l := mul_nonneg e (pow_nonneg (abs_nonneg t) d)
  change _ ≤ (2:ℝ)^2 * energy G x r d * |t|^d
  linarith

end Submersion.Factorization.GramJets
