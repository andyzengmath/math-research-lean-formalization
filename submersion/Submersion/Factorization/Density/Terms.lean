module

public import Submersion.Factorization.Density.Partition
public import Submersion.Factorization.Density.Approx

/-!
# Smooth terms on the whole line

The order of approximation is chosen after bounding the cutoff derivatives
on its compact support. No derivatives of the approximants are needed
outside that support.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Factorization.Density

namespace Pieces

open Interval.Assembly

variable {f : ℝ → ℝ} (P : Pieces f)

private theorem cut_bound (n : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ x ∈ tsupport (P.cut n), ∀ j ≤ n,
      ‖iteratedDeriv j (P.cut n) x‖ ≤ A := by
  choose B bd using fun j : ℕ ↦ (P.compact n).exists_bound_of_continuousOn
    ((P.smooth_cut n).continuous_iteratedDeriv j (by simp)).continuousOn
  refine ⟨∑ j ∈ Finset.range (n+1), |B j|, Finset.sum_nonneg (fun _ _ ↦ abs_nonneg _), ?_⟩
  intro x hx j hj
  exact ((bd j x hx).trans (le_abs_self _)).trans
    (Finset.single_le_sum (f := fun k ↦ |B k|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_range_succ_iff.mpr hj))

theorem term (n : ℕ) : ∃ u : Two, (∀ i, ContDiff ℝ ∞ (u i)) ∧
    (∀ x, energy u x = P.cut n x ^ 2 * f x) ∧
    ∀ i x j, j ≤ n → ‖iteratedDeriv j (u i) x -
      iteratedDeriv j (fun t ↦ P.cut n t * P.v n i t) x‖ ≤ tol n := by
  obtain ⟨A, a, bd⟩ := P.cut_bound n
  let ε := tol n / (2^n*A+1)
  have pe : 0 < ε := div_pos (tol_pos n) (by positivity)
  have sv (i) : ContDiff ℝ (↑(n+(n+1))) (P.v n i) :=
    (P.reg n i).of_le (by exact_mod_cast (by omega : n+(n+1) ≤ n+1+(n+1)))
  obtain ⟨h, sh, eq, small⟩ := approx (m := n) (M := n+1) (P.compact n) sv
    (by rw [P.eq]; exact P.s) (by rw [P.eq]; exact fun _ ↦ P.off) pe
  let u : Two := fun i t ↦ P.cut n t * h i t
  refine ⟨u, ?_, ?_, ?_⟩
  · intro i
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ tsupport (P.cut n)
    · exact (P.smooth_cut n).contDiffAt.mul (sh i x hx)
    · refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with t ht
      exact mul_eq_zero_of_left ht _
  · intro x
    rw [energy_scale (v := u) (w := h) (c := P.cut n x) (fun _ ↦ rfl)]
    by_cases hx : x ∈ tsupport (P.cut n)
    · rw [eq x hx, P.eq]
    · rw [(notMem_tsupport_iff_eventuallyEq.mp hx).eq_of_nhds]
      simp
  · intro i x j hj
    by_cases hx : x ∈ tsupport (P.cut n)
    · have sc : ContDiffAt ℝ j (P.cut n) x := (P.smooth_cut n).contDiffAt.of_le (by simp)
      have sa : ContDiffAt ℝ j (h i) x := (sh i x hx).of_le (by simp)
      have sb : ContDiffAt ℝ j (P.v n i) x :=
        (sv i).contDiffAt.of_le (by exact_mod_cast (by omega : j ≤ n+(n+1)))
      have dif (k) (le : k ≤ j) :
          ‖iteratedDeriv k (fun t ↦ h i t - P.v n i t) x‖ * (1:ℝ)^k ≤ ε := by
        rw [one_pow, mul_one, iteratedDeriv_fun_sub
          (sa.of_le (by exact_mod_cast le)) (sb.of_le (by exact_mod_cast le))]
        exact small i x hx k (le.trans hj)
      have prod := weighted_smul zero_lt_one sc (sa.sub sb)
        (A := A) (fun k le ↦ by simpa using bd x hx k (le.trans hj)) dif
      rw [one_pow, mul_one] at prod
      simp only [smul_eq_mul, mul_sub] at prod
      rw [iteratedDeriv_fun_sub (sc.mul sa) (sc.mul sb)] at prod
      refine prod.trans ?_
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) a).trans
          (le_add_of_nonneg_right zero_le_one)) pe.le).trans_eq
        (div_mul_cancel₀ _ (by positivity))
    · have eq' : u i =ᶠ[𝓝 x] fun t ↦ P.cut n t * P.v n i t := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with t ht
        simp [u, ht]
      rw [eq'.iteratedDeriv_eq, sub_self, norm_zero]
      exact (tol_pos _).le

end Pieces

end Submersion.Factorization.Density
