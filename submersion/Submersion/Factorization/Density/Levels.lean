module

public import Submersion.Factorization.Density.Extract
public import Submersion.Factorization.FiniteJets

/-!
# Nested sets of finite-order zeros

Increasing the jet order enlarges the complement of the zero set.
A factor of two in the comparison of regularized distances suffices.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Factorization.Density

variable {f : ℝ → ℝ}

def level (s : ContDiff ℝ ∞ f) (c : HasCompactSupport f) (n : ℕ) : Gaps where
  zeros := {x | Deep f (n+1) x}
  closed := by
    unfold Deep
    simp only [ofPred_forall]
    exact isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
      isClosed_eq (s.continuous_iteratedDeriv j (by simp)) continuous_const
  bounded := by
    apply (Gaps.ofFunction s c).bounded.of_isClosed_subset isClosed_closure
    apply closure_mono
    exact fun _ h e ↦ h (fun j _ ↦ e j)

theorem compare (s : ContDiff ℝ ∞ f) (c : HasCompactSupport f) {k n : ℕ} (le : k ≤ n)
    (x : ℝ) : (level s c k).distance x ≤ 2 * (level s c n).distance x := by
  obtain ⟨y, hy, p⟩ := (level s c n).near x
  have h : y ∈ (level s c k).zeros := fun j hj ↦ hy j (by omega)
  apply le_trans _ p
  rw [Real.norm_eq_abs]
  rcases le_total x y with l | l
  · rw [abs_of_nonpos (sub_nonpos.mpr l), neg_sub]
    exact ((level s c k).upper x).2.trans (sub_le_sub_right ((level s c k).right_le h l) x)
  · rw [abs_of_nonneg (sub_nonneg.mpr l)]
    exact ((level s c k).upper x).1.trans (sub_le_sub_left ((level s c k).le_left h l) x)

/-- The finite jet condition on the sum suffices through half that order. -/
theorem jets {m : ℕ} {v : Two} (s : ∀ i, ContDiff ℝ (↑(m+m)) (v i))
    {x : ℝ} (zero : Deep (energy v) m x) (i : Fin 2) (k : ℕ) (hk : k ≤ m) :
    iteratedDeriv k (v i) x = 0 := by
  induction k using Nat.strong_induction_on generalizing i with
  | ind k ih =>
    have h (j) : ContDiffAt ℝ (↑(k+k)) (v j) x :=
      (s j).contDiffAt.of_le (by exact_mod_cast Nat.add_le_add hk hk)
    have central (j) : iteratedDeriv (k+k) (fun t ↦ v j t ^ 2) x =
        ((k+k).choose k : ℝ) * iteratedDeriv k (v j) x ^ 2 := by
      simp only [sq]
      rw [iteratedDeriv_fun_mul (h j) (h j), Finset.sum_eq_single_of_mem k (by simp)]
      · rw [Nat.add_sub_cancel, mul_assoc]
      · intro a ha ne
        have _le := Finset.mem_range_succ_iff.mp ha
        rcases lt_or_gt_of_ne ne with lt | gt
        · rw [ih a lt j (by omega), mul_zero, zero_mul]
        · rw [ih (k+k-a) (by omega) j (by omega), mul_zero]
    have e := zero (k+k) (by omega)
    unfold energy at e
    rw [iteratedDeriv_fun_sum (f := fun i t ↦ v i t ^ 2) (fun j _ ↦ (h j).pow 2)] at e
    simp_rw [central, ← Finset.mul_sum] at e
    have pos : 0 < ((k+k).choose k : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
    exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
      (fun _ _ ↦ sq_nonneg _)).mp ((mul_eq_zero.mp e).resolve_left pos.ne') i
        (Finset.mem_univ i))

end Submersion.Factorization.Density
